//! CFG edge resolution, loop-header synthesis, and join widening (`BundleBuilder::resolve_or_explore_edge*`).

use super::*;

impl<'a> BundleBuilder<'a> {
    /// Resolve a CFG branch target (`dest_core.rip`):
    /// 1. Active loop header in `loop_scope` (or enclosing scope) at `dest_core.rip`,
    /// 2. Ancestor snapshot in `loop_scope` at `dest_core.rip` -> synthesize new inductive loop header `H`!
    /// 3. Existing forward join candidate block at `(dest_core.rip, loop_scope)` with matching ground GPRs
    ///    (direct edge if subsumed, or widen in place up to 3 times and re-explore!),
    /// 4. Otherwise allocate a fresh successor block slot and explore it!
    #[allow(clippy::too_many_arguments)]
    pub(in crate::explorer) fn resolve_or_explore_edge(
        &mut self,
        fn_name: &str,
        num_func_vars: u16,
        ret_addr_node: u16,
        func_nodes: &[SymNode],
        regions: &[MemRegionSpec],
        src_dag: &mut SymDag,
        src_assumptions: &[Constraint],
        src_ctx: &mut ProofCtx,
        arm_hyp: Option<Constraint>,
        dest_core: &SymCoreState,
        dest_ovs: &[TrackedMemByte],
        loop_scope: Option<u16>,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
        dest_ymm: Option<&uws_x86_ct::symbolic::simd::SymYmmState>,
    ) -> Result<OwnedEdgeCert, String> {
        let mut empty_prs = Vec::new();
        let (edge, _) = self.resolve_or_explore_edge_secrecy(
            fn_name,
            num_func_vars,
            ret_addr_node,
            func_nodes,
            regions,
            src_dag,
            src_assumptions,
            src_ctx,
            arm_hyp,
            dest_core,
            dest_ovs,
            loop_scope,
            ancestors,
            slots,
            ret_sites,
            &mut empty_prs,
            None,
            dest_ymm,
        )?;
        Ok(edge)
    }
    #[allow(clippy::too_many_arguments)]
    pub(in crate::explorer) fn resolve_or_explore_edge_secrecy(
        &mut self,
        fn_name: &str,
        num_func_vars: u16,
        ret_addr_node: u16,
        func_nodes: &[SymNode],
        regions: &[MemRegionSpec],
        src_dag: &mut SymDag,
        src_assumptions: &[Constraint],
        src_ctx: &mut ProofCtx,
        arm_hyp: Option<Constraint>,
        dest_core: &SymCoreState,
        dest_ovs: &[TrackedMemByte],
        loop_scope: Option<u16>,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
        dest_prs: &mut Vec<PubMemRange>,
        post_edge_ops_out: Option<(&mut Vec<PubRangeOp>, bool)>,
        dest_ymm: Option<&uws_x86_ct::symbolic::simd::SymYmmState>,
    ) -> Result<(OwnedEdgeCert, Vec<M3EdgeRangeMap>), String> {
        self.resolve_or_explore_edge_with_extra_hyps_ops_secrecy(
            fn_name,
            num_func_vars,
            ret_addr_node,
            func_nodes,
            regions,
            src_dag,
            src_assumptions,
            src_ctx,
            arm_hyp,
            &[],
            dest_core,
            dest_ovs,
            loop_scope,
            ancestors,
            slots,
            ret_sites,
            dest_prs,
            post_edge_ops_out,
            dest_ymm,
        )
    }
    #[allow(clippy::too_many_arguments)]
    pub(in crate::explorer) fn resolve_or_explore_edge_with_extra_hyps_ops_secrecy(
        &mut self,
        fn_name: &str,
        num_func_vars: u16,
        ret_addr_node: u16,
        func_nodes: &[SymNode],
        regions: &[MemRegionSpec],
        src_dag: &mut SymDag,
        src_assumptions: &[Constraint],
        src_ctx: &mut ProofCtx,
        arm_hyp: Option<Constraint>,
        extra_hyps: &[Constraint],
        dest_core: &SymCoreState,
        dest_ovs: &[TrackedMemByte],
        loop_scope: Option<u16>,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
        dest_prs: &mut Vec<PubMemRange>,
        mut post_edge_ops_out: Option<(&mut Vec<PubRangeOp>, bool)>,
        dest_ymm: Option<&uws_x86_ct::symbolic::simd::SymYmmState>,
    ) -> Result<(OwnedEdgeCert, Vec<M3EdgeRangeMap>), String> {
        let san_dest_ymm = dest_ymm.map(|y| sanitize_ymm_for_entry(y, func_nodes.len() as u16));
        let ymm_subsumes_slot = |s: &BlockSlot| -> bool {
            match (s.entry_ymm.as_deref(), dest_ymm) {
                (Some(sy), Some(dy)) => {
                    uws_x86_ct::symbolic::simd_block::check_ymm_edge_subsumes_exec(
                        sy,
                        dy,
                        func_nodes.len() as u16,
                    )
                }
                (None, None) => true,
                _ => false,
            }
        };
        let mut empty_hlt_prs = Vec::new();
        let dest_prs: &mut Vec<PubMemRange> = if self.m3.is_some()
            && !dest_prs.is_empty()
            && decode_at_rip(self.code_base, self.code, dest_core.rip)
                .is_ok_and(|(ni, _)| matches!(ni, X86Inst::Hlt))
        {
            &mut empty_hlt_prs
        } else {
            dest_prs
        };
        let no_widen_slot = self.alt_ret_no_widen_slot.take();
        if ancestors.len() > 8192 {
            return Err(format!(
                "{fn_name}: explore_block ancestors > 8192 @ 0x{:x}",
                dest_core.rip
            ));
        }
        self.record_goal_and_check_budget(
            fn_name,
            dest_core.rip,
            slots.len(),
            format!("edge -> 0x{:x} (hyp={arm_hyp:?})", dest_core.rip),
        )?;
        if let Some(bh) = self.body_only_header {
            let mut in_bh = false;
            let mut cur = loop_scope;
            while let Some(sc) = cur {
                if sc == bh {
                    in_bh = true;
                    break;
                }
                cur = slots[sc as usize].parent_loop_scope;
            }
            if !in_bh {
                // Still explore straight-line `Ret` epilogues (e.g. `0x14002bd8b -> ret`) during
                // body-only convergence so `ret_sites` stays populated for `poisoned_ret_reg` checks,
                // while skipping arbitrary post-loop control flow / calls / subsequent loops.
                let mut is_straight_ret = false;
                let mut r = dest_core.rip;
                for _ in 0..32 {
                    let Ok((inst, ilen)) = decode_at_rip(self.code_base, self.code, r) else {
                        break;
                    };
                    match inst {
                        X86Inst::Ret => {
                            is_straight_ret = true;
                            break;
                        }
                        X86Inst::Jmp { target } => {
                            r = target;
                        }
                        X86Inst::Jcc { .. }
                        | X86Inst::Call { .. }
                        | X86Inst::Ud2
                        | X86Inst::Hlt
                        | X86Inst::Iretq => break,
                        _ => {
                            r = r.wrapping_add(ilen as u64);
                        }
                    }
                }
                if !is_straight_ret {
                    return Ok((
                        OwnedEdgeCert {
                            target_block: 0,
                            var_subst: Vec::new(),
                            node_map: Vec::new(),
                            edge_hyps: Vec::new(),
                            edge_hyp_sources: Vec::new(),
                            edge_steps: Vec::new(),
                            assumption_proofs: Vec::new(),
                            reg_eq_steps: [None; 128],
                            flag_eq_steps: [None; 8],
                            ov_eq_steps: Vec::new(),
                        },
                        Vec::new(),
                    ));
                }
            }
        }
        // Build edge deduction context (`src_steps` + `arm_hyp` + `extra_hyps`) directly over `src_dag`
        // so all `var_subst`, `node_map`, and `edge_steps` nodes live in `block.nodes`.
        let skip_eager_b4a_merge = slots[0].entry_pub_ranges.len() >= 2 && dest_prs.len() <= 5;
        if self.m3.is_some() && dest_prs.len() >= 2 && !skip_eager_b4a_merge {
            if let Some((ref mut ops_out, true)) = post_edge_ops_out {
                secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                    src_dag,
                    src_ctx,
                    regions,
                    src_dag.num_vars,
                    dest_prs,
                    ops_out,
                );
            }
        }
        let (mut edge_ctx, edge_hyps, edge_hyp_sources) =
            build_edge_deduction_ctx_ext(src_dag, src_ctx, arm_hyp, extra_hyps);
        if self.m3.is_some() && dest_prs.len() >= 2 && !skip_eager_b4a_merge {
            if let Some((ref mut ops_out, false)) = post_edge_ops_out {
                secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                    src_dag,
                    &mut edge_ctx,
                    regions,
                    src_dag.num_vars,
                    dest_prs,
                    ops_out,
                );
            }
        }

        // 0. Skip-if diamond pre-join intercept: when the short straight-line arm reaches `join_rip`,
        //    synthesize one pre-joined `BlockSlot` intersecting `(skip_core, skip_ovs)` with
        //    `(dest_core, dest_ovs)` over pre-`Jcc` assumptions, and defer exploring it until the
        //    skip arm's edge is also attached!
        if (self.m3.is_none() || dest_prs.is_empty())
            && self
                .prejoin_state
                .as_ref()
                .is_some_and(|p| p.join_rip == dest_core.rip && p.loop_scope == loop_scope)
        {
            let mut ps = self.prejoin_state.take().unwrap();
            let v_pre = ps.skip_dag.num_vars;
            if ps.aborted || v_pre > src_dag.num_vars {
                ps.aborted = true;
                self.prejoin_state = Some(ps);
                return Err("prejoin-abort".to_string());
            }
            let id_subst: Vec<u16> = (0..v_pre).map(|v| src_dag.var(v)).collect();
            if let Some(j_idx) = ps.captured_slot {
                match build_edge_cert_to_slot(
                    num_func_vars,
                    &slots[j_idx as usize],
                    j_idx,
                    id_subst,
                    src_dag,
                    &mut edge_ctx,
                    edge_hyps,
                    edge_hyp_sources,
                    dest_core,
                    dest_ovs,
                ) {
                    Ok(edge_rung) => {
                        self.prejoin_state = Some(ps);
                        return Ok((edge_rung, Vec::new()));
                    }
                    Err(_) => {
                        ps.aborted = true;
                        self.prejoin_state = Some(ps);
                        return Err("prejoin-abort".to_string());
                    }
                }
            }
            let Ok(mut skip_to_dest_map) = embed_nodes_into_dag(
                &ps.skip_dag.nodes,
                ps.skip_dag.nodes.len(),
                &id_subst,
                src_dag,
            ) else {
                ps.aborted = true;
                self.prejoin_state = Some(ps);
                return Err("prejoin-abort".to_string());
            };
            let killed_regs = self.entry_dead_regs_win64_cfg(dest_core.rip);
            let mut j_core = ps.skip_core;
            j_core.rip = dest_core.rip;
            for r in 0u8..16u8 {
                let base = (r as usize) * 8;
                let mut all_match = true;
                for k in 0..8usize {
                    let s_chk = edge_ctx.steps.len();
                    let n_chk = src_dag.nodes.len();
                    if prove_abs_byte_embed_subsumes(
                        src_dag,
                        &mut edge_ctx,
                        ps.skip_core.regs[base + k],
                        &skip_to_dest_map,
                        dest_core.regs[base + k],
                    )
                    .is_err()
                    {
                        edge_ctx.rollback_to(src_dag, s_chk, n_chk);
                        all_match = false;
                        break;
                    }
                }
                if !all_match && r != REG_RSP && !killed_regs[r as usize] {
                    // Try packing `ps.skip_core.regs[r]` into a 64-bit `PackBytes` node
                    // (e.g. when a callee-saved register like `%rsi` round-tripped through
                    // `memcpy` as a 64-bit `PubExpr { node: PackBytes(...), byte_idx }`
                    // while the skip arm still holds `[PubExpr(v, 0), Const(0), ...]`).
                    let s_chk = edge_ctx.steps.len();
                    let n_chk = src_dag.nodes.len();
                    if let Some(pn) = raw_word_node_w64(&mut ps.skip_dag, &ps.skip_core.regs, r) {
                        if let Ok(new_map) = embed_nodes_into_dag(
                            &ps.skip_dag.nodes,
                            ps.skip_dag.nodes.len(),
                            &id_subst,
                            src_dag,
                        ) {
                            let mut pack_ok = true;
                            for k in 0..8usize {
                                let dst_b = AbsByte::PubExpr {
                                    node: pn,
                                    byte_idx: k as u8,
                                };
                                if prove_abs_byte_embed_subsumes(
                                    src_dag,
                                    &mut edge_ctx,
                                    dst_b,
                                    &new_map,
                                    dest_core.regs[base + k],
                                )
                                .is_err()
                                {
                                    pack_ok = false;
                                    break;
                                }
                            }
                            if pack_ok {
                                skip_to_dest_map = new_map;
                                for k in 0..8usize {
                                    j_core.regs[base + k] = AbsByte::PubExpr {
                                        node: pn,
                                        byte_idx: k as u8,
                                    };
                                }
                                all_match = true;
                            }
                        }
                    }
                    if !all_match {
                        edge_ctx.rollback_to(src_dag, s_chk, n_chk);
                    }
                }
                if !all_match {
                    if r == REG_RSP || !killed_regs[r as usize] {
                        ps.aborted = true;
                        self.prejoin_state = Some(ps);
                        return Err("prejoin-abort".to_string());
                    }
                    for k in 0..8usize {
                        j_core.regs[base + k] = AbsByte::Secret;
                    }
                }
            }
            let check_flag =
                |dag: &mut SymDag, ectx: &mut ProofCtx, sf: AbsFlag, df: AbsFlag| -> AbsFlag {
                    let s_chk = ectx.steps.len();
                    let n_chk = dag.nodes.len();
                    if prove_abs_flag_embed_subsumes(dag, ectx, sf, &skip_to_dest_map, df).is_ok() {
                        sf
                    } else {
                        ectx.rollback_to(dag, s_chk, n_chk);
                        AbsFlag::Secret
                    }
                };
            j_core.flags.cf = check_flag(
                src_dag,
                &mut edge_ctx,
                ps.skip_core.flags.cf,
                dest_core.flags.cf,
            );
            j_core.flags.pf = check_flag(
                src_dag,
                &mut edge_ctx,
                ps.skip_core.flags.pf,
                dest_core.flags.pf,
            );
            j_core.flags.af = check_flag(
                src_dag,
                &mut edge_ctx,
                ps.skip_core.flags.af,
                dest_core.flags.af,
            );
            j_core.flags.zf = check_flag(
                src_dag,
                &mut edge_ctx,
                ps.skip_core.flags.zf,
                dest_core.flags.zf,
            );
            j_core.flags.sf = check_flag(
                src_dag,
                &mut edge_ctx,
                ps.skip_core.flags.sf,
                dest_core.flags.sf,
            );
            j_core.flags.of = check_flag(
                src_dag,
                &mut edge_ctx,
                ps.skip_core.flags.of,
                dest_core.flags.of,
            );
            j_core.flags.df = check_flag(
                src_dag,
                &mut edge_ctx,
                ps.skip_core.flags.df,
                dest_core.flags.df,
            );
            j_core.flags.if_flag = check_flag(
                src_dag,
                &mut edge_ctx,
                ps.skip_core.flags.if_flag,
                dest_core.flags.if_flag,
            );
            let mut j_ovs: Vec<TrackedMemByte> = Vec::with_capacity(ps.skip_ovs.len());
            for ov in &ps.skip_ovs {
                let reg_is_pub_unk = regions
                    .get(ov.region_idx as usize)
                    .is_some_and(|r| matches!(r.default_class, RegionDefault::PubUnknown));
                let dest_explicit = dest_ovs
                    .iter()
                    .find(|d| d.region_idx == ov.region_idx && d.off == ov.off)
                    .map(|d| d.val);
                if let Some(dest_b) = dest_explicit {
                    let s_chk = edge_ctx.steps.len();
                    let n_chk = src_dag.nodes.len();
                    if prove_abs_byte_embed_subsumes(
                        src_dag,
                        &mut edge_ctx,
                        ov.val,
                        &skip_to_dest_map,
                        dest_b,
                    )
                    .is_ok()
                    {
                        j_ovs.push(*ov);
                    } else {
                        edge_ctx.rollback_to(src_dag, s_chk, n_chk);
                        if reg_is_pub_unk
                            && (matches!(ov.val, AbsByte::Secret)
                                || matches!(dest_b, AbsByte::Secret))
                        {
                            j_ovs.push(TrackedMemByte {
                                region_idx: ov.region_idx,
                                off: ov.off,
                                val: AbsByte::Secret,
                            });
                        }
                    }
                } else if reg_is_pub_unk && matches!(ov.val, AbsByte::Secret) {
                    j_ovs.push(*ov);
                }
            }
            for dov in dest_ovs {
                if matches!(dov.val, AbsByte::Secret)
                    && regions
                        .get(dov.region_idx as usize)
                        .is_some_and(|r| matches!(r.default_class, RegionDefault::PubUnknown))
                    && !ps
                        .skip_ovs
                        .iter()
                        .any(|so| so.region_idx == dov.region_idx && so.off == dov.off)
                {
                    j_ovs.push(*dov);
                }
            }
            let pruned_assumps = prune_dead_assumptions(
                num_func_vars,
                &ps.skip_dag,
                &j_core,
                &j_ovs,
                &ps.skip_assumptions,
            );
            let (j_nodes, j_core_c, j_ovs_c, j_assumps_c) = compact_block_entry(
                func_nodes.len(),
                &ps.skip_dag,
                &j_core,
                &j_ovs,
                &pruned_assumps,
            );
            let j_entry_len = j_nodes.len() as u16;
            let j_idx = slots.len() as u16;
            slots.push(BlockSlot {
                num_vars: v_pre,
                outer_vars: v_pre,
                header_vars: Vec::new(),
                entry_node_len: j_entry_len,
                entry_nodes: std::rc::Rc::new(j_nodes),
                assumptions: j_assumps_c,
                entry_core: j_core_c,
                entry_overrides: j_ovs_c,
                loop_scope,
                parent_loop_scope: loop_scope,
                rep_done_slot: None,
                is_loop_header: false,
                widen_count: 0,
                widen_patches: Vec::new(),
                failed_widens: Vec::new(),
                explored: false,
                entry_pub_ranges: Vec::new(),
                entry_ymm: san_dest_ymm.map(Box::new),
                final_block: None,
            });
            match build_edge_cert_to_slot(
                num_func_vars,
                &slots[j_idx as usize],
                j_idx,
                id_subst,
                src_dag,
                &mut edge_ctx,
                edge_hyps,
                edge_hyp_sources,
                dest_core,
                dest_ovs,
            ) {
                Ok(edge_short) => {
                    ps.captured_slot = Some(j_idx);
                    self.prejoin_state = Some(ps);
                    return Ok((edge_short, Vec::new()));
                }
                Err(_) => {
                    ps.aborted = true;
                    self.prejoin_state = Some(ps);
                    return Err("prejoin-abort".to_string());
                }
            }
        }

        // 1. Check if `loop_scope` (or an enclosing active loop header in `ancestors`)
        //    is an inductive loop header at `dest_core.rip`!
        let dest_sym = self.sym_name(dest_core.rip);
        if dest_sym.contains("panicking") || dest_sym.contains("rust_begin_unwind") {
            return Err(format!(
                "{fn_name} -> reachable panic jump to {dest_sym} @ 0x{:x}",
                dest_core.rip
            ));
        }

        let mut active_header_match: Option<u16> = None;
        let mut cur_scope = loop_scope;
        while let Some(sh_idx) = cur_scope {
            if slots[sh_idx as usize].is_loop_header
                && slots[sh_idx as usize].entry_core.rip == dest_core.rip
            {
                active_header_match = Some(sh_idx);
                break;
            }
            cur_scope = slots[sh_idx as usize].parent_loop_scope;
        }
        if active_header_match.is_none() {
            for &(sc, rip, _) in ancestors.iter().rev() {
                if rip == dest_core.rip {
                    if let Some(sh_idx) = sc {
                        if let Some(s) = slots.get(sh_idx as usize) {
                            if s.is_loop_header
                                && !s.explored
                                && s.entry_core.rip == dest_core.rip
                                && s.outer_vars <= src_dag.num_vars
                            {
                                active_header_match = Some(sh_idx);
                                break;
                            }
                        }
                    }
                }
            }
        }
        if let Some(h_idx) = active_header_match {
            let var_subst = infer_header_var_subst(
                num_func_vars,
                &slots[h_idx as usize],
                src_dag,
                &edge_ctx,
                dest_core,
                dest_ovs,
                true,
                false,
            )?;
            let pre_edge_nodes = src_dag.nodes.len();
            let pre_edge_ctx = edge_ctx.clone();
            if !ymm_subsumes_slot(&slots[h_idx as usize]) {
                self.pending_header_widen = Some(HeaderBackEdgeFailure {
                    h_idx,
                    var_subst,
                    back_dag: src_dag.clone(),
                    back_ctx: pre_edge_ctx,
                    dest_core: *dest_core,
                    dest_ovs: dest_ovs.to_vec(),
                    dest_prs: dest_prs.to_vec(),
                    dest_ymm: dest_ymm.map(|y| Box::new(*y)),
                });
                return Err(format!(
                    "{fn_name}: inductive back-edge YMM state to header block {h_idx} @ 0x{:x} not subsumed",
                    dest_core.rip
                ));
            }
            match build_edge_cert_to_slot(
                num_func_vars,
                &slots[h_idx as usize],
                h_idx,
                var_subst.clone(),
                src_dag,
                &mut edge_ctx,
                edge_hyps,
                edge_hyp_sources,
                dest_core,
                dest_ovs,
            )
            .and_then(|edge| {
                finish_edge_with_secrecy_maps_or_promote(
                    self.m3.is_some(),
                    src_dag,
                    src_ctx,
                    &mut edge_ctx,
                    regions,
                    dest_ovs,
                    edge,
                    dest_prs,
                    &slots[h_idx as usize].entry_pub_ranges,
                    &mut post_edge_ops_out,
                )
            }) {
                Ok((edge, m3_maps)) => {
                    return Ok((edge, m3_maps));
                }
                Err(e) => {
                    src_dag.truncate(pre_edge_nodes);
                    self.pending_header_widen = Some(HeaderBackEdgeFailure {
                        h_idx,
                        var_subst,
                        back_dag: src_dag.clone(),
                        back_ctx: pre_edge_ctx,
                        dest_core: *dest_core,
                        dest_ovs: dest_ovs.to_vec(),
                        dest_prs: dest_prs.to_vec(),
                        dest_ymm: dest_ymm.map(|y| Box::new(*y)),
                    });
                    return Err(format!(
                        "{fn_name}: inductive back-edge to header block {h_idx} @ 0x{:x} failed: {e}",
                        dest_core.rip
                    ));
                }
            }
        }

        // 2. General loop widening + fixpoint iteration when `dest_core.rip` is an ancestor
        //    in `loop_scope` (excluding `rep` string instructions, which use `RepStrategy`).
        let is_rep_target = matches!(
            decode_at_rip(self.code_base, self.code, dest_core.rip),
            Ok((X86Inst::RepMovs { .. } | X86Inst::RepStos { .. }, _))
        );
        let ancestor_visits = ancestors
            .iter()
            .filter(|(sc, rip, _)| *sc == loop_scope && *rip == dest_core.rip)
            .count();
        let is_static_header = self.loop_header_rips.contains(&dest_core.rip);
        if !is_rep_target && ancestor_visits > 0 && (is_static_header || ancestor_visits >= 2) {
            // First check if a sibling branch in the same `loop_scope` already synthesized and
            // completed a loop header `eh_idx` at `dest_core.rip` (e.g. `parse_dhcp_reply` where
            // pad-byte `0x00` and normal options both loop back to `0x1400296eb`)!
            for eh_idx in 0..slots.len() {
                let s = &slots[eh_idx];
                if !s.explored
                    || !s.is_loop_header
                    || s.entry_core.rip != dest_core.rip
                    || s.parent_loop_scope != loop_scope
                    || !ymm_subsumes_slot(s)
                    || !edge_can_subsume_fast(s, dest_core, dest_ovs)
                {
                    continue;
                }
                let saved_src_nodes = src_dag.nodes.len();
                let saved_edge_ctx = edge_ctx.clone();
                if s.outer_vars <= src_dag.num_vars {
                    if let Ok(var_subst) = infer_header_var_subst(
                        num_func_vars,
                        &slots[eh_idx],
                        src_dag,
                        &edge_ctx,
                        dest_core,
                        dest_ovs,
                        false,
                        false,
                    ) {
                        if let Ok((edge, m3_maps)) = build_edge_cert_to_slot(
                            num_func_vars,
                            &slots[eh_idx],
                            eh_idx as u16,
                            var_subst,
                            src_dag,
                            &mut edge_ctx,
                            edge_hyps.clone(),
                            edge_hyp_sources.clone(),
                            dest_core,
                            dest_ovs,
                        )
                        .and_then(|edge| {
                            finish_edge_with_secrecy_maps_or_promote(
                                self.m3.is_some(),
                                src_dag,
                                src_ctx,
                                &mut edge_ctx,
                                regions,
                                dest_ovs,
                                edge,
                                dest_prs,
                                &slots[eh_idx].entry_pub_ranges,
                                &mut post_edge_ops_out,
                            )
                        }) {
                            return Ok((edge, m3_maps));
                        }
                    }
                    src_dag.truncate(saved_src_nodes);
                    edge_ctx = saved_edge_ctx.clone();
                }
                if s.outer_vars > num_func_vars {
                    if let Ok(var_subst) = infer_header_var_subst(
                        num_func_vars,
                        &slots[eh_idx],
                        src_dag,
                        &edge_ctx,
                        dest_core,
                        dest_ovs,
                        false,
                        true,
                    ) {
                        if let Ok((edge, m3_maps)) = build_edge_cert_to_slot(
                            num_func_vars,
                            &slots[eh_idx],
                            eh_idx as u16,
                            var_subst,
                            src_dag,
                            &mut edge_ctx,
                            edge_hyps.clone(),
                            edge_hyp_sources.clone(),
                            dest_core,
                            dest_ovs,
                        )
                        .and_then(|edge| {
                            finish_edge_with_secrecy_maps_or_promote(
                                self.m3.is_some(),
                                src_dag,
                                src_ctx,
                                &mut edge_ctx,
                                regions,
                                dest_ovs,
                                edge,
                                dest_prs,
                                &slots[eh_idx].entry_pub_ranges,
                                &mut post_edge_ops_out,
                            )
                        }) {
                            return Ok((edge, m3_maps));
                        }
                    }
                    src_dag.truncate(saved_src_nodes);
                    edge_ctx = saved_edge_ctx;
                }
            }

            let (snap_pos, snap) = ancestors
                .iter()
                .enumerate()
                .rev()
                .find_map(|(pos, (sc, rip, sn))| {
                    if *sc == loop_scope && *rip == dest_core.rip {
                        sn.as_ref().map(|s| (pos, s.clone()))
                    } else {
                        None
                    }
                })
                .ok_or_else(|| {
                    format!(
                        "{fn_name}: missing loop snapshot @ 0x{:x} (visits={ancestor_visits})",
                        dest_core.rip
                    )
                })?;

            let flag_consts_snap = self.last_flag_consts.clone();
            let mut synth_enclosing_scopes: Vec<Option<u16>> = vec![loop_scope];
            let mut synth_active_hdr_rips: Vec<u64> = Vec::new();
            let mut enclosing_header_vars: Option<u16> = ancestors
                .iter()
                .filter(|(_, rip, _)| {
                    *rip != dest_core.rip
                        && self.loop_header_rips.contains(rip)
                        && self.can_reach_rip_without(dest_core.rip, *rip, &[])
                })
                .filter_map(|(_, _, s)| s.as_ref().map(|sn| sn.dag.num_vars))
                .max();
            {
                let mut cur = loop_scope;
                while let Some(hi) = cur {
                    let hs = &slots[hi as usize];
                    let h_rip = hs.entry_core.rip;
                    if !synth_active_hdr_rips.contains(&h_rip) {
                        synth_active_hdr_rips.push(h_rip);
                    }
                    if dest_core.rip != h_rip
                        && enclosing_header_vars.is_none_or(|m| hs.outer_vars > m)
                        && self.can_reach_rip_without(dest_core.rip, h_rip, &[])
                    {
                        enclosing_header_vars = Some(hs.outer_vars);
                    }
                    cur = hs.parent_loop_scope;
                    if !synth_enclosing_scopes.contains(&cur) {
                        synth_enclosing_scopes.push(cur);
                    }
                }
            }
            for (sc, rip, s) in ancestors[..snap_pos].iter().rev() {
                let Some(sn) = s else {
                    continue;
                };
                if enclosing_header_vars.is_some_and(|m| sn.dag.num_vars <= m) {
                    continue;
                }
                if *rip != dest_core.rip
                    && self.loop_header_rips.contains(rip)
                    && synth_enclosing_scopes.contains(sc)
                    && !synth_active_hdr_rips.contains(rip)
                    && self.can_reach_rip_without(dest_core.rip, *rip, &synth_active_hdr_rips)
                {
                    enclosing_header_vars = Some(sn.dag.num_vars);
                }
            }
            let min_outer_vars = enclosing_header_vars
                .unwrap_or(num_func_vars)
                .max(num_func_vars);
            let prune_dead_assumps = loop_scope.is_none() && enclosing_header_vars.is_none();
            let hdr_killed_regs = if self.m2.is_some() {
                self.entry_dead_regs_cfg(dest_core.rip)
            } else {
                [false; 16]
            };
            let eval_reg_const_u64 = |dag: &SymDag, regs: &[AbsByte; 128], r: u8| -> Option<u64> {
                let base = (r as usize) * 8;
                if (0..8).all(|k| matches!(regs[base + k], AbsByte::Const(_))) {
                    let mut v = 0u64;
                    for k in 0..8 {
                        if let AbsByte::Const(b) = regs[base + k] {
                            v |= (b as u64) << (8 * k);
                        }
                    }
                    return Some(v);
                }
                if let AbsByte::PubExpr { node, byte_idx: 0 } = regs[base] {
                    if (1..8).all(|k| {
                        regs[base + k]
                            == AbsByte::PubExpr {
                                node,
                                byte_idx: k as u8,
                            }
                    }) {
                        return dag.eval_ground_u64(node);
                    }
                }
                None
            };
            let mut inv_const_regs = [None; 16];
            for r in 0u8..16u8 {
                if r == REG_RSP {
                    continue;
                }
                if let (Some(sv), Some(bv)) = (
                    eval_reg_const_u64(&snap.dag, &snap.core.regs, r),
                    eval_reg_const_u64(src_dag, &dest_core.regs, r),
                ) {
                    if sv == bv && sv > 0 && sv <= 65536 {
                        inv_const_regs[r as usize] = Some(sv);
                    }
                }
            }
            let body_cmp_guards = collect_loop_body_cmp_guards(
                self.code_base,
                self.code,
                dest_core.rip,
                &inv_const_regs,
            );
            if self.m3.is_some() && dest_prs.len() + 2 <= uws_x86_ct::symbolic::cert::MAX_PUB_RANGES
            {
                if let Some((ops_out, in_block_steps)) = post_edge_ops_out.as_mut() {
                    let mut promoted_runs = 0usize;
                    let proof_ctx: &mut ProofCtx = if *in_block_steps {
                        src_ctx
                    } else {
                        &mut edge_ctx
                    };
                    'outer_promo: for (ridx, &reg) in regions.iter().enumerate() {
                        if !region_uses_overrides_exec(reg.kind)
                            || reg.is_dma
                            || !matches!(reg.default_class, RegionDefault::Secret)
                        {
                            continue;
                        }
                        let r_u8 = ridx as u8;
                        if dest_ovs
                            .iter()
                            .any(|ov| ov.region_idx == r_u8 && matches!(ov.val, AbsByte::Param(_)))
                        {
                            continue;
                        }
                        let mut byte_map = std::collections::BTreeMap::<u32, bool>::new();
                        for ov in dest_ovs {
                            if ov.region_idx == r_u8 {
                                let was_pub_at_entry = matches!(
                                    lookup_override_local(&snap.ovs, r_u8, ov.off),
                                    Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                );
                                if !was_pub_at_entry {
                                    byte_map.insert(
                                        ov.off,
                                        matches!(
                                            ov.val,
                                            AbsByte::Const(_) | AbsByte::PubExpr { .. }
                                        ),
                                    );
                                }
                            }
                        }
                        let mut runs: Vec<(u64, u64)> = Vec::new();
                        let mut cur_run: Option<(u64, u64)> = None;
                        for (off, is_pub) in byte_map {
                            let off64 = off as u64;
                            if is_pub {
                                match cur_run {
                                    Some((lo, hi)) if off64 == hi => {
                                        cur_run = Some((lo, off64 + 1));
                                    }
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
                        for (run_lo, run_hi) in runs {
                            if promoted_runs >= 4
                                || dest_prs.len() + 2 > uws_x86_ct::symbolic::cert::MAX_PUB_RANGES
                            {
                                break 'outer_promo;
                            }
                            let run_len = run_hi - run_lo;
                            if run_len == 0 || run_len > 256 || run_hi > (u32::MAX as u64) {
                                continue;
                            }
                            let any_new_in_iter0 = (run_lo..run_hi).any(|off| {
                                !matches!(
                                    lookup_override_local(&snap.ovs, r_u8, off as u32),
                                    Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                )
                            });
                            if !any_new_in_iter0 {
                                continue;
                            }
                            let mut already_covered = false;
                            let sn = src_dag.nodes.len();
                            let ss = proof_ctx.steps.len();
                            let off_n = src_dag.const_u64(run_lo);
                            let len_n = src_dag.const_u64(run_len);
                            for &pr in dest_prs.iter() {
                                if pr.region_idx != r_u8 {
                                    continue;
                                }
                                let sn_i = src_dag.nodes.len();
                                let ss_i = proof_ctx.steps.len();
                                if secrecy_pub_ranges::prove_subrange_contained(
                                    src_dag,
                                    proof_ctx,
                                    off_n,
                                    len_n,
                                    pr.off_node,
                                    pr.len_node,
                                )
                                .is_some()
                                {
                                    already_covered = true;
                                    proof_ctx.rollback_to(src_dag, ss, sn);
                                    break;
                                }
                                proof_ctx.rollback_to(src_dag, ss_i, sn_i);
                            }
                            if !already_covered {
                                proof_ctx.rollback_to(src_dag, ss, sn);
                                if secrecy_pub_ranges::try_synthesize_b4b_promote_ovs(
                                    src_dag,
                                    proof_ctx,
                                    regions,
                                    dest_ovs,
                                    dest_prs,
                                    ops_out,
                                    r_u8,
                                    Some(run_lo),
                                    Some(run_len),
                                ) {
                                    promoted_runs += 1;
                                }
                            }
                        }
                    }
                    if promoted_runs > 0 && dest_prs.len() >= 2 {
                        let pr_var_bound = dest_prs
                            .iter()
                            .map(|p| {
                                secrecy_pub_ranges::max_node_var_bound(src_dag, p.off_node).max(
                                    secrecy_pub_ranges::max_node_var_bound(src_dag, p.len_node),
                                )
                            })
                            .max()
                            .unwrap_or(0);
                        secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                            src_dag,
                            proof_ctx,
                            regions,
                            pr_var_bound,
                            dest_prs,
                            ops_out,
                        );
                    }
                }
            }
            let synth = synthesize_loop_header_with_guards(
                num_func_vars,
                min_outer_vars,
                prune_dead_assumps,
                regions,
                &snap,
                src_dag,
                &mut edge_ctx,
                dest_core,
                dest_ovs,
                dest_prs,
                &flag_consts_snap,
                &hdr_killed_regs,
                &body_cmp_guards,
                self.m3.is_some(),
            )
            .map_err(|e| {
                format!(
                    "{fn_name}: @ 0x{:x} (scope={loop_scope:?}): {e}",
                    dest_core.rip
                )
            })?;

            let (h_nodes, h_core, h_ovs_comp, h_assumps_comp, h_prs_comp) =
                compact_block_entry_with_pub_ranges(
                    func_nodes.len(),
                    &synth.dag,
                    &synth.core,
                    &synth.ovs,
                    &synth.assumptions,
                    &synth.prs,
                );
            let h_idx = slots.len() as u16;
            let h_entry_len = h_nodes.len() as u16;
            slots.push(BlockSlot {
                num_vars: synth.dag.num_vars,
                outer_vars: synth.outer_vars,
                header_vars: synth.header_vars,
                entry_node_len: h_entry_len,
                entry_nodes: std::rc::Rc::new(h_nodes),
                assumptions: h_assumps_comp,
                entry_core: h_core,
                entry_overrides: h_ovs_comp,
                loop_scope: Some(h_idx),
                parent_loop_scope: loop_scope,
                rep_done_slot: None,
                is_loop_header: true,
                widen_count: 0,
                widen_patches: Vec::new(),
                failed_widens: Vec::new(),
                explored: false,
                entry_pub_ranges: h_prs_comp,
                entry_ymm: san_dest_ymm.map(Box::new),
                final_block: None,
            });

            // Fixpoint iteration: explore `H` (`slots[h_idx]`); if an inductive back-edge `H -> H`
            // fails because an inner path in `H` clobbers a register/flag/override or invalidates
            // a candidate assumption, monotonically widen `slots[h_idx]` and re-explore `H`!
            // On multi-block outer loops in M2, converge the loop body first (skipping edges that
            // exit `h_idx`) so fixpoint widening never explores and discards a large post-loop tail.
            let loop_written_rsp_disps = self.collect_loop_written_rsp_disps_in_context(
                dest_core.rip,
                &synth_active_hdr_rips,
                &ancestors[..snap_pos],
            );
            let is_single_block_loop = {
                let mut cur = dest_core.rip;
                let mut single = false;
                for _ in 0..32 {
                    let Ok((inst, ilen)) = decode_at_rip(self.code_base, self.code, cur) else {
                        break;
                    };
                    cur = cur.wrapping_add(ilen as u64);
                    match inst {
                        X86Inst::Jcc { target, .. } => {
                            single = target == dest_core.rip;
                            break;
                        }
                        X86Inst::Jmp { .. }
                        | X86Inst::Call { .. }
                        | X86Inst::Ret
                        | X86Inst::Ud2
                        | X86Inst::Hlt
                        | X86Inst::Iretq => break,
                        _ => {}
                    }
                }
                single
            };
            let mut body_only_phase = self.m2.is_some()
                && self.body_only_header.is_none()
                && loop_scope.is_none()
                && !is_single_block_loop;
            for _fix_iter in 0..24 {
                let saved_slots = slots.clone();
                let saved_rets = ret_sites.clone();
                let saved_anc_len = ancestors.len();
                let saved_src_nodes = src_dag.nodes.len();
                let saved_edge_ctx = edge_ctx.clone();
                let saved_dest_prs = dest_prs.clone();
                let saved_ops_len = post_edge_ops_out.as_ref().map(|(o, _)| o.len());
                let saved_src_ctx_fix = post_edge_ops_out
                    .as_ref()
                    .filter(|(_, ib)| *ib)
                    .map(|_| src_ctx.clone());
                self.pending_header_widen = None;

                let var_subst = infer_header_var_subst(
                    num_func_vars,
                    &slots[h_idx as usize],
                    src_dag,
                    &edge_ctx,
                    dest_core,
                    dest_ovs,
                    false,
                    false,
                )?;
                let pre_edge_nodes = src_dag.nodes.len();
                let pre_edge_ctx = edge_ctx.clone();
                let (edge, m3_maps) = match build_edge_cert_to_slot(
                    num_func_vars,
                    &slots[h_idx as usize],
                    h_idx,
                    var_subst.clone(),
                    src_dag,
                    &mut edge_ctx,
                    edge_hyps.clone(),
                    edge_hyp_sources.clone(),
                    dest_core,
                    dest_ovs,
                )
                .and_then(|edge| {
                    finish_edge_with_secrecy_maps_or_promote(
                        self.m3.is_some(),
                        src_dag,
                        src_ctx,
                        &mut edge_ctx,
                        regions,
                        dest_ovs,
                        edge,
                        dest_prs,
                        &slots[h_idx as usize].entry_pub_ranges,
                        &mut post_edge_ops_out,
                    )
                }) {
                    Ok(em) => em,
                    Err(e) => {
                        src_dag.truncate(pre_edge_nodes);
                        let fail = HeaderBackEdgeFailure {
                            h_idx,
                            var_subst,
                            back_dag: src_dag.clone(),
                            back_ctx: pre_edge_ctx,
                            dest_core: *dest_core,
                            dest_ovs: dest_ovs.to_vec(),
                            dest_prs: dest_prs.to_vec(),
                            dest_ymm: dest_ymm.map(|y| Box::new(*y)),
                        };
                        *slots = saved_slots;
                        *ret_sites = saved_rets;
                        ancestors.truncate(saved_anc_len);
                        src_dag.truncate(saved_src_nodes);
                        edge_ctx = saved_edge_ctx;
                        *dest_prs = saved_dest_prs;
                        if let (Some((ops_out, _)), Some(ol)) =
                            (post_edge_ops_out.as_mut(), saved_ops_len)
                        {
                            ops_out.truncate(ol);
                        }
                        if let Some(sc) = saved_src_ctx_fix {
                            *src_ctx = sc;
                        }
                        if widen_header_slot(
                            &mut slots[h_idx as usize],
                            func_nodes.len(),
                            regions,
                            &loop_written_rsp_disps,
                            self.m3.is_some(),
                            fail,
                        ) {
                            continue;
                        }
                        return Err(format!(
                            "{fn_name}: iter-0 back-edge to synthesized header @ 0x{:x} failed: {e}",
                            dest_core.rip
                        ));
                    }
                };

                let saved_body_only = self.body_only_header;
                let saved_widen_depth_base = self.widen_depth_base;
                let saved_widen_rollbacks = self.widen_rollbacks;
                if body_only_phase {
                    self.body_only_header = Some(h_idx);
                }
                self.widen_depth_base = self.widen_depth;
                self.widen_rollbacks = 0;
                let mut h_ancestors = ancestors[..=snap_pos].to_vec();
                let body_res = self.explore_block_dfs(
                    fn_name,
                    num_func_vars,
                    ret_addr_node,
                    func_nodes,
                    regions,
                    h_idx as usize,
                    &mut h_ancestors,
                    slots,
                    ret_sites,
                );
                self.body_only_header = saved_body_only;
                self.widen_depth_base = saved_widen_depth_base;
                self.widen_rollbacks = saved_widen_rollbacks;
                let restore_fix_iter_prs =
                    |dest_prs: &mut Vec<PubMemRange>,
                     post_edge_ops_out: &mut Option<(&mut Vec<PubRangeOp>, bool)>,
                     src_ctx: &mut ProofCtx| {
                        *dest_prs = saved_dest_prs;
                        if let (Some((ops_out, _)), Some(ol)) =
                            (post_edge_ops_out.as_mut(), saved_ops_len)
                        {
                            ops_out.truncate(ol);
                        }
                        if let Some(sc) = saved_src_ctx_fix {
                            *src_ctx = sc;
                        }
                    };
                match body_res {
                    Ok(()) => {
                        if body_only_phase {
                            *slots = saved_slots;
                            *ret_sites = saved_rets;
                            ancestors.truncate(saved_anc_len);
                            src_dag.truncate(saved_src_nodes);
                            edge_ctx = saved_edge_ctx;
                            restore_fix_iter_prs(dest_prs, &mut post_edge_ops_out, src_ctx);
                            body_only_phase = false;
                            continue;
                        }
                        return Ok((edge, m3_maps));
                    }
                    Err(err_msg) => {
                        let maybe_fail = self.pending_header_widen.take();
                        if let Some(fail) = maybe_fail {
                            if fail.h_idx == h_idx {
                                if self.trace_hot && slots.len() > saved_slots.len() + 40 {
                                    eprintln!(
                                        "  [HOT LOOP-RETRY] {} fix_iter={_fix_iter} body_only={body_only_phase} h_idx={h_idx} rip=0x{:x} body_slots={} err={}",
                                        fn_name,
                                        slots[h_idx as usize].entry_core.rip,
                                        slots.len().saturating_sub(saved_slots.len()),
                                        err_msg.chars().take(160).collect::<String>(),
                                    );
                                }
                                *slots = saved_slots;
                                *ret_sites = saved_rets;
                                ancestors.truncate(saved_anc_len);
                                src_dag.truncate(saved_src_nodes);
                                edge_ctx = saved_edge_ctx;
                                restore_fix_iter_prs(dest_prs, &mut post_edge_ops_out, src_ctx);
                                if widen_header_slot(
                                    &mut slots[h_idx as usize],
                                    func_nodes.len(),
                                    regions,
                                    &loop_written_rsp_disps,
                                    self.m3.is_some(),
                                    fail,
                                ) {
                                    continue;
                                }
                                if body_only_phase && !err_msg.contains("TIMEOUT") {
                                    body_only_phase = false;
                                    continue;
                                }
                                return Err(err_msg);
                            } else if !body_only_phase {
                                // Propagate failure belonging to an enclosing outer loop header!
                                self.pending_header_widen = Some(fail);
                            }
                        }
                        if body_only_phase && !err_msg.contains("TIMEOUT") {
                            *slots = saved_slots;
                            *ret_sites = saved_rets;
                            ancestors.truncate(saved_anc_len);
                            src_dag.truncate(saved_src_nodes);
                            edge_ctx = saved_edge_ctx;
                            restore_fix_iter_prs(dest_prs, &mut post_edge_ops_out, src_ctx);
                            body_only_phase = false;
                            continue;
                        }
                        restore_fix_iter_prs(dest_prs, &mut post_edge_ops_out, src_ctx);
                        return Err(err_msg);
                    }
                }
            }
            return Err(format!(
                "{fn_name}: loop header fixpoint exceeded 16 widen passes @ 0x{:x}",
                dest_core.rip
            ));
        }

        // 3. Check for an existing explored non-header block at `(dest_core.rip, loop_scope)`
        // with compatible ground GPR signature and same `num_vars` (diamond / multi-exit join!).
        let is_ancestor_rip = ancestors
            .iter()
            .any(|&(sc, rip, _)| sc == loop_scope && rip == dest_core.rip);
        let in_active_loop = loop_scope.is_some_and(|h_idx| {
            let h_rip = slots[h_idx as usize].entry_core.rip;
            dest_core.rip == h_rip || self.can_reach_rip_without(dest_core.rip, h_rip, &[])
        });
        let mut enclosing_scopes: Vec<Option<u16>> = vec![loop_scope];
        let mut active_hdr_rips: Vec<u64> = Vec::new();
        let mut min_snap_vars: u16 = 0;
        {
            let mut cur = loop_scope;
            while let Some(h_idx) = cur {
                let h_slot = &slots[h_idx as usize];
                let h_rip = h_slot.entry_core.rip;
                if !active_hdr_rips.contains(&h_rip) {
                    active_hdr_rips.push(h_rip);
                }
                if h_slot.outer_vars > min_snap_vars
                    && (dest_core.rip == h_rip
                        || self.can_reach_rip_without(dest_core.rip, h_rip, &[]))
                {
                    min_snap_vars = h_slot.outer_vars;
                }
                cur = h_slot.parent_loop_scope;
                if !enclosing_scopes.contains(&cur) {
                    enclosing_scopes.push(cur);
                }
            }
        }
        for (sc, a_rip, sn) in ancestors.iter().rev() {
            let Some(s) = sn else {
                continue;
            };
            if s.dag.num_vars <= min_snap_vars || s.dag.num_vars > src_dag.num_vars {
                continue;
            }
            if !self.loop_header_rips.contains(a_rip) {
                continue;
            }
            let same_scope_hit = *sc == loop_scope
                && (*a_rip == dest_core.rip
                    || self.can_reach_rip_without(dest_core.rip, *a_rip, &[]));
            let outer_scope_hit = !same_scope_hit
                && enclosing_scopes.contains(sc)
                && !active_hdr_rips.contains(a_rip)
                && (*a_rip == dest_core.rip
                    || self.can_reach_rip_without(dest_core.rip, *a_rip, &active_hdr_rips));
            if same_scope_hit || outer_scope_hit {
                min_snap_vars = s.dag.num_vars;
            }
        }
        min_snap_vars = min_snap_vars.min(src_dag.num_vars);

        if !is_ancestor_rip && self.prejoin_state.is_none() {
            // Pass 0: Direct subsumption into an already-completed loop header at `dest_core.rip`
            // in the same enclosing `parent_loop_scope` (avoids re-exploring a large loop body
            // from scratch for every pre-loop diamond path, e.g. `GET`/`HEAD`/`POST` -> headers).
            for eh_idx in 0..slots.len() {
                let s = &slots[eh_idx];
                if !s.explored
                    || !s.is_loop_header
                    || s.entry_core.rip != dest_core.rip
                    || s.parent_loop_scope != loop_scope
                    || !ymm_subsumes_slot(s)
                    || !edge_can_subsume_fast(s, dest_core, dest_ovs)
                {
                    continue;
                }
                let saved_nodes_len = src_dag.nodes.len();
                let saved_ctx = edge_ctx.clone();
                let try_outer_infer = s.outer_vars > src_dag.num_vars;
                if !try_outer_infer {
                    if let Ok(var_subst) = infer_header_var_subst(
                        num_func_vars,
                        &slots[eh_idx],
                        src_dag,
                        &edge_ctx,
                        dest_core,
                        dest_ovs,
                        false,
                        false,
                    ) {
                        if let Ok((edge, m3_maps)) = build_edge_cert_to_slot(
                            num_func_vars,
                            &slots[eh_idx],
                            eh_idx as u16,
                            var_subst,
                            src_dag,
                            &mut edge_ctx,
                            edge_hyps.clone(),
                            edge_hyp_sources.clone(),
                            dest_core,
                            dest_ovs,
                        )
                        .and_then(|edge| {
                            finish_edge_with_secrecy_maps_or_promote(
                                self.m3.is_some(),
                                src_dag,
                                src_ctx,
                                &mut edge_ctx,
                                regions,
                                dest_ovs,
                                edge,
                                dest_prs,
                                &slots[eh_idx].entry_pub_ranges,
                                &mut post_edge_ops_out,
                            )
                        }) {
                            return Ok((edge, m3_maps));
                        }
                    }
                    src_dag.truncate(saved_nodes_len);
                    edge_ctx = saved_ctx.clone();
                }
                if s.outer_vars > num_func_vars {
                    if let Ok(var_subst) = infer_header_var_subst(
                        num_func_vars,
                        &slots[eh_idx],
                        src_dag,
                        &edge_ctx,
                        dest_core,
                        dest_ovs,
                        false,
                        true,
                    ) {
                        if let Ok((edge, m3_maps)) = build_edge_cert_to_slot(
                            num_func_vars,
                            &slots[eh_idx],
                            eh_idx as u16,
                            var_subst,
                            src_dag,
                            &mut edge_ctx,
                            edge_hyps.clone(),
                            edge_hyp_sources.clone(),
                            dest_core,
                            dest_ovs,
                        )
                        .and_then(|edge| {
                            finish_edge_with_secrecy_maps_or_promote(
                                self.m3.is_some(),
                                src_dag,
                                src_ctx,
                                &mut edge_ctx,
                                regions,
                                dest_ovs,
                                edge,
                                dest_prs,
                                &slots[eh_idx].entry_pub_ranges,
                                &mut post_edge_ops_out,
                            )
                        }) {
                            return Ok((edge, m3_maps));
                        }
                    }
                    src_dag.truncate(saved_nodes_len);
                    edge_ctx = saved_ctx;
                }
            }

            let src_ground_sig = ground_gpr_signature(src_dag, &dest_core.regs);
            let is_secret_rw_region = |ri: u8| -> bool {
                (ri as usize) >= 3
                    && regions.get(ri as usize).is_some_and(|r| {
                        matches!(r.kind, RegionKind::BufferRw)
                            && matches!(r.default_class, RegionDefault::Secret)
                    })
            };
            let has_secret_rw_out =
                self.m3.is_some() && (3..regions.len()).any(|i| is_secret_rw_region(i as u8));
            let has_m3_pub_ret = self.m3.is_some()
                && !ret_sites.is_empty()
                && (ret_sites
                    .iter()
                    .all(|rs| !matches!(rs.post_ret_regs[0], AbsByte::Secret))
                    || ret_sites
                        .iter()
                        .all(|rs| !matches!(rs.post_ret_regs[16], AbsByte::Secret)));
            let same_rip_rsp_slots =
                if self.m3.is_some() && (in_active_loop || has_secret_rw_out || has_m3_pub_ret) {
                    slots
                        .iter()
                        .filter(|s| {
                            s.explored
                                && s.entry_core.rip == dest_core.rip
                                && (s.loop_scope == loop_scope
                                    || (!in_active_loop && s.loop_scope.is_none()))
                                && slot_ground_gpr_signature(s)[REG_RSP as usize]
                                    == src_ground_sig[REG_RSP as usize]
                        })
                        .count()
                } else {
                    0
                };
            let dest_secret_rw_summary: Vec<(u8, usize, bool)> =
                if has_secret_rw_out && !in_active_loop {
                    let mut seen_r = 0u64;
                    let mut out = Vec::new();
                    for pr in dest_prs.iter() {
                        if !is_secret_rw_region(pr.region_idx) {
                            continue;
                        }
                        let bit = 1u64.checked_shl(pr.region_idx as u32).unwrap_or(0);
                        if (seen_r & bit) != 0 {
                            continue;
                        }
                        seen_r |= bit;
                        let dest_cnt = dest_prs
                            .iter()
                            .filter(|p| p.region_idx == pr.region_idx)
                            .count();
                        let dest_has_sym = dest_prs.iter().any(|p| {
                            p.region_idx == pr.region_idx
                                && src_dag.eval_ground_u64(p.len_node).is_none()
                        });
                        out.push((pr.region_idx, dest_cnt, dest_has_sym));
                    }
                    out
                } else {
                    Vec::new()
                };
            let dest_has_extra_secret_rw_pr =
                |slot_prs: &[PubMemRange], slot_nodes: &[SymNode]| -> bool {
                    for &(r_idx, dest_cnt, dest_has_sym) in &dest_secret_rw_summary {
                        let slot_cnt = slot_prs.iter().filter(|p| p.region_idx == r_idx).count();
                        if dest_cnt > slot_cnt {
                            return true;
                        }
                        if dest_has_sym {
                            let slot_has_sym = slot_prs.iter().any(|p| {
                                p.region_idx == r_idx
                                    && !matches!(
                                        slot_nodes.get(p.len_node as usize),
                                        Some(SymNode::Const(_))
                                    )
                            });
                            if !slot_has_sym {
                                return true;
                            }
                        }
                    }
                    false
                };

            // Pass 1: Direct subsumption into an existing slot whose ground GPRs already subsume `src_ground_sig`
            // (`slot_sig[r].is_none() || slot_sig[r] == src_ground_sig[r]`), zero widening or re-exploration!
            let mut pass1_tries = 0usize;
            for c_idx in 0..slots.len() {
                let s = &slots[c_idx];
                if !s.explored || s.is_loop_header || s.entry_core.rip != dest_core.rip {
                    continue;
                }
                let scope_ok = (s.loop_scope == loop_scope
                    || (!in_active_loop && s.loop_scope.is_none()))
                    && s.num_vars >= min_snap_vars;
                if !scope_ok {
                    continue;
                }
                if has_secret_rw_out
                    && !in_active_loop
                    && same_rip_rsp_slots < 8
                    && dest_has_extra_secret_rw_pr(&s.entry_pub_ranges, &s.entry_nodes)
                {
                    continue;
                }
                let slot_sig = slot_ground_gpr_signature(s);
                if !(0..16).all(|r| slot_sig[r].is_none() || slot_sig[r] == src_ground_sig[r])
                    || !ymm_subsumes_slot(s)
                    || !edge_can_subsume_fast(s, dest_core, dest_ovs)
                {
                    continue;
                }
                pass1_tries += 1;
                if pass1_tries > 4 {
                    break;
                }
                let saved_nodes_len = src_dag.nodes.len();
                let saved_ctx = edge_ctx.clone();
                if s.num_vars <= src_dag.num_vars {
                    let id_subst: Vec<u16> = (0..s.num_vars).map(|v| src_dag.var(v)).collect();
                    if let Ok((edge, m3_maps)) = build_edge_cert_to_slot(
                        num_func_vars,
                        &slots[c_idx],
                        c_idx as u16,
                        id_subst,
                        src_dag,
                        &mut edge_ctx,
                        edge_hyps.clone(),
                        edge_hyp_sources.clone(),
                        dest_core,
                        dest_ovs,
                    )
                    .and_then(|edge| {
                        finish_edge_with_secrecy_maps_or_promote(
                            self.m3.is_some(),
                            src_dag,
                            src_ctx,
                            &mut edge_ctx,
                            regions,
                            dest_ovs,
                            edge,
                            dest_prs,
                            &slots[c_idx].entry_pub_ranges,
                            &mut post_edge_ops_out,
                        )
                    }) {
                        self.record_hot_edge(dest_core.rip, |s| s.pass1_hits += 1);
                        return Ok((edge, m3_maps));
                    }
                    src_dag.truncate(saved_nodes_len);
                    edge_ctx = saved_ctx.clone();
                }
                let slot_fixed_vars = if let Some(h) = s.loop_scope {
                    slots[h as usize]
                        .num_vars
                        .max(num_func_vars)
                        .max(min_snap_vars)
                } else {
                    num_func_vars.max(min_snap_vars)
                };
                if s.num_vars > slot_fixed_vars {
                    if let Some(cand_subst) = infer_slot_var_subst_for_join(
                        slot_fixed_vars,
                        &slots[c_idx],
                        src_dag,
                        &edge_ctx,
                        dest_core,
                        dest_ovs,
                        &[false; 16],
                    ) {
                        if let Ok((edge, m3_maps)) = build_edge_cert_to_slot(
                            num_func_vars,
                            &slots[c_idx],
                            c_idx as u16,
                            cand_subst,
                            src_dag,
                            &mut edge_ctx,
                            edge_hyps.clone(),
                            edge_hyp_sources.clone(),
                            dest_core,
                            dest_ovs,
                        )
                        .and_then(|edge| {
                            finish_edge_with_secrecy_maps_or_promote(
                                self.m3.is_some(),
                                src_dag,
                                src_ctx,
                                &mut edge_ctx,
                                regions,
                                dest_ovs,
                                edge,
                                dest_prs,
                                &slots[c_idx].entry_pub_ranges,
                                &mut post_edge_ops_out,
                            )
                        }) {
                            self.record_hot_edge(dest_core.rip, |s| s.pass1_hits += 1);
                            return Ok((edge, m3_maps));
                        }
                    }
                    src_dag.truncate(saved_nodes_len);
                    edge_ctx = saved_ctx;
                }
            }

            // Pass 2: Widen a compatible candidate `slots[c_idx]` in place (preferring 0 ground-GPR
            // mismatches), rolling back cleanly if re-exploration fails! Track nested rollbacks
            // inside an active outer speculative widen to prevent 2^D backtracking cascades while
            // allowing arbitrarily deep chains of successful sequential diamond joins.
            let rsp_off: Option<u32> = raw_word_node_w64(src_dag, &dest_core.regs, REG_RSP)
                .and_then(|rsp_n| {
                    let sb_node = regions[0].base_node;
                    let (root, disp) = src_dag.as_base_plus_disp(rsp_n);
                    if root == sb_node {
                        u32::try_from(disp).ok()
                    } else if let (Some(rc), Some(sbc)) =
                        (src_dag.eval_ground_u64(rsp_n), src_dag.const_of(sb_node))
                    {
                        rc.checked_sub(sbc).and_then(|d| u32::try_from(d).ok())
                    } else {
                        None
                    }
                });
            let dead_stack_rsp_off: Option<u32> = if self.m2.is_some()
                && (matches!(regions[0].default_class, RegionDefault::PubUnknown)
                    || self.m3.is_some())
            {
                rsp_off
            } else {
                None
            };

            let (killed_regs, killed_reg_bytes, flags_killed) = if self.m2.is_some() {
                let (mut kb, fk) = compute_entry_killed_reg_bytes_flags(
                    self.code_base,
                    self.code,
                    dest_core.rip,
                    false,
                    |t| self.is_chkstk_at(t),
                );
                let dead_cfg = self.entry_dead_regs_cfg(dest_core.rip);
                let mut k = [false; 16];
                for r in 0..16usize {
                    if dead_cfg[r] {
                        kb[r] = 0xFF;
                    }
                    k[r] = kb[r] == 0xFF;
                }
                (k, kb, fk)
            } else {
                ([false; 16], [0u8; 16], false)
            };
            let ret_must_pub_bytes: [u8; 2] = if self.m2.is_some() && !ret_sites.is_empty() {
                let pub_byte_mask = |r: usize| -> u8 {
                    let mut mask = 0u8;
                    for b in 0..8usize {
                        if ret_sites
                            .iter()
                            .all(|rs| !matches!(rs.post_ret_regs[r * 8 + b], AbsByte::Secret))
                        {
                            mask |= 1u8 << b;
                        }
                    }
                    mask
                };
                [pub_byte_mask(0), pub_byte_mask(2)]
            } else {
                [0, 0]
            };
            let (base_must_pub_bytes, ptr_combine_deps) = if self.m2.is_some() {
                compute_entry_must_pub_bytes_ext(
                    self.code_base,
                    self.code,
                    dest_core.rip,
                    |t| self.is_chkstk_at(t),
                    |t| self.block_is_local_panic(t),
                    ret_must_pub_bytes,
                    self.m3.is_some(),
                )
            } else {
                ([0u8; 16], [0u16; 16])
            };

            let dest_ptr_mask = if self.m2.is_some() {
                core_ptr_reg_mask(dest_core, &src_dag.nodes, regions)
            } else {
                0
            };
            let dest_stack_ov_map = (self.m2.is_some() && dest_ovs.len() >= 12).then(|| {
                let mut m: uws_ct_dag::dag::FxHashMap<u32, AbsByte> =
                    uws_ct_dag::dag::FxHashMap::with_capacity_and_hasher(
                        dest_ovs.len(),
                        Default::default(),
                    );
                for ov in dest_ovs {
                    if ov.region_idx == 0 {
                        m.insert(ov.off, ov.val);
                    }
                }
                m
            });

            let mut pass2_cands: Vec<(usize, (usize, usize, usize, usize), [u8; 16])> = Vec::new();
            for c_idx in 1..slots.len() {
                let s = &slots[c_idx];
                if !s.explored
                    || s.is_loop_header
                    || no_widen_slot == Some(c_idx as u16)
                    || s.entry_core.rip != dest_core.rip
                    || s.entry_ymm.is_some() != dest_ymm.is_some()
                    || s.widen_count >= 128
                {
                    continue;
                }
                let scope_ok = (s.loop_scope == loop_scope
                    || (!in_active_loop && s.loop_scope.is_none()))
                    && s.num_vars >= min_snap_vars
                    && (s.num_vars <= src_dag.num_vars || s.num_vars > num_func_vars);
                if !scope_ok {
                    continue;
                }
                let slot_sig = slot_ground_gpr_signature(s);
                if slot_sig[REG_RSP as usize] != src_ground_sig[REG_RSP as usize] {
                    continue;
                }
                if stack_cmp_discriminant_mismatch(
                    self.code_base,
                    self.code,
                    dest_core.rip,
                    rsp_off,
                    &s.entry_overrides,
                    dest_ovs,
                ) {
                    continue;
                }
                let mismatches = (0..16)
                    .filter(|&r| {
                        slot_sig[r].is_some()
                            && src_ground_sig[r].is_some()
                            && slot_sig[r] != src_ground_sig[r]
                    })
                    .count();
                if mismatches > 8 {
                    continue;
                }
                let mut cand_must_pub = base_must_pub_bytes;
                if self.m2.is_some() {
                    let ptr_mask = slot_ptr_reg_mask(s, regions) | dest_ptr_mask;
                    if ptr_mask != 0 {
                        for r in 0..16usize {
                            if (ptr_mask & (1u16 << r)) != 0 && ptr_combine_deps[r] != 0 {
                                let combined = (1u16 << r) | ptr_combine_deps[r];
                                for k in 0..16usize {
                                    if (combined & (1u16 << k)) != 0 {
                                        cand_must_pub[k] = 0xFF;
                                    }
                                }
                            }
                        }
                    }
                    let bounded_call_args = slot_bounded_call_arg_mask(s, &ptr_combine_deps);
                    if bounded_call_args != 0 {
                        for k in 0..16usize {
                            if (bounded_call_args & (1u16 << k)) != 0 {
                                cand_must_pub[k] = 0xFF;
                            }
                        }
                    }
                    // Preserve live public return registers (`RAX`/`RDX`) across 1-hop `Jmp -> Ret`
                    // return trampolines (e.g. `mov $1, %eax; jmp epilogue` in `poll_tcp_tx`) so
                    // widening never drops a bounded `Option<usize>` payload into `AbsByte::Secret`.
                    let is_jmp_to_ret = matches!(
                        s.final_block.as_ref().map(|b| &b.base.term),
                        Some(OwnedTermCert::Jmp(edge))
                            if slots
                                .get(edge.target_block as usize)
                                .and_then(|tb| tb.final_block.as_ref().map(|b| &b.base))
                                .is_some_and(|fb| matches!(fb.term, OwnedTermCert::Ret(_)))
                    );
                    if is_jmp_to_ret {
                        for r in [0usize, 2usize] {
                            if !killed_regs[r] {
                                let base = r * 8;
                                let dst_pub = (base..base + 8)
                                    .all(|k| !matches!(s.entry_core.regs[k], AbsByte::Secret));
                                let src_pub = (base..base + 8)
                                    .all(|k| !matches!(dest_core.regs[k], AbsByte::Secret));
                                if dst_pub && src_pub {
                                    cand_must_pub[r] = 0xFF;
                                }
                            }
                        }
                    }
                    // Inside an active loop body, never drop the enclosing loop header's public
                    // `header_vars` registers into `Secret` during Pass 2 — doing so is guaranteed
                    // to poison the back-edge and waste a full `slots.clone()` rollback!
                    if in_active_loop {
                        if let Some(h_idx) = loop_scope {
                            for &hv in &slots[h_idx as usize].header_vars {
                                match hv {
                                    HeaderVarKind::RegVal { reg } if !killed_regs[reg as usize] => {
                                        cand_must_pub[reg as usize] = 0xFF;
                                    }
                                    HeaderVarKind::RegVal32 { reg }
                                        if !killed_regs[reg as usize] =>
                                    {
                                        cand_must_pub[reg as usize] |= 0x0F;
                                    }
                                    HeaderVarKind::RegVal8 { reg }
                                        if !killed_regs[reg as usize] =>
                                    {
                                        cand_must_pub[reg as usize] |= 0x01;
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                let mut hard_must_pub_conflict = false;
                let mut sym_gpr_mismatches = 0usize;
                let mut live_sym_gpr_mismatches = 0usize;
                for r in 0..16usize {
                    if r == (REG_RSP as usize) {
                        continue;
                    }
                    let base = r * 8;
                    let mp_mask = cand_must_pub[r] & !killed_reg_bytes[r];
                    let mut gpr_mismatch = false;
                    for b in 0..8usize {
                        let k = base + b;
                        let sb = s.entry_core.regs[k];
                        let db = dest_core.regs[k];
                        let need_mp = (mp_mask & (1u8 << b)) != 0;
                        let byte_mismatch = match (sb, db) {
                            (AbsByte::Secret, _) => false,
                            (AbsByte::Const(a), AbsByte::Const(c)) => {
                                if a != c && need_mp {
                                    hard_must_pub_conflict = true;
                                }
                                a != c
                            }
                            (AbsByte::Param(a), AbsByte::Param(c)) => {
                                if a != c && need_mp {
                                    hard_must_pub_conflict = true;
                                }
                                a != c
                            }
                            (
                                AbsByte::PubExpr {
                                    node: n1,
                                    byte_idx: b1,
                                },
                                AbsByte::PubExpr {
                                    node: n2,
                                    byte_idx: b2,
                                },
                            ) => {
                                b1 != b2
                                    || !((n1 == n2 && (n1 as usize) < func_nodes.len())
                                        || sym_nodes_struct_eq(
                                            &s.entry_nodes,
                                            n1,
                                            &src_dag.nodes,
                                            n2,
                                            4,
                                        ))
                            }
                            (_, AbsByte::Secret) => {
                                if need_mp {
                                    hard_must_pub_conflict = true;
                                }
                                true
                            }
                            _ => true,
                        };
                        if byte_mismatch {
                            gpr_mismatch = true;
                        }
                    }
                    if hard_must_pub_conflict {
                        break;
                    }
                    if gpr_mismatch {
                        sym_gpr_mismatches += 1;
                        if !killed_regs[r] {
                            live_sym_gpr_mismatches += 1;
                        }
                    }
                }
                if hard_must_pub_conflict {
                    self.record_hot_edge(dest_core.rip, |st| st.pass2_widen_false += 1);
                    continue;
                }
                let stack_pub_mismatches = if self.m2.is_some() {
                    s.entry_overrides
                        .iter()
                        .filter(|ov| {
                            ov.region_idx == 0
                                && rsp_off.is_none_or(|ro| ov.off >= ro)
                                && matches!(ov.val, AbsByte::Const(_) | AbsByte::PubExpr { .. })
                        })
                        .filter(|ov| {
                            let dv = match dest_stack_ov_map.as_ref() {
                                Some(m) => m.get(&ov.off).copied().unwrap_or(AbsByte::Secret),
                                None => lookup_override_local(dest_ovs, 0, ov.off)
                                    .unwrap_or(AbsByte::Secret),
                            };
                            match (ov.val, dv) {
                                (AbsByte::Const(a), AbsByte::Const(b)) => a != b,
                                (
                                    AbsByte::PubExpr {
                                        node: n1,
                                        byte_idx: b1,
                                    },
                                    AbsByte::PubExpr {
                                        node: n2,
                                        byte_idx: b2,
                                    },
                                ) => {
                                    b1 != b2
                                        || !((n1 == n2 && (n1 as usize) < func_nodes.len())
                                            || sym_nodes_struct_eq(
                                                &s.entry_nodes,
                                                n1,
                                                &src_dag.nodes,
                                                n2,
                                                4,
                                            ))
                                }
                                _ => true,
                            }
                        })
                        .count()
                } else {
                    0
                };
                let cand_score = (
                    mismatches,
                    live_sym_gpr_mismatches,
                    sym_gpr_mismatches,
                    stack_pub_mismatches,
                );
                pass2_cands.push((c_idx, cand_score, cand_must_pub));
            }
            pass2_cands.sort_by_key(|&(_, sc, _)| sc);

            let mut widen_fail_err: Option<String> = None;
            let mut widen_fail_poisoned_ret = false;
            let plan_cost = |p: &WidenSlotPlan| -> (usize, usize, usize, usize) {
                let reg_drops = p.sig.drop_reg_lo.count_ones() as usize
                    + p.sig.drop_reg_hi.count_ones() as usize;
                (
                    p.sig.dropped_ovs.len(),
                    usize::from(p.dropped_live_assump),
                    reg_drops,
                    p.sig.dropped_assumps.len(),
                )
            };
            for &(c_idx, _, ref cand_must_pub) in pass2_cands.iter().take(8) {
                let slot_fixed_vars = if let Some(h) = slots[c_idx].loop_scope {
                    slots[h as usize]
                        .num_vars
                        .max(num_func_vars)
                        .max(min_snap_vars)
                } else {
                    num_func_vars.max(min_snap_vars)
                };
                let pre_inf_nodes_len = src_dag.nodes.len();
                let inferred_subst: Option<Vec<u16>> = if slots[c_idx].num_vars > slot_fixed_vars {
                    infer_slot_var_subst_for_join(
                        slot_fixed_vars,
                        &slots[c_idx],
                        src_dag,
                        &edge_ctx,
                        dest_core,
                        dest_ovs,
                        &killed_regs,
                    )
                } else {
                    None
                };
                if inferred_subst.is_none() && slots[c_idx].num_vars > src_dag.num_vars {
                    src_dag.truncate(pre_inf_nodes_len);
                    continue;
                }
                let id_subst_opt: Option<Vec<u16>> = if slots[c_idx].num_vars <= src_dag.num_vars {
                    Some((0..slots[c_idx].num_vars).map(|v| src_dag.var(v)).collect())
                } else {
                    None
                };
                let needed_stack_offs: Option<HashSet<u32>> = if self.m2.is_some()
                    && self.widen_depth == 0
                    && !in_active_loop
                    && (matches!(regions[0].default_class, RegionDefault::PubUnknown)
                        || self.m3.is_some())
                    && slots[c_idx]
                        .entry_overrides
                        .iter()
                        .filter(|o| o.region_idx == 0)
                        .count()
                        > 16
                {
                    self.collect_slot_needed_stack_offs(slots, c_idx)
                        .filter(|nso| {
                            slots[c_idx]
                                .entry_overrides
                                .iter()
                                .filter(|o| o.region_idx == 0 && !nso.contains(&o.off))
                                .count()
                                >= 8
                        })
                } else {
                    None
                };
                let mut attempted_any_reexplore = false;
                let mut pruned_fail_sig: Option<FailedWidenSig> = None;
                let prune_modes: &[bool] = if needed_stack_offs.is_some() {
                    &[true, false]
                } else {
                    &[false]
                };
                for &use_needed_stack in prune_modes {
                    let saved_nodes_len = src_dag.nodes.len();
                    let saved_ctx_steps = edge_ctx.steps.len();
                    let nso_opt = if use_needed_stack {
                        needed_stack_offs.as_ref()
                    } else {
                        None
                    };
                    let mut best_choice: Option<(Vec<u16>, WidenSlotPlan)> = None;
                    let mut any_blocked = false;
                    let mut poisoned_sig: Option<FailedWidenSig> = None;

                    let cand_is_jmp_to_ret = matches!(
                        slots[c_idx].final_block.as_ref().map(|b| &b.base.term),
                        Some(OwnedTermCert::Jmp(edge))
                            if slots
                                .get(edge.target_block as usize)
                                .and_then(|tb| tb.final_block.as_ref().map(|b| &b.base))
                                .is_some_and(|fb| matches!(fb.term, OwnedTermCert::Ret(_)))
                    );
                    for cand_s in [id_subst_opt.clone(), inferred_subst.clone()]
                        .into_iter()
                        .flatten()
                    {
                        let out = plan_widen_slot_for_join_with_prune(
                            &slots[c_idx],
                            &cand_s,
                            src_dag,
                            &mut edge_ctx,
                            dest_core,
                            dest_ovs,
                            false,
                            &killed_regs,
                            flags_killed,
                            dead_stack_rsp_off,
                            cand_must_pub,
                            Some(num_func_vars),
                            nso_opt,
                            cand_is_jmp_to_ret,
                        );
                        edge_ctx.rollback_to(src_dag, saved_ctx_steps, saved_nodes_len);
                        match out {
                            WidenPlanOutcome::Ready(plan) => {
                                let drops_header_stack_iv = self.m2.is_some()
                                    && (in_active_loop || has_secret_rw_out || has_m3_pub_ret)
                                    && {
                                        let sig_drops_reg_byte = |i: usize| -> bool {
                                            if i < 64 {
                                                ((plan.sig.drop_reg_lo >> i) & 1) != 0
                                            } else {
                                                ((plan.sig.drop_reg_hi >> (i - 64)) & 1) != 0
                                            }
                                        };
                                        let mut drops = false;
                                        if in_active_loop {
                                            let mut cur = loop_scope;
                                            while let Some(h_idx) = cur {
                                                if slots[h_idx as usize].header_vars.iter().any(
                                                    |&hv| match hv {
                                                        HeaderVarKind::StackSlot { off } => {
                                                            plan.sig.dropped_ovs.iter().any(
                                                                |&(ri, o)| {
                                                                    ri == 0
                                                                        && o >= off
                                                                        && o < off.saturating_add(8)
                                                                },
                                                            )
                                                        }
                                                        HeaderVarKind::StackSlotBytes {
                                                            off,
                                                            width,
                                                        } => plan.sig.dropped_ovs.iter().any(
                                                            |&(ri, o)| {
                                                                ri == 0
                                                                    && o >= off
                                                                    && o < off.saturating_add(
                                                                        width as u32,
                                                                    )
                                                            },
                                                        ),
                                                        HeaderVarKind::RegVal { reg }
                                                            if self.m3.is_some() =>
                                                        {
                                                            let b = (reg as usize) * 8;
                                                            (b..b + 8).any(sig_drops_reg_byte)
                                                        }
                                                        HeaderVarKind::RegVal32 { reg }
                                                            if self.m3.is_some() =>
                                                        {
                                                            let b = (reg as usize) * 8;
                                                            (b..b + 4).any(sig_drops_reg_byte)
                                                        }
                                                        HeaderVarKind::RegVal8 { reg }
                                                            if self.m3.is_some() =>
                                                        {
                                                            sig_drops_reg_byte((reg as usize) * 8)
                                                        }
                                                        _ => false,
                                                    },
                                                ) {
                                                    drops = true;
                                                    break;
                                                }
                                                cur = slots[h_idx as usize].parent_loop_scope;
                                            }
                                        }
                                        let pub_split_cap = if in_active_loop {
                                            6
                                        } else if has_secret_rw_out {
                                            48
                                        } else {
                                            8
                                        };
                                        if !drops
                                            && self.m3.is_some()
                                            && same_rip_rsp_slots < pub_split_cap
                                        {
                                            let is_pub_ab = |b: AbsByte| {
                                                matches!(
                                                    b,
                                                    AbsByte::Const(_) | AbsByte::PubExpr { .. }
                                                )
                                            };
                                            let drops_live_pub_reg = (0..16usize).any(|r| {
                                                r != (REG_RSP as usize)
                                                    && (0..8usize).any(|b| {
                                                        let i = r * 8 + b;
                                                        (killed_reg_bytes[r] & (1u8 << b)) == 0
                                                            && sig_drops_reg_byte(i)
                                                            && is_pub_ab(
                                                                slots[c_idx].entry_core.regs[i],
                                                            )
                                                            && is_pub_ab(dest_core.regs[i])
                                                    })
                                            });
                                            let cand_is_ret = matches!(
                                                slots[c_idx]
                                                    .final_block
                                                    .as_ref()
                                                    .map(|b| &b.base.term),
                                                Some(OwnedTermCert::Ret(_))
                                            );
                                            let cand_is_trivial_jmp_to_ret = cand_is_jmp_to_ret
                                                && slots[c_idx]
                                                    .final_block
                                                    .as_ref()
                                                    .map(|b| &b.base)
                                                    .is_some_and(|fb| fb.inst_hints.len() <= 4);
                                            let drops_live_pub_stack = (in_active_loop
                                                || ((has_secret_rw_out || has_m3_pub_ret)
                                                    && !cand_is_trivial_jmp_to_ret
                                                    && !cand_is_ret))
                                                && plan.sig.dropped_ovs.iter().any(|&(ri, off)| {
                                                    ri == 0
                                                        && if in_active_loop {
                                                            dead_stack_rsp_off
                                                                .is_none_or(|ro| off >= ro)
                                                        } else {
                                                            dead_stack_rsp_off.is_some_and(|ro| {
                                                                off >= ro
                                                                    && off < ro.saturating_add(0xe0)
                                                            })
                                                        }
                                                        && lookup_override_local(
                                                            &slots[c_idx].entry_overrides,
                                                            0,
                                                            off,
                                                        )
                                                        .is_some_and(is_pub_ab)
                                                        && lookup_override_local(dest_ovs, 0, off)
                                                            .is_some_and(is_pub_ab)
                                                });
                                            let drops_live_pub_secret_rw_ov = self.m3.is_some()
                                                && has_secret_rw_out
                                                && !in_active_loop
                                                && same_rip_rsp_slots < 8
                                                && plan.sig.dropped_ovs.iter().any(|&(ri, off)| {
                                                    is_secret_rw_region(ri)
                                                        && lookup_override_local(
                                                            &slots[c_idx].entry_overrides,
                                                            ri,
                                                            off,
                                                        )
                                                        .is_some_and(is_pub_ab)
                                                        && lookup_override_local(dest_ovs, ri, off)
                                                            .is_some_and(is_pub_ab)
                                                });
                                            drops = drops_live_pub_reg
                                                || drops_live_pub_stack
                                                || drops_live_pub_secret_rw_ov;
                                        }
                                        drops
                                    };
                                let is_poisoned = self
                                    .rip_poison_sigs
                                    .get(&(dest_core.rip, rsp_off))
                                    .is_some_and(|list| {
                                        list.iter().any(|p| p.is_subset_of(&plan.sig))
                                    });
                                if drops_header_stack_iv {
                                    any_blocked = true;
                                } else if is_poisoned {
                                    if poisoned_sig.is_none() {
                                        poisoned_sig = Some(plan.sig);
                                    }
                                } else if best_choice
                                    .as_ref()
                                    .is_none_or(|(_, bp)| plan_cost(&plan) < plan_cost(bp))
                                {
                                    best_choice = Some((cand_s, plan));
                                }
                            }
                            WidenPlanOutcome::SkippedFailed => {}
                            WidenPlanOutcome::Blocked => {
                                any_blocked = true;
                            }
                        }
                    }

                    let Some((cand_subst, plan)) = best_choice else {
                        if !use_needed_stack {
                            if let Some(psig) = poisoned_sig {
                                self.record_hot_edge(dest_core.rip, |s| s.pass2_widen_false += 1);
                                let fw = &mut slots[c_idx].failed_widens;
                                if fw.len() < 32 && !fw.iter().any(|p| p.is_subset_of(&psig)) {
                                    fw.push(psig);
                                }
                            } else if any_blocked {
                                self.record_hot_edge(dest_core.rip, |s| s.pass2_widen_false += 1);
                            }
                        }
                        continue;
                    };
                    if !use_needed_stack
                        && pruned_fail_sig.as_ref().is_some_and(|ps| *ps == plan.sig)
                    {
                        break;
                    }

                    let saved_slots = slots.clone();
                    let saved_rets = ret_sites.clone();
                    let saved_anc_len = ancestors.len();
                    let plan_dropped_live_assump = plan.dropped_live_assump;
                    let sig = apply_widen_slot_plan(slots, c_idx, plan);
                    if let (Some(sy), Some(dy)) = (slots[c_idx].entry_ymm.as_deref_mut(), dest_ymm)
                    {
                        widen_ymm_state(sy, dy, func_nodes.len() as u16);
                    }
                    let mut drops_secret_rw_pr = false;
                    if self.m3.is_some() && !slots[c_idx].entry_pub_ranges.is_empty() {
                        if let Ok(pre_nm) = embed_nodes_into_dag(
                            &slots[c_idx].entry_nodes,
                            slots[c_idx].entry_node_len as usize,
                            &cand_subst,
                            src_dag,
                        ) {
                            let (_, keep_pr) = secrecy_pub_ranges::filter_join_pub_ranges(
                                src_dag,
                                &mut edge_ctx,
                                &pre_nm,
                                dest_prs,
                                &slots[c_idx].entry_pub_ranges,
                            );
                            if keep_pr.iter().any(|&k| !k) {
                                if has_secret_rw_out
                                    && !in_active_loop
                                    && same_rip_rsp_slots < 8
                                    && keep_pr.iter().enumerate().any(|(i, &k)| {
                                        !k && is_secret_rw_region(
                                            slots[c_idx].entry_pub_ranges[i].region_idx,
                                        )
                                    })
                                {
                                    drops_secret_rw_pr = true;
                                } else {
                                    apply_widen_secrecy_prs_patch(slots, c_idx, &keep_pr);
                                }
                            }
                        }
                    }
                    if !drops_secret_rw_pr
                        && has_secret_rw_out
                        && !in_active_loop
                        && same_rip_rsp_slots < 8
                        && dest_has_extra_secret_rw_pr(
                            &slots[c_idx].entry_pub_ranges,
                            &slots[c_idx].entry_nodes,
                        )
                    {
                        drops_secret_rw_pr = true;
                    }
                    if drops_secret_rw_pr {
                        *slots = saved_slots;
                        *ret_sites = saved_rets;
                        ancestors.truncate(saved_anc_len);
                        edge_ctx.rollback_to(src_dag, saved_ctx_steps, saved_nodes_len);
                        continue;
                    }

                    let mut attempted_reexplore = false;
                    let mut record_failed_sig: Option<FailedWidenSig> = None;
                    let mut hit_timeout = false;
                    let saved_dest_prs_p2 = dest_prs.clone();
                    let saved_ops_len_p2 = post_edge_ops_out.as_ref().map(|(o, _)| o.len());
                    let saved_src_ctx_p2 = post_edge_ops_out
                        .as_ref()
                        .filter(|(_, ib)| *ib)
                        .map(|_| src_ctx.clone());
                    if let Ok((edge, m3_maps)) = build_edge_cert_to_slot(
                        num_func_vars,
                        &slots[c_idx],
                        c_idx as u16,
                        cand_subst,
                        src_dag,
                        &mut edge_ctx,
                        edge_hyps.clone(),
                        edge_hyp_sources.clone(),
                        dest_core,
                        dest_ovs,
                    )
                    .and_then(|edge| {
                        finish_edge_with_secrecy_maps_or_promote(
                            self.m3.is_some(),
                            src_dag,
                            src_ctx,
                            &mut edge_ctx,
                            regions,
                            dest_ovs,
                            edge,
                            dest_prs,
                            &slots[c_idx].entry_pub_ranges,
                            &mut post_edge_ops_out,
                        )
                    }) {
                        attempted_reexplore = true;
                        attempted_any_reexplore = true;
                        if self.widen_depth == self.widen_depth_base {
                            self.widen_rollbacks = 0;
                        }
                        slots[c_idx].explored = false;
                        self.widen_depth += 1;
                        let re_res = self.explore_block_dfs(
                            fn_name,
                            num_func_vars,
                            ret_addr_node,
                            func_nodes,
                            regions,
                            c_idx,
                            ancestors,
                            slots,
                            ret_sites,
                        );
                        self.widen_depth -= 1;
                        let poisoned_ret_reg = self.m2.is_some()
                            && !saved_rets.is_empty()
                            && slots.len() <= saved_slots.len() + 8
                            && [0usize, 2usize].iter().any(|&r| {
                                let all_saved_pub = saved_rets.iter().all(|rs| {
                                    (r * 8..(r + 1) * 8)
                                        .all(|k| !matches!(rs.post_ret_regs[k], AbsByte::Secret))
                                });
                                let any_new_sec = ret_sites.iter().any(|rs| {
                                    (r * 8..(r + 1) * 8)
                                        .any(|k| matches!(rs.post_ret_regs[k], AbsByte::Secret))
                                });
                                all_saved_pub && any_new_sec
                            });
                        match re_res {
                            Ok(()) if !poisoned_ret_reg => {
                                self.record_hot_edge(dest_core.rip, |s| s.pass2_ok += 1);
                                return Ok((edge, m3_maps));
                            }
                            Ok(()) => {
                                if use_needed_stack {
                                    pruned_fail_sig = Some(sig);
                                } else {
                                    self.record_hot_edge(dest_core.rip, |s| s.pass2_rb_poison += 1);
                                    if self.widen_depth == 0 {
                                        let ps = FailedWidenSig {
                                            drop_reg_lo: sig.drop_reg_lo,
                                            drop_reg_hi: sig.drop_reg_hi,
                                            drop_flag: sig.drop_flag,
                                            dropped_assumps: Vec::new(),
                                            dropped_ovs: sig.dropped_ovs.clone(),
                                        };
                                        if ps.drop_reg_lo != 0
                                            || ps.drop_reg_hi != 0
                                            || ps.drop_flag != 0
                                            || !ps.dropped_ovs.is_empty()
                                        {
                                            let list = self
                                                .rip_poison_sigs
                                                .entry((dest_core.rip, rsp_off))
                                                .or_default();
                                            if list.len() < 32
                                                && !list.iter().any(|p| p.is_subset_of(&ps))
                                            {
                                                list.push(ps);
                                            }
                                        }
                                        record_failed_sig = Some(sig);
                                    }
                                }
                            }
                            Err(e) => {
                                hit_timeout = e.contains("TIMEOUT");
                                if use_needed_stack && !hit_timeout {
                                    pruned_fail_sig = Some(sig);
                                } else {
                                    self.record_hot_edge(dest_core.rip, |s| {
                                        s.pass2_rb_err += 1;
                                        if s.first_rb_err.is_none() {
                                            s.first_rb_err = Some(e.chars().take(240).collect());
                                        }
                                    });
                                    if self.widen_depth == 0 && !hit_timeout {
                                        if !plan_dropped_live_assump
                                            && !e.contains("inductive back-edge")
                                            && !e.contains("loop header fixpoint")
                                        {
                                            let ps = FailedWidenSig {
                                                drop_reg_lo: sig.drop_reg_lo,
                                                drop_reg_hi: sig.drop_reg_hi,
                                                drop_flag: sig.drop_flag,
                                                dropped_assumps: Vec::new(),
                                                dropped_ovs: sig.dropped_ovs.clone(),
                                            };
                                            if ps.drop_reg_lo != 0
                                                || ps.drop_reg_hi != 0
                                                || ps.drop_flag != 0
                                                || !ps.dropped_ovs.is_empty()
                                            {
                                                let list = self
                                                    .rip_poison_sigs
                                                    .entry((dest_core.rip, rsp_off))
                                                    .or_default();
                                                if list.len() < 32
                                                    && !list.iter().any(|p| p.is_subset_of(&ps))
                                                {
                                                    list.push(ps);
                                                }
                                            }
                                        }
                                        record_failed_sig = Some(sig);
                                    }
                                    widen_fail_err = Some(e);
                                    widen_fail_poisoned_ret = poisoned_ret_reg;
                                }
                            }
                        }
                    } else if use_needed_stack {
                        pruned_fail_sig = Some(sig);
                    }
                    *slots = saved_slots;
                    *ret_sites = saved_rets;
                    ancestors.truncate(saved_anc_len);
                    edge_ctx.rollback_to(src_dag, saved_ctx_steps, saved_nodes_len);
                    *dest_prs = saved_dest_prs_p2;
                    if let (Some((ops_out, _)), Some(ol)) =
                        (post_edge_ops_out.as_mut(), saved_ops_len_p2)
                    {
                        ops_out.truncate(ol);
                    }
                    if let Some(sc) = saved_src_ctx_p2 {
                        *src_ctx = sc;
                    }
                    if let Some(sig) = record_failed_sig {
                        let fw = &mut slots[c_idx].failed_widens;
                        if fw.len() < 32 && !fw.iter().any(|p| p.is_subset_of(&sig)) {
                            fw.push(sig);
                        }
                    }
                    if hit_timeout || (!use_needed_stack && attempted_reexplore) {
                        break;
                    }
                }
                src_dag.truncate(pre_inf_nodes_len);
                if attempted_any_reexplore {
                    break;
                }
            }
            if let Some(err) = widen_fail_err {
                if err.contains("TIMEOUT") {
                    return Err(err);
                }
                if let Some(ref fail) = self.pending_header_widen {
                    let mut cur = loop_scope;
                    let mut is_active = false;
                    while let Some(sh) = cur {
                        if sh == fail.h_idx {
                            is_active = true;
                            break;
                        }
                        cur = slots[sh as usize].parent_loop_scope;
                    }
                    if !is_active {
                        is_active = ancestors.iter().any(|&(sc, _, _)| sc == Some(fail.h_idx));
                    }
                    let poisoned_iv = is_active
                        && slots[fail.h_idx as usize]
                            .header_vars
                            .iter()
                            .any(|hv| match *hv {
                                HeaderVarKind::RegVal { reg } => {
                                    let b = (reg as usize) * 8;
                                    (b..b + 8)
                                        .any(|k| matches!(fail.dest_core.regs[k], AbsByte::Secret))
                                }
                                HeaderVarKind::RegVal32 { reg } => {
                                    let b = (reg as usize) * 8;
                                    (b..b + 4)
                                        .any(|k| matches!(fail.dest_core.regs[k], AbsByte::Secret))
                                }
                                HeaderVarKind::RegVal8 { reg } => matches!(
                                    fail.dest_core.regs[(reg as usize) * 8],
                                    AbsByte::Secret
                                ),
                                HeaderVarKind::StackSlot { off } => (0..8u32).any(|k| {
                                    matches!(
                                        lookup_override_abs_exec(
                                            &fail.dest_ovs,
                                            fail.dest_ovs.len(),
                                            0,
                                            off + k,
                                        ),
                                        AbsByte::Secret
                                    )
                                }),
                                HeaderVarKind::StackSlotBytes { off, width } => (0..(width as u32))
                                    .any(|k| {
                                        matches!(
                                            lookup_override_abs_exec(
                                                &fail.dest_ovs,
                                                fail.dest_ovs.len(),
                                                0,
                                                off + k,
                                            ),
                                            AbsByte::Secret
                                        )
                                    }),
                                _ => false,
                            });
                    if is_active && !poisoned_iv && !widen_fail_poisoned_ret {
                        return Err(err);
                    }
                    self.pending_header_widen = None;
                }
                if self.widen_depth > self.widen_depth_base {
                    self.widen_rollbacks += 1;
                    if self.widen_rollbacks >= 3 {
                        return Err(err);
                    }
                }
            }

            // Pass 3 (M2 rotated loop latch phi-synthesis): on the very first visit to a direct
            // predecessor latch `L` of an already-converged enclosing loop header `H`, synthesize a
            // phi-abstracted `BlockSlot` over `H.header_vars` (plus live-in latch regs) so every
            // arm in `H`'s body collapses into one Pass-1 slot at `L` instead of duplicating the
            // latch and loop exit across every arm. Rolls back cleanly to normal fresh-slot creation
            // if exploration fails for any non-timeout reason.
            if self.m2.is_some()
                && (self.m3.is_none() || dest_prs.is_empty())
                && self.widen_depth == self.widen_depth_base
            {
                if let Some(h_idx) = loop_scope {
                    let h_rip = slots[h_idx as usize].entry_core.rip;
                    let no_existing_latch = !slots.iter().any(|s| {
                        s.explored
                            && !s.is_loop_header
                            && s.entry_core.rip == dest_core.rip
                            && s.loop_scope == loop_scope
                    });
                    if self.body_only_header != Some(h_idx)
                        && slots[h_idx as usize].is_loop_header
                        && !slots[h_idx as usize].header_vars.is_empty()
                        && dest_core.rip != h_rip
                        && no_existing_latch
                        && self.block_directly_jumps_to(dest_core.rip, h_rip)
                    {
                        let pre_latch_nodes = src_dag.nodes.len();
                        let pre_latch_ctx = edge_ctx.clone();
                        let latch_must_pub_bytes = if self.m3.is_some() && ret_sites.is_empty() {
                            compute_entry_must_pub_bytes_ext(
                                self.code_base,
                                self.code,
                                dest_core.rip,
                                |t| self.is_chkstk_at(t),
                                |t| self.block_is_local_panic(t),
                                [0xFF, 0xFF],
                                true,
                            )
                            .0
                        } else {
                            base_must_pub_bytes
                        };
                        match synthesize_loop_latch_slot(
                            num_func_vars,
                            func_nodes.len(),
                            &slots[h_idx as usize],
                            loop_scope,
                            src_dag,
                            src_assumptions,
                            &mut edge_ctx,
                            dest_core,
                            dest_ovs,
                            &killed_regs,
                            &killed_reg_bytes,
                            flags_killed,
                            &latch_must_pub_bytes,
                        ) {
                            Ok((latch_slot, init_subst))
                                if latch_slot.num_vars >= min_snap_vars =>
                            {
                                let saved_slots = slots.clone();
                                let saved_rets = ret_sites.clone();
                                let saved_anc_len = ancestors.len();
                                let latch_idx = slots.len() as u16;
                                let latch_nvars = latch_slot.num_vars;
                                let latch_assumps = latch_slot.assumptions.len();
                                let mut latch_dropped_ret_mask = 0u16;
                                for (ri_off, r_base) in [(0usize, 0usize), (8usize, 16usize)] {
                                    for b in 0..8usize {
                                        let k = r_base + b;
                                        if !matches!(dest_core.regs[k], AbsByte::Secret)
                                            && matches!(
                                                latch_slot.entry_core.regs[k],
                                                AbsByte::Secret
                                            )
                                        {
                                            latch_dropped_ret_mask |= 1u16 << (ri_off + b);
                                        }
                                    }
                                }
                                slots.push(latch_slot);
                                let edge_res = build_edge_cert_to_slot(
                                    num_func_vars,
                                    &slots[latch_idx as usize],
                                    latch_idx,
                                    init_subst,
                                    src_dag,
                                    &mut edge_ctx,
                                    edge_hyps.clone(),
                                    edge_hyp_sources.clone(),
                                    dest_core,
                                    dest_ovs,
                                );
                                match edge_res.and_then(|edge| {
                                    if self.m3.is_some()
                                        && !slots[latch_idx as usize].entry_pub_ranges.is_empty()
                                    {
                                        let (_, keep_pr) =
                                            secrecy_pub_ranges::filter_join_pub_ranges(
                                                src_dag,
                                                &mut edge_ctx,
                                                &edge.node_map,
                                                dest_prs,
                                                &slots[latch_idx as usize].entry_pub_ranges,
                                            );
                                        if keep_pr.iter().any(|&k| !k) {
                                            apply_widen_secrecy_prs_patch(
                                                slots,
                                                latch_idx as usize,
                                                &keep_pr,
                                            );
                                        }
                                    }
                                    finish_edge_with_secrecy_maps(
                                        self.m3.is_some(),
                                        src_dag,
                                        &mut edge_ctx,
                                        edge,
                                        dest_prs,
                                        &slots[latch_idx as usize].entry_pub_ranges,
                                    )
                                }) {
                                    Ok((edge, m3_maps)) => {
                                        let exp_res = self.explore_block_dfs(
                                            fn_name,
                                            num_func_vars,
                                            ret_addr_node,
                                            func_nodes,
                                            regions,
                                            latch_idx as usize,
                                            ancestors,
                                            slots,
                                            ret_sites,
                                        );
                                        let ret_base = saved_rets.len();
                                        let latch_poisoned_ret = self.m3.is_some()
                                            && latch_dropped_ret_mask != 0
                                            && ret_sites[ret_base..].iter().any(|rs| {
                                                [(0usize, 0usize), (8usize, 16usize)].iter().any(
                                                    |&(ri_off, r_base)| {
                                                        (0..8usize).any(|b| {
                                                            ((latch_dropped_ret_mask
                                                                >> (ri_off + b))
                                                                & 1)
                                                                != 0
                                                                && matches!(
                                                                    rs.post_ret_regs[r_base + b],
                                                                    AbsByte::Secret
                                                                )
                                                        })
                                                    },
                                                )
                                            });
                                        match exp_res {
                                            Ok(()) if !latch_poisoned_ret => {
                                                if self.trace_hot {
                                                    eprintln!(
                                                        "  [HOT LATCH-PHI OK] {} L=0x{:x} -> H={} @ 0x{:x} (slot={}, vars={}, assumps={})",
                                                        fn_name,
                                                        dest_core.rip,
                                                        h_idx,
                                                        h_rip,
                                                        latch_idx,
                                                        latch_nvars,
                                                        latch_assumps,
                                                    );
                                                }
                                                return Ok((edge, m3_maps));
                                            }
                                            Ok(()) => {
                                                self.pending_header_widen = None;
                                                *slots = saved_slots;
                                                *ret_sites = saved_rets;
                                                ancestors.truncate(saved_anc_len);
                                                src_dag.truncate(pre_latch_nodes);
                                                edge_ctx = pre_latch_ctx;
                                            }
                                            Err(e) if e.contains("TIMEOUT") => {
                                                return Err(e);
                                            }
                                            Err(e) => {
                                                let outer_hdr_widen = self
                                                    .pending_header_widen
                                                    .as_ref()
                                                    .is_some_and(|f| f.h_idx != h_idx);
                                                if outer_hdr_widen {
                                                    return Err(e);
                                                }
                                                if self.trace_hot {
                                                    eprintln!(
                                                        "  [HOT LATCH-PHI RB] {} L=0x{:x} -> H={} @ 0x{:x}: {}",
                                                        fn_name,
                                                        dest_core.rip,
                                                        h_idx,
                                                        h_rip,
                                                        e.chars().take(180).collect::<String>(),
                                                    );
                                                }
                                                self.pending_header_widen = None;
                                                *slots = saved_slots;
                                                *ret_sites = saved_rets;
                                                ancestors.truncate(saved_anc_len);
                                                src_dag.truncate(pre_latch_nodes);
                                                edge_ctx = pre_latch_ctx;
                                            }
                                        }
                                    }
                                    Err(e) => {
                                        if self.trace_hot {
                                            eprintln!(
                                                "  [HOT LATCH-PHI EDGE-ERR] {} L=0x{:x} -> H={} @ 0x{:x}: {}",
                                                fn_name,
                                                dest_core.rip,
                                                h_idx,
                                                h_rip,
                                                e.chars().take(180).collect::<String>(),
                                            );
                                        }
                                        *slots = saved_slots;
                                        *ret_sites = saved_rets;
                                        ancestors.truncate(saved_anc_len);
                                        src_dag.truncate(pre_latch_nodes);
                                        edge_ctx = pre_latch_ctx;
                                    }
                                }
                            }
                            Ok(_) => {
                                src_dag.truncate(pre_latch_nodes);
                                edge_ctx = pre_latch_ctx;
                            }
                            Err(why) => {
                                if self.trace_hot {
                                    eprintln!(
                                        "  [HOT LATCH-PHI SKIP] {} L=0x{:x} -> H={} @ 0x{:x}: {}",
                                        fn_name, dest_core.rip, h_idx, h_rip, why,
                                    );
                                }
                                src_dag.truncate(pre_latch_nodes);
                                edge_ctx = pre_latch_ctx;
                            }
                        }
                    }
                }
            }
        }

        // 4. Allocate a fresh successor block slot and explore it!
        self.record_hot_edge(dest_core.rip, |s| s.fresh_slots += 1);
        let mut child_assumptions = src_assumptions.to_vec();
        if let Some(ah) = arm_hyp {
            // Skip baking vacuous `Test/And(Or(Const(c), _), Const(m)) -> Zf == false` tautologies
            // (`(c & m & wmask) != 0`) into successor/loop-header preconditions: frozen `x86-ct`
            // derives nothing useful from them, yet sibling paths without the dead flag node fail
            // header subsumption trying to re-prove them.
            let is_vacuous_or_test = if let Constraint::FlagEq { flag_node, val } = ah {
                let zf_false_node = match src_dag.nodes.get(flag_node as usize).copied() {
                    Some(SymNode::AluFlag {
                        which: FlagId::Zf, ..
                    }) if !val => Some(flag_node),
                    Some(SymNode::CondCode {
                        cc,
                        zf: AbsFlag::Sym(zf_n),
                        ..
                    }) if ((cc & 0xf) == 4 && !val) || ((cc & 0xf) == 5 && val) => Some(zf_n),
                    _ => None,
                };
                zf_false_node.is_some_and(|zf_n| {
                    matches!(
                        src_dag.nodes.get(zf_n as usize).copied(),
                        Some(SymNode::AluFlag {
                            bin_op: AluOp::Test | AluOp::And,
                            w,
                            a,
                            b,
                            which: FlagId::Zf,
                            ..
                        }) if [(a, b), (b, a)].iter().any(|&(or_cand, mask_cand)| {
                            let wmask = match w {
                                Width::W8 => 0xffu64,
                                Width::W16 => 0xffffu64,
                                Width::W32 => 0xffff_ffffu64,
                                Width::W64 => u64::MAX,
                            };
                            let Some(mv) = src_dag.const_of(mask_cand) else {
                                return false;
                            };
                            let Some(SymNode::AluVal {
                                bin_op: AluOp::Or,
                                w: ow,
                                a: oa,
                                b: ob,
                                cf_in: AbsFlagPub::Const(false),
                            }) = src_dag.nodes.get(or_cand as usize).copied()
                            else {
                                return false;
                            };
                            ow == w
                                && [oa, ob].iter().any(|&o| {
                                    src_dag
                                        .const_of(o)
                                        .is_some_and(|cv| (cv & mv & wmask) != 0)
                                })
                        })
                    )
                })
            } else {
                false
            };
            if !is_vacuous_or_test && !child_assumptions.iter().any(|c| constraint_eq_exec(*c, ah))
            {
                child_assumptions.push(ah);
            }
        }
        for &eh in extra_hyps {
            if !child_assumptions.iter().any(|c| constraint_eq_exec(*c, eh)) {
                child_assumptions.push(eh);
            }
        }
        // When a `Jcc` arm tightens an existing `Ule(a, Const(b))` to `Ult(a, Const(b))`
        // (e.g. `test %r, %r; je` proving `a == 0 < b` or `cmp $b, %r; je` fallthrough
        // proving `a != b && a <= b`), materialize `Ult(a, b)` on the fresh block so a
        // later Pass 2 diamond join can drop the arm-specific `FlagEq` without losing
        // the shared strict upper bound.
        if let Some(Constraint::FlagEq { flag_node, .. }) = arm_hyp {
            let mut cmp_operands = [u16::MAX; 4];
            let mut cmp_op_len = 0usize;
            let mut push_op = |n: u16| {
                if cmp_op_len < cmp_operands.len() && !cmp_operands[..cmp_op_len].contains(&n) {
                    cmp_operands[cmp_op_len] = n;
                    cmp_op_len += 1;
                }
            };
            let mut inspect_flag = |fn_id: u16| {
                if let Some(SymNode::AluFlag {
                    bin_op: AluOp::Test | AluOp::Cmp,
                    a,
                    b,
                    ..
                }) = src_dag.nodes.get(fn_id as usize).copied()
                {
                    push_op(a);
                    push_op(b);
                }
            };
            match src_dag.nodes.get(flag_node as usize).copied() {
                Some(SymNode::AluFlag { .. }) => inspect_flag(flag_node),
                Some(SymNode::CondCode {
                    cf, pf, zf, sf, of, ..
                }) => {
                    for f in [cf, pf, zf, sf, of] {
                        if let AbsFlag::Sym(fn_id) = f {
                            inspect_flag(fn_id);
                        }
                    }
                }
                _ => {}
            }
            if cmp_op_len > 0 {
                let base_len = child_assumptions.len();
                for idx in 0..base_len {
                    if let Constraint::Ule { a, b } = child_assumptions[idx] {
                        if cmp_operands[..cmp_op_len].contains(&a) && src_dag.const_of(b).is_some()
                        {
                            let ult = Constraint::Ult { a, b };
                            if !child_assumptions
                                .iter()
                                .any(|c| constraint_eq_exec(*c, ult))
                            {
                                let saved_nodes_len = src_dag.nodes.len();
                                let saved_steps_len = edge_ctx.steps.len();
                                if edge_ctx.prove_ult(src_dag, a, b).is_some() {
                                    child_assumptions.push(ult);
                                } else {
                                    edge_ctx.rollback_to(src_dag, saved_steps_len, saved_nodes_len);
                                }
                            }
                        }
                    }
                }
            }
        }
        // Drop redundant `Secret` overrides on `RegionDefault::Secret` regions, and when
        // approaching `MAX_OVERRIDES` (e.g. large precomputation tables on stack in
        // `point_scalar_mul_affine`), widen unconstrained non-func-var `StackFrame` overrides
        // back to the region default (`PubUnknown`/`Secret`) so `ov_buf` never overflows.
        let mut trimmed_ovs: Vec<TrackedMemByte> = dest_ovs
            .iter()
            .copied()
            .filter(|ov| {
                !(matches!(ov.val, AbsByte::Secret)
                    && regions
                        .get(ov.region_idx as usize)
                        .is_some_and(|r| matches!(r.default_class, RegionDefault::Secret)))
            })
            .collect();
        if trimmed_ovs.len() > 1856
            && regions.first().is_some_and(|r| {
                matches!(
                    r.default_class,
                    RegionDefault::PubUnknown | RegionDefault::Secret
                )
            })
        {
            let cur_rsp_off = raw_word_node_w64(src_dag, &dest_core.regs, REG_RSP).and_then(|rn| {
                let (rb, rd) = src_dag.as_base_plus_disp(rn);
                (rb == regions[0].base_node)
                    .then(|| u32::try_from(rd).ok())
                    .flatten()
            });
            if let Some(ro) = cur_rsp_off {
                trimmed_ovs.retain(|ov| ov.region_idx != 0 || ov.off >= ro);
            }
            if trimmed_ovs.len() > 1856 {
                let n_nodes = src_dag.nodes.len();
                let mut has_func_var = vec![false; n_nodes];
                for (i, &nd) in src_dag.nodes.iter().enumerate() {
                    let mut hfv = matches!(nd, SymNode::Var(v) if v < num_func_vars);
                    if !hfv {
                        crate::explorer::state::for_each_sym_node_child(nd, |c| {
                            if (c as usize) < i && has_func_var[c as usize] {
                                hfv = true;
                            }
                        });
                    }
                    has_func_var[i] = hfv;
                }
                let mut in_assumps = vec![false; n_nodes];
                for &c in &child_assumptions {
                    crate::explorer::state::for_each_constraint_root(c, |nid| {
                        if (nid as usize) < n_nodes {
                            in_assumps[nid as usize] = true;
                        }
                    });
                }
                for i in (0..n_nodes).rev() {
                    if in_assumps[i] {
                        let nd = src_dag.nodes[i];
                        crate::explorer::state::for_each_sym_node_child(nd, |c| {
                            if (c as usize) < n_nodes {
                                in_assumps[c as usize] = true;
                            }
                        });
                    }
                }
                let spill_floor_512 = cur_rsp_off.map(|ro| ro.saturating_add(512));
                if let Some(sf) = spill_floor_512 {
                    trimmed_ovs.retain(|ov| {
                        if ov.region_idx != 0 || ov.off < sf {
                            return true;
                        }
                        match ov.val {
                            AbsByte::PubExpr { node, .. } => {
                                let ni = node as usize;
                                ni < n_nodes && (has_func_var[ni] || in_assumps[ni])
                            }
                            _ => true,
                        }
                    });
                    if trimmed_ovs.len() > 1856 {
                        trimmed_ovs.retain(|ov| {
                            !(ov.region_idx == 0
                                && ov.off >= sf
                                && matches!(ov.val, AbsByte::Const(_)))
                        });
                    }
                }
                if trimmed_ovs.len() > 1856 {
                    trimmed_ovs.retain(|ov| {
                        if ov.region_idx != 0 {
                            return true;
                        }
                        match ov.val {
                            AbsByte::PubExpr { node, .. } => {
                                let ni = node as usize;
                                ni < n_nodes
                                    && (has_func_var[ni]
                                        || in_assumps[ni]
                                        || matches!(src_dag.nodes[ni], SymNode::Var(_)))
                            }
                            _ => true,
                        }
                    });
                }
                if trimmed_ovs.len() > 1536 {
                    let spill_floor_256 = cur_rsp_off.map(|ro| ro.saturating_add(256));
                    trimmed_ovs.retain(|ov| {
                        if ov.region_idx != 0 || spill_floor_256.is_some_and(|sf| ov.off < sf) {
                            return true;
                        }
                        match ov.val {
                            AbsByte::PubExpr { node, .. } => {
                                let ni = node as usize;
                                ni < n_nodes && (has_func_var[ni] || in_assumps[ni])
                            }
                            _ => true,
                        }
                    });
                }
                if trimmed_ovs.len() > 1856 {
                    trimmed_ovs.retain(|ov| {
                        if ov.region_idx != 0 {
                            return true;
                        }
                        match ov.val {
                            AbsByte::PubExpr { node, .. } => {
                                let ni = node as usize;
                                ni < n_nodes && (has_func_var[ni] || in_assumps[ni])
                            }
                            _ => true,
                        }
                    });
                }
                if trimmed_ovs.len() > 1536 {
                    trimmed_ovs
                        .retain(|ov| !(ov.region_idx == 0 && matches!(ov.val, AbsByte::Const(_))));
                }
            }
        }
        if self.m3.is_some() {
            uws_ct_dag::loops::prune_secrecy_pr_covered_ovs(
                src_dag,
                num_func_vars,
                regions,
                dest_prs,
                &mut trimmed_ovs,
                512,
                512,
            );
        }
        // Compact `src_dag` down to `func_nodes` + live nodes referenced by `dest_core`,
        // `trimmed_ovs`, and pruned `child_assumptions` so unrolled loop DAGs stay compact!
        let mut pruned_assumptions = crate::explorer::state::prune_dead_assumptions_with_pub_ranges(
            num_func_vars,
            src_dag,
            dest_core,
            &trimmed_ovs,
            dest_prs,
            &child_assumptions,
        );
        if self.m3.is_some() {
            for pr in dest_prs.iter() {
                if !uws_x86_ct::symbolic::domain::sym_node_eq(
                    src_dag.nodes[pr.off_node as usize],
                    SymNode::Const(0),
                ) && !uws_x86_ct::symbolic::domain::sym_node_eq(
                    src_dag.nodes[pr.len_node as usize],
                    SymNode::Const(0),
                ) && (src_dag.const_of(pr.off_node).is_none()
                    || src_dag.const_of(pr.len_node).is_none())
                    && edge_ctx
                        .prove_no_overflow_add(src_dag, pr.off_node, pr.len_node)
                        .is_some()
                {
                    let c = Constraint::NoOverflowAdd {
                        a: pr.off_node,
                        b: pr.len_node,
                    };
                    if !pruned_assumptions.iter().any(|x| constraint_eq_exec(*x, c)) {
                        pruned_assumptions.push(c);
                    }
                }
            }
        }
        let (child_nodes, child_core, child_ovs, child_assumptions, child_prs) =
            compact_block_entry_with_pub_ranges(
                func_nodes.len(),
                src_dag,
                dest_core,
                &trimmed_ovs,
                &pruned_assumptions,
                dest_prs,
            );
        let child_entry_len = child_nodes.len() as u16;
        let child_num_vars = src_dag.num_vars;
        let new_idx = slots.len() as u16;
        slots.push(BlockSlot {
            num_vars: child_num_vars,
            outer_vars: child_num_vars,
            header_vars: Vec::new(),
            entry_node_len: child_entry_len,
            entry_nodes: std::rc::Rc::new(child_nodes),
            assumptions: child_assumptions,
            entry_core: child_core,
            entry_overrides: child_ovs,
            loop_scope,
            parent_loop_scope: loop_scope,
            rep_done_slot: None,
            is_loop_header: false,
            widen_count: 0,
            widen_patches: Vec::new(),
            failed_widens: Vec::new(),
            explored: false,
            entry_pub_ranges: child_prs,
            entry_ymm: san_dest_ymm.map(Box::new),
            final_block: None,
        });

        let id_subst: Vec<u16> = (0..child_num_vars).map(|v| src_dag.var(v)).collect();
        let (edge, m3_maps) = build_edge_cert_to_slot(
            num_func_vars,
            &slots[new_idx as usize],
            new_idx,
            id_subst,
            src_dag,
            &mut edge_ctx,
            edge_hyps,
            edge_hyp_sources,
            dest_core,
            dest_ovs,
        )
        .and_then(|edge| {
            finish_edge_with_secrecy_maps(
                self.m3.is_some(),
                src_dag,
                &mut edge_ctx,
                edge,
                dest_prs,
                &slots[new_idx as usize].entry_pub_ranges,
            )
        })
        .map_err(|e| {
            format!(
                "{fn_name}: fresh child block edge to {new_idx} @ 0x{:x} failed: {e}",
                dest_core.rip
            )
        })?;

        self.explore_block_dfs(
            fn_name,
            num_func_vars,
            ret_addr_node,
            func_nodes,
            regions,
            new_idx as usize,
            ancestors,
            slots,
            ret_sites,
        )?;
        Ok((edge, m3_maps))
    }
}
