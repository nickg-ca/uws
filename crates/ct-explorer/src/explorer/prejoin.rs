//! Skip-if diamond / ladder pre-join and pre-call `SingleTracePromote` lookahead helpers.

use super::cert_emit::decode_at_rip;
use super::join::{build_edge_cert_to_slot, build_edge_deduction_ctx_ext};
use super::{BlockSlot, BundleBuilder, OwnedEdgeCert, PrejoinState, RetSite};
use uws_ct_dag::dag::{ProofCtx, SymDag};
use uws_ct_dag::loops::BlockEntrySnap;
use uws_x86_ct::isa::model::{Operand, RegOrMem, X86Inst};
use uws_x86_ct::symbolic::domain::{Constraint, MemRegionSpec, SymNode, TrackedMemByte};
use uws_x86_ct::symbolic::step::SymCoreState;

impl<'a> BundleBuilder<'a> {
    pub(super) fn block_directly_jumps_to(&self, start_rip: u64, target_rip: u64) -> bool {
        let mut rip = start_rip;
        for step in 0..32 {
            if step > 0 && self.cfg_jump_targets.contains(&rip) {
                return false;
            }
            let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                return false;
            };
            let next_rip = rip.wrapping_add(len as u64);
            match inst {
                X86Inst::Jmp { target } => return target == target_rip,
                X86Inst::Jcc { target, .. } => {
                    return target == target_rip || next_rip == target_rip;
                }
                X86Inst::Ret
                | X86Inst::Iretq
                | X86Inst::Ud2
                | X86Inst::Call { .. }
                | X86Inst::Hlt
                | X86Inst::RepMovs { .. }
                | X86Inst::RepStos { .. } => return false,
                _ => rip = next_rip,
            }
        }
        false
    }

    pub fn straight_line_call_target(&self, start_rip: u64) -> Option<(u64, u64, u16)> {
        let mut rip = start_rip;
        let mut touched_regs: u16 = 0;
        let mark_addr_regs = |a: uws_x86_ct::isa::model::MemAddr, m: &mut u16| {
            if let Some(b) = a.base {
                if b < 16 {
                    *m |= 1u16 << b;
                }
            }
            if let Some((ix, _)) = a.index {
                if ix < 16 {
                    *m |= 1u16 << ix;
                }
            }
        };
        let mark_rm = |rm: RegOrMem, m: &mut u16| match rm {
            RegOrMem::Reg(r) if r < 16 => *m |= 1u16 << r,
            RegOrMem::Mem(a) => mark_addr_regs(a, m),
            _ => {}
        };
        let mark_op = |op: Operand, m: &mut u16| match op {
            Operand::Reg(r) if r < 16 => *m |= 1u16 << r,
            Operand::Mem(a) => mark_addr_regs(a, m),
            _ => {}
        };
        for step in 0..32 {
            if step > 0
                && (self.loop_header_rips.contains(&rip)
                    || self
                        .prejoin_state
                        .as_ref()
                        .is_some_and(|p| p.join_rip == rip))
            {
                return None;
            }
            let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                return None;
            };
            let next_rip = rip.wrapping_add(len as u64);
            match inst {
                X86Inst::Call { target } => return Some((target, next_rip, touched_regs)),
                X86Inst::Jmp { .. }
                | X86Inst::Jcc { .. }
                | X86Inst::Ret
                | X86Inst::Iretq
                | X86Inst::Hlt
                | X86Inst::Ud2
                | X86Inst::RepMovs { .. }
                | X86Inst::RepStos { .. } => return None,
                X86Inst::Mov { dst, src_op, .. } | X86Inst::AluBin { dst, src_op, .. } => {
                    mark_rm(dst, &mut touched_regs);
                    mark_op(src_op, &mut touched_regs);
                    rip = next_rip;
                }
                X86Inst::Movzx { dst_reg, src, .. }
                | X86Inst::Movsx { dst_reg, src, .. }
                | X86Inst::Cmovcc { dst_reg, src, .. } => {
                    if dst_reg < 16 {
                        touched_regs |= 1u16 << dst_reg;
                    }
                    mark_rm(src, &mut touched_regs);
                    rip = next_rip;
                }
                X86Inst::Lea { dst_reg, addr, .. } => {
                    if dst_reg < 16 {
                        touched_regs |= 1u16 << dst_reg;
                    }
                    mark_addr_regs(addr, &mut touched_regs);
                    rip = next_rip;
                }
                X86Inst::Push { src_op } => {
                    mark_op(src_op, &mut touched_regs);
                    rip = next_rip;
                }
                X86Inst::Pop { dst_reg } => {
                    if dst_reg < 16 {
                        touched_regs |= 1u16 << dst_reg;
                    }
                    rip = next_rip;
                }
                X86Inst::AluUnary { dst, .. }
                | X86Inst::Shift { dst, .. }
                | X86Inst::Setcc { dst, .. } => {
                    mark_rm(dst, &mut touched_regs);
                    rip = next_rip;
                }
                _ => {
                    touched_regs = 0xffff;
                    rip = next_rip;
                }
            }
        }
        None
    }

    pub fn pre_call_cached_vcs_masks(&mut self, start_rip: u64) -> (u16, u16) {
        if self.m2.is_none() {
            return (0, 0);
        }
        if let Some((target, call_ft, touched)) = self.straight_line_call_target(start_rip) {
            let vcs = self
                .target_vcs_masks
                .get(&target)
                .and_then(|ms| ms.iter().copied().max_by_key(|m| m.count_ones()))
                .unwrap_or(0);
            if vcs == 0 {
                return (0, 0);
            }
            let dead_after = self.entry_dead_regs_cfg(call_ft);
            let mut dead_vcs = 0u16;
            for r in [3u8, 5, 6, 7, 12, 13, 14, 15] {
                if (vcs & (1u16 << r)) != 0
                    && (touched & (1u16 << r)) == 0
                    && dead_after[r as usize]
                {
                    dead_vcs |= 1u16 << r;
                }
            }
            return (vcs, dead_vcs);
        }
        // 1-hop lookahead across a single `Jmp` / `Jcc` so short pre-call blocks (like
        // `je 0x14003170d -> call process_rx_records`) can promote all-`Secret` callee-saved
        // regs before the branch as well.
        let mut rip = start_rip;
        for step in 0..32 {
            if step > 0
                && (self.loop_header_rips.contains(&rip)
                    || self
                        .prejoin_state
                        .as_ref()
                        .is_some_and(|p| p.join_rip == rip))
            {
                return (0, 0);
            }
            let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                return (0, 0);
            };
            let next_rip = rip.wrapping_add(len as u64);
            match inst {
                X86Inst::Jmp { target } => {
                    if let Some((ct, _, _)) = self.straight_line_call_target(target) {
                        let vcs = self
                            .target_vcs_masks
                            .get(&ct)
                            .and_then(|ms| ms.iter().copied().max_by_key(|m| m.count_ones()))
                            .unwrap_or(0);
                        return (vcs, 0);
                    }
                    return (0, 0);
                }
                X86Inst::Jcc { target, .. } => {
                    let mut vcs = 0u16;
                    for succ in [target, next_rip] {
                        if let Some((ct, _, _)) = self.straight_line_call_target(succ) {
                            vcs |= self
                                .target_vcs_masks
                                .get(&ct)
                                .and_then(|ms| ms.iter().copied().max_by_key(|m| m.count_ones()))
                                .unwrap_or(0);
                        }
                    }
                    return (vcs, 0);
                }
                X86Inst::Call { .. }
                | X86Inst::Ret
                | X86Inst::Iretq
                | X86Inst::Hlt
                | X86Inst::Ud2
                | X86Inst::RepMovs { .. }
                | X86Inst::RepStos { .. } => return (0, 0),
                _ => rip = next_rip,
            }
        }
        (0, 0)
    }

    pub(super) fn is_panic_or_ud2_stub(&self, start_rip: u64) -> bool {
        let mut rip = start_rip;
        for _ in 0..12 {
            let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                return false;
            };
            match inst {
                X86Inst::Ud2 => return true,
                X86Inst::Call { target } => {
                    let sym = self.sym_name(target);
                    return sym.contains("panicking")
                        || sym.contains("rust_begin_unwind")
                        || sym.contains("slice_index_fail");
                }
                X86Inst::Jmp { .. }
                | X86Inst::Jcc { .. }
                | X86Inst::Ret
                | X86Inst::Iretq
                | X86Inst::Hlt => return false,
                _ => rip = rip.wrapping_add(len as u64),
            }
        }
        false
    }

    pub(super) fn straight_line_reaches(&self, start_rip: u64, join_rip: u64) -> bool {
        let mut rip = start_rip;
        let mut rungs = 0usize;
        let mut rung_steps = 0usize;
        for step in 0..320 {
            if rip == join_rip {
                return step > 0;
            }
            if rung_steps >= 16 {
                return false;
            }
            let Ok((inst, len)) = decode_at_rip(self.code_base, self.code, rip) else {
                return false;
            };
            let next_rip = rip.wrapping_add(len as u64);
            rung_steps += 1;
            match inst {
                X86Inst::Jmp { target } => return target == join_rip,
                X86Inst::Jcc { target, .. } => {
                    if target == join_rip {
                        rungs += 1;
                        if rungs > 40 {
                            return false;
                        }
                        rip = next_rip;
                        rung_steps = 0;
                        continue;
                    }
                    if next_rip == join_rip && self.is_panic_or_ud2_stub(target) {
                        return true;
                    }
                    return false;
                }
                X86Inst::Call { target } => {
                    let sym = self.sym_name(target);
                    if sym.contains("panicking")
                        || sym.contains("rust_begin_unwind")
                        || sym.contains("slice_index_fail")
                    {
                        return false;
                    }
                    rip = next_rip;
                }
                X86Inst::Ret
                | X86Inst::Iretq
                | X86Inst::Ud2
                | X86Inst::Hlt
                | X86Inst::RepMovs { .. }
                | X86Inst::RepStos { .. } => return false,
                _ => rip = next_rip,
            }
            if rip == join_rip {
                return true;
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_skip_if_prejoin(
        &mut self,
        fn_name: &str,
        num_func_vars: u16,
        ret_addr_node: u16,
        func_nodes: &[SymNode],
        regions: &[MemRegionSpec],
        dag: &mut SymDag,
        assumptions: &[Constraint],
        ctx: &mut ProofCtx,
        hyp_t: Option<Constraint>,
        hyp_f: Option<Constraint>,
        taken_core: &SymCoreState,
        not_taken_core: &SymCoreState,
        cur_ovs: &[TrackedMemByte],
        loop_scope: Option<u16>,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
    ) -> Result<Option<(OwnedEdgeCert, OwnedEdgeCert)>, String> {
        if self.m2.is_none() || self.prejoin_state.is_some() || self.body_only_header.is_some() {
            return Ok(None);
        }
        let ft_is_short = self.straight_line_reaches(not_taken_core.rip, taken_core.rip);
        let tk_is_short =
            !ft_is_short && self.straight_line_reaches(taken_core.rip, not_taken_core.rip);
        if !ft_is_short && !tk_is_short {
            return Ok(None);
        }
        let (join_rip, short_core, short_hyp, skip_core, skip_hyp) = if ft_is_short {
            (taken_core.rip, *not_taken_core, hyp_f, *taken_core, hyp_t)
        } else {
            (
                not_taken_core.rip,
                *taken_core,
                hyp_t,
                *not_taken_core,
                hyp_f,
            )
        };
        if self.loop_header_rips.contains(&join_rip)
            || ancestors.iter().any(|(_, r, _)| *r == join_rip)
        {
            return Ok(None);
        }

        let saved_slots = slots.clone();
        let saved_slots_len = saved_slots.len();
        let saved_rets = ret_sites.clone();
        let saved_anc_len = ancestors.len();
        let saved_dag_nodes = dag.nodes.len();
        let saved_ctx_steps = ctx.steps.len();

        self.prejoin_state = Some(PrejoinState {
            join_rip,
            loop_scope,
            skip_dag: dag.clone(),
            skip_assumptions: assumptions.to_vec(),
            skip_core,
            skip_ovs: cur_ovs.to_vec(),
            captured_slot: None,
            aborted: false,
        });

        let short_res = self.resolve_or_explore_edge(
            fn_name,
            num_func_vars,
            ret_addr_node,
            func_nodes,
            regions,
            dag,
            assumptions,
            ctx,
            short_hyp,
            &short_core,
            cur_ovs,
            loop_scope,
            ancestors,
            slots,
            ret_sites,
            None,
        );
        let ps_done = self.prejoin_state.take();

        let rollback = |slots: &mut Vec<BlockSlot>,
                        ret_sites: &mut Vec<RetSite>,
                        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
                        dag: &mut SymDag,
                        ctx: &mut ProofCtx| {
            *slots = saved_slots;
            *ret_sites = saved_rets;
            ancestors.truncate(saved_anc_len);
            ctx.rollback_to(dag, saved_ctx_steps, saved_dag_nodes);
        };

        let short_edge = match short_res {
            Ok(e) => e,
            Err(e) => {
                if e.contains("TIMEOUT") {
                    return Err(e);
                }
                rollback(slots, ret_sites, ancestors, dag, ctx);
                return Ok(None);
            }
        };
        let Some(j_idx) = ps_done.and_then(|p| if p.aborted { None } else { p.captured_slot })
        else {
            rollback(slots, ret_sites, ancestors, dag, ctx);
            return Ok(None);
        };

        let (mut skip_edge_ctx, skip_hyps, skip_hyp_sources) =
            build_edge_deduction_ctx_ext(dag, ctx, skip_hyp, &[]);
        let skip_var_subst: Vec<u16> = (0..dag.num_vars).map(|v| dag.var(v)).collect();
        let skip_edge = match build_edge_cert_to_slot(
            num_func_vars,
            &slots[j_idx as usize],
            j_idx,
            skip_var_subst,
            dag,
            &mut skip_edge_ctx,
            skip_hyps,
            skip_hyp_sources,
            &skip_core,
            cur_ovs,
        ) {
            Ok(e) => e,
            Err(_) => {
                rollback(slots, ret_sites, ancestors, dag, ctx);
                return Ok(None);
            }
        };

        if let Err(e) = self.explore_block_dfs(
            fn_name,
            num_func_vars,
            ret_addr_node,
            func_nodes,
            regions,
            j_idx as usize,
            ancestors,
            slots,
            ret_sites,
        ) {
            if e.contains("TIMEOUT") || self.pending_header_widen.is_some() {
                return Err(e);
            }
            rollback(slots, ret_sites, ancestors, dag, ctx);
            return Ok(None);
        }

        if self.trace_hot && slots.len() > saved_slots_len + 40 {
            eprintln!(
                "  [HOT PREJOIN OK] {} join=0x{:x} (j_idx={j_idx}, slots_added={})",
                fn_name,
                join_rip,
                slots.len().saturating_sub(saved_slots_len),
            );
        }
        if ft_is_short {
            Ok(Some((skip_edge, short_edge)))
        } else {
            Ok(Some((short_edge, skip_edge)))
        }
    }
}
