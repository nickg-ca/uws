//! `REP MOVS`/`REP STOS` symbolic terminator and M3 pub-range edge builders.

use super::*;

impl<'a> BundleBuilder<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn build_rep_term_secrecy(
        &mut self,
        fn_name: &str,
        num_func_vars: u16,
        ret_addr_node: u16,
        func_nodes: &[SymNode],
        regions: &[MemRegionSpec],
        b_idx: usize,
        dag: &mut SymDag,
        fresh_vars: &mut Vec<FreshVarDecl>,
        assumptions: &[Constraint],
        ctx: &mut ProofCtx,
        core: &SymCoreState,
        cur_ovs: &[TrackedMemByte],
        cur_prs: &[PubMemRange],
        is_movs: bool,
        width: Width,
        inst_len: usize,
        loop_scope: Option<u16>,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
        dest_ymm: Option<&uws_x86_ct::symbolic::simd::SymYmmState>,
    ) -> Result<
        (
            OwnedRepCert,
            Vec<M3EdgeRangeMap>,
            Vec<M3EdgeRangeMap>,
            Option<PubRangeAccessCert>,
            Option<PubRangeWriteCert>,
            Option<M3RepStridedCopyCert>,
        ),
        String,
    > {
        let san_dest_ymm = dest_ymm.map(|y| sanitize_ymm_for_entry(y, func_nodes.len() as u16));
        let df_b = match core.flags.df {
            AbsFlag::Const(b) => b,
            _ => {
                return Err(format!(
                    "{fn_name}: Rep with non-constant DF at 0x{:x}",
                    core.rip
                ));
            }
        };
        let aw_rcx = read_reg_local(&core.regs, REG_RCX, Width::W64, true);
        let rcx_hint = ctx
            .prove_word_pub_masked(dag, &aw_rcx, Width::W64)
            .ok_or_else(|| format!("{fn_name}: Rep with secret RCX at 0x{:x}", core.rip))?;
        let rcx_node = rcx_hint.node;
        let rcx_eq = rcx_hint.eq_step;
        let zero_node = dag.const_u64(0);
        let fallthrough = core.rip.wrapping_add(inst_len as u64);

        let concrete_rcx = dag.eval_ground_u64(rcx_node).and_then(|c| {
            let cn = dag.const_u64(c);
            if rcx_node == cn {
                Some(c)
            } else {
                // Ensure `rcx_hint.node` is literally `Const(c)` if ground so `check_step_proves_const` sees it!
                None
            }
        });
        // If `rcx` evaluates to ground `c` via `prove_eq`, point `rcx_hint` directly at `Const(c)`!
        let (rcx_hint, concrete_rcx) = if concrete_rcx.is_none() {
            if let Some(c) = dag.eval_ground_u64(rcx_node) {
                let cn = dag.const_u64(c);
                if let Some(eq_c) = ctx.prove_eq(dag, rcx_node, cn) {
                    let chained = ctx.chain_eq(dag, rcx_eq, Some(eq_c));
                    (
                        PubOpHint {
                            node: cn,
                            eq_step: chained,
                        },
                        Some(c),
                    )
                } else {
                    (rcx_hint, None)
                }
            } else if let Some(eq_z) = ctx.try_prove_shr_eq_zero(dag, rcx_node, zero_node) {
                let chained = ctx.chain_eq(dag, rcx_eq, Some(eq_z));
                (
                    PubOpHint {
                        node: zero_node,
                        eq_step: chained,
                    },
                    Some(0),
                )
            } else {
                let sn = dag.nodes.len();
                let ss = ctx.steps.len();
                if let Some(eq_z) = ctx.prove_eq(dag, rcx_node, zero_node) {
                    let chained = ctx.chain_eq(dag, rcx_eq, Some(eq_z));
                    (
                        PubOpHint {
                            node: zero_node,
                            eq_step: chained,
                        },
                        Some(0),
                    )
                } else {
                    ctx.rollback_to(dag, ss, sn);
                    (rcx_hint, None)
                }
            }
        } else {
            (rcx_hint, concrete_rcx)
        };

        // Check if we are ALREADY inside a synthesized single-instruction `Rep` inductive header!
        let is_rep_header = slots[b_idx].is_loop_header
            && slots[b_idx].loop_scope == Some(b_idx as u16)
            && slots[b_idx].rep_done_slot.is_some()
            && slots[b_idx].entry_core.rip == core.rip;

        match RepStrategy::choose(concrete_rcx, width) {
            RepStrategy::ConcreteCount(0) => {
                let done_core = SymCoreState {
                    rip: fallthrough,
                    ..*core
                };
                let arm_eq = Constraint::Eq {
                    a: rcx_hint.node,
                    b: zero_node,
                };
                let mut done_prs = cur_prs.to_vec();
                let (de, done_maps) = self.resolve_or_explore_edge_secrecy(
                    fn_name,
                    num_func_vars,
                    ret_addr_node,
                    func_nodes,
                    regions,
                    dag,
                    assumptions,
                    ctx,
                    Some(arm_eq),
                    &done_core,
                    cur_ovs,
                    loop_scope,
                    ancestors,
                    slots,
                    ret_sites,
                    &mut done_prs,
                    None,
                    dest_ymm,
                )?;
                Ok((
                    OwnedRepCert {
                        rcx_hint,
                        zero_node,
                        done_edge: Some(de),
                        body_hyps: Vec::new(),
                        body_hyp_sources: Vec::new(),
                        body_steps: Vec::new(),
                        rsi_hint: None,
                        rdi_hint: None,
                        src_mem: None,
                        dst_mem: None,
                        new_rsi_raw_node: 0,
                        new_rsi_node: 0,
                        new_rsi_eq_step: None,
                        new_rdi_raw_node: 0,
                        new_rdi_node: 0,
                        new_rdi_eq_step: None,
                        new_rcx_raw_node: 0,
                        new_rcx_node: 0,
                        new_rcx_eq_step: None,
                        loop_edge: None,
                    },
                    done_maps,
                    Vec::new(),
                    None,
                    None,
                    None,
                ))
            }
            RepStrategy::ConcreteCount(_n) => {
                // Concrete `n > 0`: `done_edge = None`, step 1 element, jump to next concrete iteration!
                self.build_rep_step_and_edges_secrecy(
                    fn_name,
                    num_func_vars,
                    ret_addr_node,
                    func_nodes,
                    regions,
                    dag,
                    fresh_vars,
                    assumptions,
                    ctx,
                    core,
                    cur_ovs,
                    cur_prs,
                    rcx_hint,
                    zero_node,
                    false,
                    is_movs,
                    df_b,
                    width,
                    fallthrough,
                    loop_scope,
                    None,
                    None,
                    None,
                    ancestors,
                    slots,
                    ret_sites,
                    dest_ymm,
                )
            }
            RepStrategy::Inductive { .. } if is_rep_header => {
                // Inside the inductive `Rep` header block `b_idx`: `done_edge` -> `rep_done_slot`, `loop_edge` -> `b_idx`!
                let done_slot = slots[b_idx].rep_done_slot;
                let done_extra_len = if let Some(d) = done_slot {
                    let ds = &slots[d as usize];
                    if ds.num_vars == ds.outer_vars + 1 {
                        let v_i_n = dag.var(slots[b_idx].outer_vars);
                        let wb = width.byte_len() as u64;
                        let step_off_n = if wb == 1 {
                            v_i_n
                        } else {
                            let c_wb = dag.const_u64(wb);
                            dag.mul_lo(Width::W64, false, v_i_n, c_wb)
                        };
                        Some(step_off_n)
                    } else {
                        None
                    }
                } else {
                    None
                };
                self.build_rep_step_and_edges_secrecy(
                    fn_name,
                    num_func_vars,
                    ret_addr_node,
                    func_nodes,
                    regions,
                    dag,
                    fresh_vars,
                    assumptions,
                    ctx,
                    core,
                    cur_ovs,
                    cur_prs,
                    rcx_hint,
                    zero_node,
                    true,
                    is_movs,
                    df_b,
                    width,
                    fallthrough,
                    loop_scope,
                    Some(b_idx as u16),
                    done_slot,
                    done_extra_len,
                    ancestors,
                    slots,
                    ret_sites,
                    dest_ymm,
                )
            }
            RepStrategy::Inductive { .. } => {
                // Entry to symbolic/large `Rep` (`!df_b`): synthesize single-instruction `Rep` header block `H_rep`
                // AND a shared post-`Rep` fallthrough block `after_idx` (with zero dead loop variables!).
                if df_b {
                    return Err(format!(
                        "{fn_name}: symbolic Rep with DF=1 unsupported at 0x{:x}",
                        core.rip
                    ));
                }
                let wb = width.byte_len() as u64;
                if !matches!(wb, 1 | 2 | 4 | 8) {
                    return Err(format!(
                        "{fn_name}: symbolic Rep with unsupported width {wb} at 0x{:x}",
                        core.rip
                    ));
                }
                let rdi_0 = raw_word_node_w64(dag, &core.regs, REG_RDI)
                    .ok_or_else(|| format!("{fn_name}: Rep non-public RDI at 0x{:x}", core.rip))?;
                let rsi_0 = if is_movs {
                    Some(raw_word_node_w64(dag, &core.regs, REG_RSI).ok_or_else(|| {
                        format!("{fn_name}: RepMovs non-public RSI at 0x{:x}", core.rip)
                    })?)
                } else {
                    None
                };

                // Find destination region so we drop overrides in that region inside `H_rep` and `after_idx`.
                let dst_addr = MemAddr {
                    base: Some(REG_RDI),
                    index: None,
                    disp: 0,
                    rip_rel: false,
                };
                let mut probe_dag = dag.clone();
                let probe_ctx = ctx.clone();
                let probe_zero = probe_dag.const_u64(0);
                let arm_ne_probe = Constraint::Ne {
                    a: rcx_hint.node,
                    b: probe_zero,
                };
                let (mut pc2, _, _) =
                    build_edge_deduction_ctx(&mut probe_dag, &probe_ctx, Some(arm_ne_probe));
                let mc_probe = pc2
                    .prove_mem_access(
                        &mut probe_dag,
                        regions,
                        self.rdata_base,
                        self.rdata,
                        &core.regs,
                        dst_addr,
                        fallthrough,
                        width,
                        false,
                    )
                    .ok_or_else(|| {
                        format!(
                            "{fn_name}: symbolic Rep dst OOB at 0x{:x} (rdi={rdi_0:?}, rcx={:?}, assumps={:?}, nodes={:?})",
                            core.rip, rcx_hint.node, pc2.assumptions, probe_dag.nodes
                        )
                    })?;
                let h_ovs: Vec<TrackedMemByte> = cur_ovs
                    .iter()
                    .copied()
                    .filter(|ov| ov.region_idx != mc_probe.region_idx)
                    .collect();

                // Build post-`Rep` fallthrough state in outer `dag` (without `v_i`!):
                let end_off_n = if wb == 1 {
                    rcx_hint.node
                } else {
                    let wb_n = dag.const_u64(wb);
                    dag.mul_lo(Width::W64, false, rcx_hint.node, wb_n)
                };
                let after_rdi = dag.alu_val(Width::W64, AluOp::Add, rdi_0, end_off_n);
                let after_rsi = rsi_0.map(|s0| dag.alu_val(Width::W64, AluOp::Add, s0, end_off_n));
                let mut after_regs = core.regs;
                let rcx_base = (REG_RCX as usize) * 8;
                let rcx_all_zeroable = (0..8).all(|k| {
                    matches!(core.regs[rcx_base + k], AbsByte::Const(0))
                        || matches!(
                            core.regs[rcx_base + k],
                            AbsByte::PubExpr { node, byte_idx }
                                if node == rcx_hint.node && byte_idx == (k as u8)
                        )
                });
                if rcx_all_zeroable {
                    for k in 0..8 {
                        after_regs[rcx_base + k] = AbsByte::Const(0);
                    }
                } else {
                    for k in 0..8 {
                        after_regs[rcx_base + k] = AbsByte::Secret;
                    }
                }
                write_reg_local(
                    &mut after_regs,
                    REG_RDI,
                    Width::W64,
                    true,
                    abs_word_from_node(after_rdi),
                );
                if let Some(arsi) = after_rsi {
                    write_reg_local(
                        &mut after_regs,
                        REG_RSI,
                        Width::W64,
                        true,
                        abs_word_from_node(arsi),
                    );
                }

                let mut dst_off_0_dag: Option<u16> = None;
                let mut inductive_b1d = false;
                let mut dst_rep_pub_preserves_prs = false;
                if self.m3.is_some()
                    && !cur_ovs.iter().any(|ov| {
                        ov.region_idx == mc_probe.region_idx && matches!(ov.val, AbsByte::Param(_))
                    })
                {
                    let dst_reg_p = regions[mc_probe.region_idx as usize];
                    if matches!(dst_reg_p.default_class, RegionDefault::PubUnknown)
                        && region_uses_overrides_exec(dst_reg_p.kind)
                        && !dst_reg_p.is_dma
                    {
                        dst_rep_pub_preserves_prs = true;
                    }
                    if matches!(dst_reg_p.default_class, RegionDefault::Secret)
                        && region_uses_overrides_exec(dst_reg_p.kind)
                        && !dst_reg_p.is_dma
                    {
                        let src_pub_ok = if !is_movs {
                            check_abs_word_is_pub(
                                read_reg_local(&core.regs, REG_RAX, width, true),
                                width,
                            )
                        } else {
                            let src_addr = MemAddr {
                                base: Some(REG_RSI),
                                index: None,
                                disp: 0,
                                rip_rel: false,
                            };
                            if let Some(sp) = pc2.prove_mem_access(
                                &mut probe_dag,
                                regions,
                                self.rdata_base,
                                self.rdata,
                                &core.regs,
                                src_addr,
                                fallthrough,
                                width,
                                true,
                            ) {
                                let sreg = regions[sp.region_idx as usize];
                                if region_is_pub_ro_exec(sreg.kind)
                                    || (region_uses_overrides_exec(sreg.kind)
                                        && matches!(sreg.default_class, RegionDefault::PubUnknown)
                                        && !cur_ovs.iter().any(|ov| {
                                            ov.region_idx == sp.region_idx
                                                && matches!(ov.val, AbsByte::Secret)
                                        }))
                                {
                                    true
                                } else if matches!(sreg.default_class, RegionDefault::Secret) {
                                    sp.const_off
                                        .map(|c| dag.const_u64(c as u64))
                                        .or_else(|| {
                                            reintern_probe_node(&probe_dag, dag, sp.off_node)
                                        })
                                        .is_some_and(|s_off| {
                                            let s_len = if wb == 1 {
                                                rcx_hint.node
                                            } else {
                                                let wn = dag.const_u64(wb);
                                                dag.mul_lo(Width::W64, false, rcx_hint.node, wn)
                                            };
                                            cur_prs.iter().any(|pr| {
                                                pr.region_idx == sp.region_idx
                                                    && secrecy_pub_ranges::prove_subrange_contained(
                                                        dag,
                                                        ctx,
                                                        s_off,
                                                        s_len,
                                                        pr.off_node,
                                                        pr.len_node,
                                                    )
                                                    .is_some()
                                            })
                                        })
                                } else {
                                    false
                                }
                            } else {
                                false
                            }
                        };
                        if src_pub_ok {
                            let mut dst_already_full = false;
                            if is_movs {
                                dst_rep_pub_preserves_prs = true;
                                for pr in cur_prs.iter() {
                                    if pr.region_idx == mc_probe.region_idx
                                        && dag.const_of(pr.off_node) == Some(0)
                                    {
                                        if pr.len_node == dst_reg_p.len_node {
                                            dst_already_full = true;
                                            break;
                                        }
                                        let sn = dag.nodes.len();
                                        let ss = probe_ctx.steps.len();
                                        let mut tmp_ctx = probe_ctx.clone();
                                        if tmp_ctx
                                            .prove_eq(dag, pr.len_node, dst_reg_p.len_node)
                                            .is_some()
                                        {
                                            dst_already_full = true;
                                            break;
                                        }
                                        dag.truncate(sn);
                                        let _ = ss;
                                    }
                                }
                            }
                            if !dst_already_full {
                                dst_off_0_dag =
                                    mc_probe.const_off.map(|c| dag.const_u64(c as u64)).or_else(
                                        || reintern_probe_node(&probe_dag, dag, mc_probe.off_node),
                                    );
                                inductive_b1d = dst_off_0_dag.is_some();
                            }
                        }
                    }
                }

                let mut prev_pr_opt: Option<PubMemRange> = None;
                let mut rep_prs: Vec<PubMemRange> = Vec::new();
                if self.m3.is_some() {
                    if let Some(doff) = dst_off_0_dag {
                        for &pr in cur_prs {
                            if pr.region_idx == mc_probe.region_idx && prev_pr_opt.is_none() {
                                let saved_n = dag.nodes.len();
                                let saved_s = ctx.steps.len();
                                let adj = if dag.const_of(pr.off_node) == Some(0) {
                                    pr.len_node == doff
                                        || ctx.prove_eq(dag, pr.len_node, doff).is_some()
                                } else if dag.const_of(pr.len_node) == Some(0) {
                                    pr.off_node == doff
                                        || ctx.prove_eq(dag, pr.off_node, doff).is_some()
                                } else {
                                    let pend = dag.alu_val(
                                        Width::W64,
                                        AluOp::Add,
                                        pr.off_node,
                                        pr.len_node,
                                    );
                                    pend == doff || ctx.prove_eq(dag, pend, doff).is_some()
                                };
                                ctx.rollback_to(dag, saved_s, saved_n);
                                if adj {
                                    prev_pr_opt = Some(pr);
                                    continue;
                                }
                            }
                            if pr.region_idx != mc_probe.region_idx || dst_rep_pub_preserves_prs {
                                rep_prs.push(pr);
                            }
                        }
                    } else {
                        rep_prs = cur_prs
                            .iter()
                            .copied()
                            .filter(|pr| {
                                pr.region_idx != mc_probe.region_idx || dst_rep_pub_preserves_prs
                            })
                            .collect();
                    }
                }

                // Synthesize `H_rep` with fresh `v_i`: `Ule(v_i, N)`, `rcx = Sub(N, v_i)`,
                // `rdi = rdi_0 + wb * v_i`, `rsi = rsi_0 + wb * v_i`.
                let mut h_dag = dag.clone();
                let v_i = h_dag.alloc_var();
                let v_i_n = h_dag.var(v_i);
                let h_rcx = h_dag.alu_val(Width::W64, AluOp::Sub, rcx_hint.node, v_i_n);
                let step_off_n = if wb == 1 {
                    v_i_n
                } else {
                    let wb_n = h_dag.const_u64(wb);
                    h_dag.mul_lo(Width::W64, false, v_i_n, wb_n)
                };
                let h_rdi = h_dag.alu_val(Width::W64, AluOp::Add, rdi_0, step_off_n);
                let mut h_regs = core.regs;
                write_reg_local(
                    &mut h_regs,
                    REG_RCX,
                    Width::W64,
                    true,
                    abs_word_from_node(h_rcx),
                );
                write_reg_local(
                    &mut h_regs,
                    REG_RDI,
                    Width::W64,
                    true,
                    abs_word_from_node(h_rdi),
                );
                if let Some(s0) = rsi_0 {
                    let h_rsi = h_dag.alu_val(Width::W64, AluOp::Add, s0, step_off_n);
                    write_reg_local(
                        &mut h_regs,
                        REG_RSI,
                        Width::W64,
                        true,
                        abs_word_from_node(h_rsi),
                    );
                }

                let can_attach_b1d =
                    inductive_b1d && rep_prs.len() < uws_x86_ct::symbolic::cert::MAX_PUB_RANGES;
                let use_vlen_after =
                    can_attach_b1d && concrete_rcx.is_none() && prev_pr_opt.is_none();
                let mut after_prs_raw = rep_prs.clone();
                let mut h_prs_raw = rep_prs.clone();
                let mut after_dag_opt = if use_vlen_after {
                    let mut ad = dag.clone();
                    let v_len = ad.alloc_var();
                    let v_len_n = ad.var(v_len);
                    Some((ad, v_len_n))
                } else {
                    None
                };
                if can_attach_b1d {
                    let doff = dst_off_0_dag.expect("dst_off_0_dag");
                    if let Some(prev_pr) = prev_pr_opt {
                        let direct_zero =
                            dag.const_of(prev_pr.len_node) == Some(0) && prev_pr.off_node == doff;
                        let prev_len_eff = if dag.const_of(prev_pr.off_node) == Some(0)
                            && matches!(dag.nodes[prev_pr.len_node as usize], SymNode::Var(_))
                            && doff != prev_pr.len_node
                        {
                            doff
                        } else {
                            prev_pr.len_node
                        };
                        let after_len_n = if direct_zero {
                            end_off_n
                        } else {
                            dag.alu_val(Width::W64, AluOp::Add, prev_len_eff, end_off_n)
                        };
                        let h_len_n = if direct_zero {
                            step_off_n
                        } else {
                            h_dag.alu_val(Width::W64, AluOp::Add, prev_len_eff, step_off_n)
                        };
                        after_prs_raw.push(PubMemRange {
                            region_idx: mc_probe.region_idx,
                            off_node: prev_pr.off_node,
                            len_node: after_len_n,
                        });
                        h_prs_raw.push(PubMemRange {
                            region_idx: mc_probe.region_idx,
                            off_node: prev_pr.off_node,
                            len_node: h_len_n,
                        });
                    } else {
                        let after_len_n = after_dag_opt
                            .as_ref()
                            .map_or(end_off_n, |&(_, v_len_n)| v_len_n);
                        after_prs_raw.push(PubMemRange {
                            region_idx: mc_probe.region_idx,
                            off_node: doff,
                            len_node: after_len_n,
                        });
                        h_prs_raw.push(PubMemRange {
                            region_idx: mc_probe.region_idx,
                            off_node: doff,
                            len_node: step_off_n,
                        });
                    }
                }
                let after_core_raw = SymCoreState {
                    regs: after_regs,
                    flags: core.flags,
                    rip: fallthrough,
                };
                let (
                    after_num_vars,
                    after_nodes,
                    after_core_comp,
                    after_ovs_comp,
                    after_assumps_comp,
                    after_prs,
                ) = if let Some((ref ad, v_len_n)) = after_dag_opt.take() {
                    let mut after_assumps_raw = assumptions.to_vec();
                    after_assumps_raw.push(Constraint::Eq {
                        a: v_len_n,
                        b: end_off_n,
                    });
                    let (nodes_c, core_c, ovs_c, assumps_c, prs_c) =
                        compact_block_entry_with_pub_ranges(
                            func_nodes.len(),
                            ad,
                            &after_core_raw,
                            &h_ovs,
                            &after_assumps_raw,
                            &after_prs_raw,
                        );
                    (ad.num_vars, nodes_c, core_c, ovs_c, assumps_c, prs_c)
                } else {
                    let (nodes_c, core_c, ovs_c, assumps_c, prs_c) =
                        compact_block_entry_with_pub_ranges(
                            func_nodes.len(),
                            dag,
                            &after_core_raw,
                            &h_ovs,
                            assumptions,
                            &after_prs_raw,
                        );
                    (dag.num_vars, nodes_c, core_c, ovs_c, assumps_c, prs_c)
                };
                let after_idx = slots.len() as u16;
                let after_entry_len = after_nodes.len() as u16;
                slots.push(BlockSlot {
                    num_vars: after_num_vars,
                    outer_vars: dag.num_vars,
                    header_vars: Vec::new(),
                    entry_node_len: after_entry_len,
                    entry_nodes: std::rc::Rc::new(after_nodes),
                    assumptions: after_assumps_comp,
                    entry_core: after_core_comp,
                    entry_overrides: after_ovs_comp,
                    loop_scope,
                    parent_loop_scope: loop_scope,
                    rep_done_slot: None,
                    is_loop_header: false,
                    widen_count: 0,
                    widen_patches: Vec::new(),
                    failed_widens: Vec::new(),
                    explored: false,
                    entry_pub_ranges: after_prs,
                    entry_ymm: san_dest_ymm.map(Box::new),
                    final_block: None,
                });
                let zero_done_slot = if use_vlen_after {
                    Some(after_idx)
                } else if can_attach_b1d && concrete_rcx.is_none() {
                    let mut z_regs = core.regs;
                    z_regs[rcx_base..(rcx_base + 8)]
                        .copy_from_slice(&after_regs[rcx_base..(rcx_base + 8)]);
                    let z_core_raw = SymCoreState {
                        regs: z_regs,
                        flags: core.flags,
                        rip: fallthrough,
                    };
                    let mut z_prs_raw = cur_prs.to_vec();
                    if let Some(prev_pr) = prev_pr_opt {
                        if let Some(doff) = dst_off_0_dag {
                            if dag.const_of(prev_pr.off_node) == Some(0)
                                && matches!(dag.nodes[prev_pr.len_node as usize], SymNode::Var(_))
                                && doff != prev_pr.len_node
                            {
                                for pr in &mut z_prs_raw {
                                    if *pr == prev_pr {
                                        pr.len_node = doff;
                                    }
                                }
                            }
                        }
                    } else if z_prs_raw.len() < uws_x86_ct::symbolic::cert::MAX_PUB_RANGES {
                        if let Some(doff) = dst_off_0_dag {
                            z_prs_raw.push(PubMemRange {
                                region_idx: mc_probe.region_idx,
                                off_node: doff,
                                len_node: zero_node,
                            });
                        }
                    }
                    let mut z_assumps_raw = assumptions.to_vec();
                    z_assumps_raw.push(Constraint::Eq {
                        a: rcx_hint.node,
                        b: zero_node,
                    });
                    let (z_nodes, z_core, z_ovs, z_assumps, z_prs) =
                        compact_block_entry_with_pub_ranges(
                            func_nodes.len(),
                            dag,
                            &z_core_raw,
                            &h_ovs,
                            &z_assumps_raw,
                            &z_prs_raw,
                        );
                    let z_idx = slots.len() as u16;
                    let z_len = z_nodes.len() as u16;
                    slots.push(BlockSlot {
                        num_vars: dag.num_vars,
                        outer_vars: dag.num_vars,
                        header_vars: Vec::new(),
                        entry_node_len: z_len,
                        entry_nodes: std::rc::Rc::new(z_nodes),
                        assumptions: z_assumps,
                        entry_core: z_core,
                        entry_overrides: z_ovs,
                        loop_scope,
                        parent_loop_scope: loop_scope,
                        rep_done_slot: None,
                        is_loop_header: false,
                        widen_count: 0,
                        widen_patches: Vec::new(),
                        failed_widens: Vec::new(),
                        explored: false,
                        entry_pub_ranges: z_prs,
                        entry_ymm: san_dest_ymm.map(Box::new),
                        final_block: None,
                    });
                    Some(z_idx)
                } else {
                    Some(after_idx)
                };

                let mut h_assumptions = assumptions.to_vec();
                h_assumptions.push(Constraint::Ule {
                    a: v_i_n,
                    b: rcx_hint.node,
                });
                let h_core_raw = SymCoreState {
                    regs: h_regs,
                    flags: core.flags,
                    rip: core.rip,
                };
                let (h_nodes_comp, h_core_comp, h_ovs_comp, h_assumps_comp, h_prs_comp) =
                    compact_block_entry_with_pub_ranges(
                        func_nodes.len(),
                        &h_dag,
                        &h_core_raw,
                        &h_ovs,
                        &h_assumptions,
                        &h_prs_raw,
                    );

                let h_idx = slots.len() as u16;
                let h_entry_len = h_nodes_comp.len() as u16;
                slots.push(BlockSlot {
                    num_vars: h_dag.num_vars,
                    outer_vars: dag.num_vars,
                    header_vars: vec![HeaderVarKind::IterCount],
                    entry_node_len: h_entry_len,
                    entry_nodes: std::rc::Rc::new(h_nodes_comp),
                    assumptions: h_assumps_comp,
                    entry_core: h_core_comp,
                    entry_overrides: h_ovs_comp,
                    loop_scope: Some(h_idx),
                    parent_loop_scope: loop_scope,
                    rep_done_slot: Some(after_idx),
                    is_loop_header: true,
                    widen_count: 0,
                    widen_patches: Vec::new(),
                    failed_widens: Vec::new(),
                    explored: false,
                    entry_pub_ranges: h_prs_comp,
                    entry_ymm: san_dest_ymm.map(Box::new),
                    final_block: None,
                });

                // Explore `H_rep` (`done_edge` -> `after_idx`, `loop_edge` -> `h_idx`),
                // build entry `RepCert` (`done_edge` -> `zero_done_slot`, `loop_edge` -> `h_idx`),
                // then explore `after_idx` (and `zero_done_slot` if distinct) once!
                self.explore_block_dfs(
                    fn_name,
                    num_func_vars,
                    ret_addr_node,
                    func_nodes,
                    regions,
                    h_idx as usize,
                    ancestors,
                    slots,
                    ret_sites,
                )?;

                let entry_done_extra = if zero_done_slot.is_some_and(|d| {
                    let ds = &slots[d as usize];
                    ds.num_vars == ds.outer_vars + 1
                }) {
                    Some(zero_node)
                } else {
                    None
                };
                let rep_res = self.build_rep_step_and_edges_secrecy(
                    fn_name,
                    num_func_vars,
                    ret_addr_node,
                    func_nodes,
                    regions,
                    dag,
                    fresh_vars,
                    assumptions,
                    ctx,
                    core,
                    cur_ovs,
                    cur_prs,
                    rcx_hint,
                    zero_node,
                    concrete_rcx.is_none(),
                    is_movs,
                    df_b,
                    width,
                    fallthrough,
                    loop_scope,
                    Some(h_idx),
                    zero_done_slot,
                    entry_done_extra,
                    ancestors,
                    slots,
                    ret_sites,
                    dest_ymm,
                )?;

                self.explore_block_dfs(
                    fn_name,
                    num_func_vars,
                    ret_addr_node,
                    func_nodes,
                    regions,
                    after_idx as usize,
                    ancestors,
                    slots,
                    ret_sites,
                )?;
                if let Some(z_idx) = zero_done_slot {
                    if z_idx != after_idx {
                        self.explore_block_dfs(
                            fn_name,
                            num_func_vars,
                            ret_addr_node,
                            func_nodes,
                            regions,
                            z_idx as usize,
                            ancestors,
                            slots,
                            ret_sites,
                        )?;
                    }
                }

                Ok(rep_res)
            }
        }
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) fn build_rep_step_and_edges_secrecy(
        &mut self,
        fn_name: &str,
        num_func_vars: u16,
        ret_addr_node: u16,
        func_nodes: &[SymNode],
        regions: &[MemRegionSpec],
        dag: &mut SymDag,
        fresh_vars: &mut Vec<FreshVarDecl>,
        assumptions: &[Constraint],
        ctx: &mut ProofCtx,
        core: &SymCoreState,
        cur_ovs: &[TrackedMemByte],
        cur_prs: &[PubMemRange],
        rcx_hint: PubOpHint,
        zero_node: u16,
        need_done_edge: bool,
        is_movs: bool,
        df_b: bool,
        width: Width,
        fallthrough: u64,
        loop_scope: Option<u16>,
        target_rep_header: Option<u16>,
        target_done_slot: Option<u16>,
        done_extra_len_node: Option<u16>,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
        dest_ymm: Option<&uws_x86_ct::symbolic::simd::SymYmmState>,
    ) -> Result<
        (
            OwnedRepCert,
            Vec<M3EdgeRangeMap>,
            Vec<M3EdgeRangeMap>,
            Option<PubRangeAccessCert>,
            Option<PubRangeWriteCert>,
            Option<M3RepStridedCopyCert>,
        ),
        String,
    > {
        // Pre-intern all nodes needed by `body_steps` into `dag` (`check_term_rep` uses block `nodes`!).
        let wb_u64 = width.byte_len() as u64;
        let step_u64 = if df_b {
            0u64.wrapping_sub(wb_u64)
        } else {
            wb_u64
        };
        let rdi_raw = raw_word_node_w64(dag, &core.regs, REG_RDI)
            .ok_or_else(|| format!("{fn_name}: Rep non-public RDI at 0x{:x}", core.rip))?;
        let rdi_hint = PubOpHint {
            node: rdi_raw,
            eq_step: None,
        };
        let rsi_hint = if is_movs {
            let rsi_raw = raw_word_node_w64(dag, &core.regs, REG_RSI)
                .ok_or_else(|| format!("{fn_name}: RepMovs non-public RSI at 0x{:x}", core.rip))?;
            Some(PubOpHint {
                node: rsi_raw,
                eq_step: None,
            })
        } else {
            None
        };

        let new_rdi_raw_node = dag.addr_offset(rdi_raw, step_u64);
        let new_rcx_raw_node = dag.addr_offset(rcx_hint.node, 0u64.wrapping_sub(1));
        let new_rsi_raw_node = match rsi_hint {
            Some(hs) => dag.addr_offset(hs.node, step_u64),
            None => 0,
        };

        // 1. Build `done_edge` (`rcx == 0`) if needed.
        let (mut done_edge, mut done_edge_ranges) = if need_done_edge {
            let done_core = SymCoreState {
                rip: fallthrough,
                ..*core
            };
            let arm_eq = Constraint::Eq {
                a: rcx_hint.node,
                b: zero_node,
            };
            if let Some(d_idx) = target_done_slot {
                let (mut edge_ctx, edge_hyps, edge_hyp_sources) =
                    build_edge_deduction_ctx(dag, ctx, Some(arm_eq));
                let dst_slot = &slots[d_idx as usize];
                let mut var_subst: Vec<u16> =
                    (0..dst_slot.outer_vars).map(|v| dag.var(v)).collect();
                if let Some(extra_n) = done_extra_len_node {
                    if var_subst.len() < (dst_slot.num_vars as usize) {
                        var_subst.push(extra_n);
                    }
                }
                while var_subst.len() < (dst_slot.num_vars as usize) {
                    let v = var_subst.len() as u16;
                    var_subst.push(dag.var(v));
                }
                let (e, maps) = build_edge_cert_to_slot(
                    num_func_vars,
                    dst_slot,
                    d_idx,
                    var_subst,
                    dag,
                    &mut edge_ctx,
                    edge_hyps,
                    edge_hyp_sources,
                    &done_core,
                    cur_ovs,
                )
                .and_then(|edge| {
                    finish_edge_with_secrecy_maps(
                        self.m3.is_some(),
                        dag,
                        &mut edge_ctx,
                        edge,
                        cur_prs,
                        &slots[d_idx as usize].entry_pub_ranges,
                    )
                })
                .map_err(|e| {
                    format!(
                        "{fn_name}: Rep done_edge to {d_idx} failed: {e} [extra={done_extra_len_node:?} ({:?}), rcx={} ({:?}), arm={arm_eq:?}]",
                        done_extra_len_node.and_then(|n| dag.nodes.get(n as usize)),
                        rcx_hint.node,
                        dag.nodes.get(rcx_hint.node as usize),
                    )
                })?;
                (Some(e), maps)
            } else {
                let mut done_prs = cur_prs.to_vec();
                let (e, maps) = self.resolve_or_explore_edge_secrecy(
                    fn_name,
                    num_func_vars,
                    ret_addr_node,
                    func_nodes,
                    regions,
                    dag,
                    assumptions,
                    ctx,
                    Some(arm_eq),
                    &done_core,
                    cur_ovs,
                    if target_rep_header == loop_scope {
                        None
                    } else {
                        loop_scope
                    },
                    ancestors,
                    slots,
                    ret_sites,
                    &mut done_prs,
                    None,
                    dest_ymm,
                )?;
                (Some(e), maps)
            }
        } else {
            (None, Vec::new())
        };

        let done_w0 = done_edge
            .as_ref()
            .map(|de| slots[de.target_block as usize].widen_patches.len());

        // 2. Build `body_hyps` / `body_steps` under `arm_ne = Ne(rcx, 0)` IN `dag`!
        let arm_ne = Constraint::Ne {
            a: rcx_hint.node,
            b: zero_node,
        };
        let mut body_hyps = Vec::with_capacity(ctx.steps.len() + 1);
        let mut body_hyp_sources = Vec::with_capacity(ctx.steps.len() + 1);
        for (si, st) in ctx.steps.iter().enumerate() {
            body_hyps.push(st.out);
            body_hyp_sources.push(Some(si as u16));
        }
        body_hyps.push(arm_ne);
        body_hyp_sources.push(None);

        let mut body_ctx = ProofCtx::new(body_hyps.clone());
        body_ctx.import_premises_and_saturate_from(dag, ctx.steps.len());

        let dst_addr = MemAddr {
            base: Some(REG_RDI),
            index: None,
            disp: 0,
            rip_rel: false,
        };
        let mut dst_mem = body_ctx
            .prove_mem_access(
                dag,
                regions,
                self.rdata_base,
                self.rdata,
                &core.regs,
                dst_addr,
                fallthrough,
                width,
                false,
            )
            .ok_or_else(|| {
                format!(
                    "{fn_name}: Rep dst OOB at 0x{:x} (rdi={rdi_raw:?}, assumps={:?}, nodes={:?})",
                    core.rip, body_ctx.assumptions, dag.nodes
                )
            })?;
        dst_mem.addr_eq_step = if rdi_raw == dst_mem.addr_node {
            None
        } else {
            Some(
                body_ctx
                    .prove_eq(dag, rdi_raw, dst_mem.addr_node)
                    .ok_or_else(|| format!("{fn_name}: Rep rdi != dst_mem.addr_node"))?,
            )
        };

        let pre_cur_var_exec = dag.num_vars;
        let mut term_pub_range_load: Option<PubRangeAccessCert> = None;
        let dst_reg_top = regions[dst_mem.region_idx as usize];
        let dst_b1d_eligible = self.m3.is_some()
            && !df_b
            && matches!(dst_reg_top.default_class, RegionDefault::Secret)
            && region_uses_overrides_exec(dst_reg_top.kind)
            && !dst_reg_top.is_dma
            && !cur_ovs.iter().any(|ov| {
                ov.region_idx == dst_mem.region_idx && matches!(ov.val, AbsByte::Param(_))
            });

        let src_mem = if is_movs {
            let src_addr = MemAddr {
                base: Some(REG_RSI),
                index: None,
                disp: 0,
                rip_rel: false,
            };
            let mut sm = body_ctx
                .prove_mem_access(
                    dag,
                    regions,
                    self.rdata_base,
                    self.rdata,
                    &core.regs,
                    src_addr,
                    fallthrough,
                    width,
                    true,
                )
                .ok_or_else(|| {
                    let r_desc: Vec<_> = regions
                        .iter()
                        .enumerate()
                        .map(|(ri, reg)| {
                            (
                                ri,
                                reg.kind,
                                reg.base_node,
                                dag.nodes.get(reg.base_node as usize).copied(),
                                reg.len_node,
                                dag.nodes.get(reg.len_node as usize).copied(),
                            )
                        })
                        .collect();
                    format!(
                        "{fn_name}: RepMovs src OOB at 0x{:x} (rsi={:?} ({:?}), rcx={:?} ({:?}), regs={r_desc:?}, assumps={:?})",
                        core.rip,
                        rsi_hint.map(|h| h.node),
                        rsi_hint.and_then(|h| dag.nodes.get(h.node as usize).copied()),
                        rcx_hint.node,
                        dag.nodes.get(rcx_hint.node as usize).copied(),
                        body_ctx.assumptions
                    )
                })?;
            let hs = rsi_hint.unwrap();
            sm.addr_eq_step = if hs.node == sm.addr_node {
                None
            } else {
                Some(
                    body_ctx
                        .prove_eq(dag, hs.node, sm.addr_node)
                        .ok_or_else(|| format!("{fn_name}: RepMovs rsi != src_mem.addr_node"))?,
                )
            };
            let wb = width.byte_len();
            let dst_reg = regions[dst_mem.region_idx as usize];
            let dst_needs_pub = dst_reg.is_sink || dst_reg.is_dma || match dst_mem.const_off {
                Some(c_off) => {
                    c_off <= u32::MAX - 8
                        && (0..wb).any(|k| {
                            uws_x86_ct::symbolic::domain::check_region_default_is_pub(
                                dst_reg.default_class,
                                c_off + (k as u32),
                            )
                        })
                }
                None => match dst_reg.default_class {
                    RegionDefault::Secret => false,
                    RegionDefault::PubUnknown => true,
                    RegionDefault::StridedPubPrefix {
                        stride,
                        pub_prefix_len,
                    } => !dst_mem.stride_slot.is_some_and(|ss| {
                        ss.stride == stride
                            && stride > 0
                            && (ss.start_off % stride) == 0
                            && ss.field_off >= pub_prefix_len
                    }),
                    RegionDefault::StridedSecretRanges {
                        stride,
                        num_ranges,
                        ranges,
                    } => !match dst_mem.stride_slot {
                        Some(ss) => {
                            ss.stride == stride
                                && stride > 0
                                && (ss.start_off % stride) == 0
                                && (ss.field_off as u64) + (wb as u64) <= (stride as u64)
                                && uws_x86_ct::symbolic::domain::check_range_inside_one_secret_range(
                                    num_ranges,
                                    ranges,
                                    ss.field_off as u64,
                                    (ss.field_off as u64) + (wb as u64),
                                )
                        }
                        None => false,
                    },
                },
            };
            if dst_needs_pub || dst_b1d_eligible {
                let src_reg = regions[sm.region_idx as usize];
                if region_is_pub_ro_exec(src_reg.kind) {
                    let covered_by_const_rdata = if let (RegionKind::ImageRdata, Some(c_off)) =
                        (src_reg.kind, sm.const_off)
                    {
                        dag.const_of(src_reg.base_node).is_some_and(|cb| {
                            if cb >= self.rdata_base {
                                let base_rel = (cb - self.rdata_base) as usize;
                                let off = c_off as usize;
                                base_rel <= self.rdata.len()
                                    && off <= self.rdata.len() - base_rel
                                    && self.rdata.len() - base_rel - off >= wb
                            } else {
                                false
                            }
                        })
                    } else {
                        false
                    };
                    if !covered_by_const_rdata {
                        sm.load_pub_node = Some(dag.load_pub(sm.addr_node, width));
                    }
                } else if region_uses_overrides_exec(src_reg.kind) {
                    let all_pub_ov = sm.const_off.is_some_and(|c_off| {
                        c_off <= u32::MAX - 8
                            && (0..wb).all(|k| {
                                matches!(
                                    lookup_override_local(
                                        cur_ovs,
                                        sm.region_idx,
                                        c_off + (k as u32),
                                    ),
                                    Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                )
                            })
                    });
                    if !all_pub_ov {
                        let pub_bytes_ok = match sm.const_off {
                            Some(c_off) => {
                                c_off <= u32::MAX - 8
                                    && (0..wb).all(|k| {
                                        uws_x86_ct::symbolic::domain::check_region_default_is_pub(
                                            src_reg.default_class,
                                            c_off + (k as u32),
                                        )
                                    })
                            }
                            None => match src_reg.default_class {
                                RegionDefault::PubUnknown => true,
                                RegionDefault::StridedPubPrefix {
                                    stride,
                                    pub_prefix_len,
                                } => sm.stride_slot.is_some_and(|ss| {
                                    ss.stride == stride
                                        && stride > 0
                                        && (ss.start_off % stride) == 0
                                        && (ss.field_off as u64) + (wb as u64)
                                            <= (pub_prefix_len as u64)
                                }),
                                RegionDefault::StridedSecretRanges {
                                    stride,
                                    num_ranges,
                                    ranges,
                                } => match sm.stride_slot {
                                    Some(ss) => {
                                        ss.stride == stride
                                            && stride > 0
                                            && (ss.start_off % stride) == 0
                                            && (ss.field_off as u64) + (wb as u64) <= (stride as u64)
                                            && uws_x86_ct::symbolic::domain::check_range_disjoint_secret_ranges(
                                                num_ranges,
                                                ranges,
                                                ss.field_off as u64,
                                                (ss.field_off as u64) + (wb as u64),
                                            )
                                    }
                                    None => sm.sub_range.is_some_and(|sr| {
                                        stride > 0
                                            && sr.lo < sr.hi
                                            && ((sr.lo as u64) / (stride as u64))
                                                == (((sr.hi - 1) as u64) / (stride as u64))
                                            && uws_x86_ct::symbolic::domain::check_range_disjoint_secret_ranges(
                                                num_ranges,
                                                ranges,
                                                (sr.lo as u64) % (stride as u64),
                                                (((sr.hi - 1) as u64) % (stride as u64)) + 1,
                                            )
                                    }),
                                },
                                RegionDefault::Secret => false,
                            },
                        };
                        if pub_bytes_ok {
                            let fv = dag.alloc_var();
                            let vn = dag.var(fv);
                            fresh_vars.push(FreshVarDecl::Unconstrained);
                            sm.load_pub_node = Some(vn);
                        } else if self.m3.is_some()
                            && !df_b
                            && !src_reg.is_dma
                            && !cur_prs.is_empty()
                            && cur_ovs.len() <= MAX_OVERRIDES
                        {
                            if let Some(prac) = secrecy_pub_ranges::build_pub_range_access_for_mc(
                                dag,
                                &mut body_ctx,
                                regions,
                                self.rdata_base,
                                self.rdata,
                                cur_prs,
                                width,
                                &sm,
                            ) {
                                term_pub_range_load = Some(prac);
                                let fv = dag.alloc_var();
                                let vn = dag.var(fv);
                                fresh_vars.push(FreshVarDecl::Unconstrained);
                                sm.load_pub_node = Some(vn);
                            }
                        }
                    } else if self.m3.is_some()
                        && !df_b
                        && !src_reg.is_dma
                        && !cur_prs.is_empty()
                        && cur_ovs.len() <= MAX_OVERRIDES
                        && regions.len() <= 32
                    {
                        if let Some(prac) = secrecy_pub_ranges::build_pub_range_access_for_mc(
                            dag,
                            &mut body_ctx,
                            regions,
                            self.rdata_base,
                            self.rdata,
                            cur_prs,
                            width,
                            &sm,
                        ) {
                            term_pub_range_load = Some(prac);
                        }
                    }
                }
            }
            Some(sm)
        } else {
            None
        };

        let (new_rdi_node, new_rdi_eq_step) = body_ctx.normalize_node(dag, new_rdi_raw_node);
        let (new_rcx_node, new_rcx_eq_step) = body_ctx.normalize_node(dag, new_rcx_raw_node);
        let (new_rsi_node, new_rsi_eq_step) = if is_movs {
            body_ctx.normalize_node(dag, new_rsi_raw_node)
        } else {
            (0, None)
        };

        // Compute post-body state `(loop_core, loop_ovs)` matching `check_term_rep`!
        let aw_val = if is_movs {
            read_mem_local(
                dag,
                regions,
                self.rdata_base,
                self.rdata,
                cur_ovs,
                width,
                src_mem.as_ref().unwrap(),
            )
        } else {
            read_reg_local(&core.regs, REG_RAX, width, true)
        };

        let raw_aw_val = uws_x86_ct::symbolic::domain::AbsWord {
            bytes: aw_val.bytes,
        };
        let mut term_rep_strided_copy: Option<uws_x86_ct::symbolic::cert::M3RepStridedCopyCert> =
            None;
        let mut strided_wipe_span: Option<(u64, u64)> = None;
        if self.m3.is_some()
            && is_movs
            && !df_b
            && term_pub_range_load.is_none()
            && matches!(
                dst_reg_top.default_class,
                RegionDefault::StridedSecretRanges { .. }
            )
            && !check_abs_word_is_pub(raw_aw_val, width)
        {
            if let Some(ref sm) = src_mem {
                if let Some((sc, w_lo, w_hi)) = secrecy_rep_strided::try_synthesize_rep_strided_copy(
                    dag,
                    &mut body_ctx,
                    regions,
                    &self.current_region_invs,
                    cur_ovs,
                    cur_prs,
                    width,
                    &dst_mem,
                    sm,
                    rcx_hint.node,
                    zero_node,
                ) {
                    term_rep_strided_copy = Some(sc);
                    strided_wipe_span = Some((w_lo, w_hi));
                }
            }
        }
        let (loop_ovs, term_pub_range_write, loop_prs) =
            if let Some((wipe_lo, wipe_hi)) = strided_wipe_span {
                let l_ovs: Vec<TrackedMemByte> = cur_ovs
                    .iter()
                    .copied()
                    .filter(|ov| {
                        !(ov.region_idx == dst_mem.region_idx
                            && (ov.off as u64) >= wipe_lo
                            && (ov.off as u64) < wipe_hi)
                    })
                    .collect();
                let l_prs: Vec<PubMemRange> = cur_prs
                    .iter()
                    .copied()
                    .filter(|pr| pr.region_idx != dst_mem.region_idx)
                    .collect();
                (l_ovs, None, l_prs)
            } else {
                let mut ov_buf = alloc_override_buf();
                let mut ov_len = cur_ovs.len();
                ov_buf[..ov_len].copy_from_slice(cur_ovs);
                crate::explorer::inst_hint::tighten_store_sub_range_for_invs(
                    dag,
                    &mut body_ctx,
                    regions,
                    &self.current_region_invs,
                    width,
                    &mut dst_mem,
                );
                attach_store_inv_val_cert(
                    dag,
                    &mut body_ctx,
                    regions,
                    &self.current_region_invs,
                    width,
                    raw_aw_val,
                    &mut dst_mem,
                );
                if !write_mem_abs_exec(
                    &dag.nodes,
                    dag.num_vars,
                    regions,
                    &self.current_region_invs,
                    &body_ctx.steps,
                    self.rdata_base,
                    self.rdata,
                    &mut ov_buf,
                    &mut ov_len,
                    width,
                    raw_aw_val,
                    &dst_mem,
                ) {
                    return Err(format!(
                        "{fn_name}: Rep write_mem_abs_exec failed at 0x{:x} (aw_pub={})",
                        core.rip,
                        check_abs_word_is_pub(raw_aw_val, width),
                    ));
                }
                let l_ovs = ov_buf[..ov_len].to_vec();
                let mut t_prw: Option<PubRangeWriteCert> = None;
                let mut l_prs = if self.m3.is_some() {
                    cur_prs.to_vec()
                } else {
                    Vec::new()
                };
                let all_pub_rep = if !is_movs {
                    check_abs_word_is_pub(raw_aw_val, width)
                } else {
                    term_pub_range_load.is_some()
                        || src_mem.as_ref().is_some_and(|sm| {
                            sm.load_pub_node.is_some()
                                || matches!(
                                    regions[sm.region_idx as usize].kind,
                                    RegionKind::ImageRdata | RegionKind::PublicRo
                                )
                        })
                };
                if dst_b1d_eligible && all_pub_rep && check_abs_word_is_pub(raw_aw_val, width) {
                    t_prw = secrecy_pub_ranges::try_synthesize_pub_range_write_for_mc(
                        dag,
                        &mut body_ctx,
                        regions,
                        cur_ovs,
                        pre_cur_var_exec,
                        width,
                        &dst_mem,
                        &mut l_prs,
                        true,
                    );
                }
                if self.m3.is_some() && !all_pub_rep && t_prw.is_none() {
                    l_prs = filter_rep_pub_ranges(dag, width, &dst_mem, cur_prs);
                }
                (l_ovs, t_prw, l_prs)
            };
        if self.m3.is_some() {
            if let (Some(c_off), Some(cnt)) = (dst_mem.const_off, dag.const_of(rcx_hint.node)) {
                let total_bytes = cnt.saturating_mul(wb_u64);
                if total_bytes <= 4096 {
                    let max_rem = u32::MAX.saturating_sub(c_off);
                    let len = (total_bytes.min(max_rem as u64)) as u32;
                    for k in 0..len {
                        self.current_fn_written_offs
                            .insert((dst_mem.region_idx, c_off + k));
                    }
                } else if let Some(slot) = self
                    .current_fn_written_sym_regions
                    .get_mut(dst_mem.region_idx as usize)
                {
                    *slot = true;
                }
            } else if let Some(slot) = self
                .current_fn_written_sym_regions
                .get_mut(dst_mem.region_idx as usize)
            {
                *slot = true;
            }
        }

        let mut loop_core = *core;
        if is_movs {
            write_reg_local(
                &mut loop_core.regs,
                REG_RSI,
                Width::W64,
                true,
                abs_word_from_node(new_rsi_node),
            );
        }
        write_reg_local(
            &mut loop_core.regs,
            REG_RDI,
            Width::W64,
            true,
            abs_word_from_node(new_rdi_node),
        );
        write_reg_local(
            &mut loop_core.regs,
            REG_RCX,
            Width::W64,
            true,
            abs_word_from_node(new_rcx_node),
        );
        let body_steps = body_ctx.steps.clone();

        // Build `loop_edge` from `(dag, body_steps, None)`!
        let (loop_edge, loop_edge_ranges) = if let Some(h_idx) = target_rep_header {
            // Jump into `slots[h_idx]` (`Rep` inductive header):
            // `var_subst[v_i]` is `Const(1)` when entering from outside, or `v_i + 1` inside `h_idx`!
            let le_hyps: Vec<Constraint> = body_steps.iter().map(|s| s.out).collect();
            let le_hyp_sources: Vec<Option<u16>> =
                (0..body_steps.len()).map(|i| Some(i as u16)).collect();
            let mut le_ded_ctx = ProofCtx::new(le_hyps.clone());
            le_ded_ctx.import_premises_and_saturate_from(dag, body_steps.len());

            let dst_slot = &slots[h_idx as usize];
            let mut var_subst: Vec<u16> =
                (0..(dst_slot.num_vars - 1)).map(|v| dag.var(v)).collect();
            let next_vi = if loop_scope == Some(h_idx) {
                let cur_vi = dag.var(dst_slot.num_vars - 1);
                let one_n = dag.const_u64(1);
                dag.alu_val(Width::W64, AluOp::Add, cur_vi, one_n)
            } else {
                dag.const_u64(1)
            };
            var_subst.push(next_vi);

            build_edge_cert_to_slot(
                num_func_vars,
                dst_slot,
                h_idx,
                var_subst,
                dag,
                &mut le_ded_ctx,
                le_hyps,
                le_hyp_sources,
                &loop_core,
                &loop_ovs,
            )
            .and_then(|edge| {
                finish_edge_with_secrecy_maps(
                    self.m3.is_some(),
                    dag,
                    &mut le_ded_ctx,
                    edge,
                    &loop_prs,
                    &slots[h_idx as usize].entry_pub_ranges,
                )
            })
            .map_err(|e| format!("{fn_name}: Rep loop_edge to {h_idx} failed: {e}"))?
        } else {
            // Concrete unroll step: allocate/explore next concrete block at `core.rip`!
            let mut loop_prs_arg = loop_prs.clone();
            self.resolve_or_explore_edge_secrecy(
                fn_name,
                num_func_vars,
                ret_addr_node,
                func_nodes,
                regions,
                dag,
                assumptions,
                &mut body_ctx,
                None,
                &loop_core,
                &loop_ovs,
                loop_scope,
                ancestors,
                slots,
                ret_sites,
                &mut loop_prs_arg,
                None,
                dest_ymm,
            )?
        };
        if let (Some(ref mut de), Some(w0)) = (done_edge.as_mut(), done_w0) {
            let done_patches: Vec<DiamondPatch> =
                slots[de.target_block as usize].widen_patches[w0..].to_vec();
            for p in &done_patches {
                apply_diamond_patch(de, p);
                apply_diamond_patch_secrecy_edges(&mut done_edge_ranges, p);
            }
        }
        let final_body_steps = body_ctx.steps;

        Ok((
            OwnedRepCert {
                rcx_hint,
                zero_node,
                done_edge,
                body_hyps,
                body_hyp_sources,
                body_steps: final_body_steps,
                rsi_hint,
                rdi_hint: Some(rdi_hint),
                src_mem,
                dst_mem: Some(dst_mem),
                new_rsi_raw_node,
                new_rsi_node,
                new_rsi_eq_step,
                new_rdi_raw_node,
                new_rdi_node,
                new_rdi_eq_step,
                new_rcx_raw_node,
                new_rcx_node,
                new_rcx_eq_step,
                loop_edge: Some(loop_edge),
            },
            done_edge_ranges,
            loop_edge_ranges,
            term_pub_range_load,
            term_pub_range_write,
            term_rep_strided_copy,
        ))
    }
}
