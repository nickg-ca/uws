//! Callee region mapping, pointer classification, and register/arg binding.

use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn build_spec_regions(
    env: &CalleeSpecEnv<'_>,
    refinements: Option<&[RegionRefinement]>,
    vcs_mask: u16,
    generalize_consts: bool,
    allow_pub_span_trim: bool,
    caller_dag: &mut SymDag,
    caller_ctx: &mut ProofCtx,
) -> Result<CalleeSpecRegions, String> {
    let CalleeSpecEnv {
        caller_name,
        caller_regions,
        post_push_core,
        post_push_ovs,
        caller_prs,
        target: _,
        s_hr,
        c_off_ret,
        ret_addr_const_node,
        caller_stack_reg,
        is_chkstk,
        c_off_args,
        live_in_regs,
        all_arg_nodes,
        reg_arg_nodes,
        sub_reg_arg_nodes,
        stack_qword_args,
        arg_win_len,
        static_const_regions,
        stack_param_floor,
        ptr_infos,
        folded_ro_subslices,
        post_push_ov_map,
        base_caller_nodes: _,
        scalar_cache,
        caller_region_invs_snap: _,
        m2_stack_top,
        is_probestack,
        m2_est_budget,
        is_m3,
        target_uses_simd,
        target_is_pub_simd,
        target_sym,
    } = *env;
    let mut c_dag = SymDag::new(0);
    let mut var_subst: Vec<u16> = Vec::new();
    let mut c_regions: Vec<MemRegionSpec> = Vec::new();
    let mut region_binds: Vec<CalleeRegionBind> = Vec::new();
    let mut c_preconds: Vec<Constraint> = Vec::new();

    // Var 0: `v_ret` (`ret_addr_node`)
    let v_ret = c_dag.alloc_var();
    let c_ret_node = c_dag.var(v_ret);
    var_subst.push(ret_addr_const_node);

    // Var 1: `v_sb` (`StackFrame` base).
    // In M2 mode, use the callee's canonical 4KB-aligned transitive stack budget so calls
    // at different caller stack depths share the exact same cached callee certificate!
    let c_budget: u32 = if let Some(est) = m2_est_budget {
        if c_off_ret >= est {
            est
        } else if is_chkstk {
            c_off_ret
        } else if c_off_ret >= 8_192 {
            (c_off_ret / 2_048) * 2_048
        } else {
            c_off_ret
        }
    } else if m2_stack_top.is_some() && !is_chkstk {
        if c_off_ret >= 8_192 {
            (c_off_ret / 2_048) * 2_048
        } else {
            c_off_ret
        }
    } else {
        c_off_ret
    };
    let sb_sub_off: u32 = c_off_ret - c_budget;
    let c_budget_args: u32 = c_budget + 8;
    let caller_sb_sub_node = if sb_sub_off == 0 {
        caller_stack_reg.base_node
    } else {
        caller_dag.addr_offset(caller_stack_reg.base_node, sb_sub_off as u64)
    };

    let v_sb = c_dag.alloc_var();
    let c_sb_node = c_dag.var(v_sb);
    var_subst.push(caller_sb_sub_node);

    // Callee Region 0: `StackFrame` `[v_sb, c_budget)`.
    // SIMD leaves spill non-volatile `XMM6..15` (`AbsByte::CallerXmm(_)`) onto their stack frame,
    // which requires `RegionDefault::Secret` even when an M2 caller has a `PubUnknown` stack.
    let arg_default_class = if matches!(caller_stack_reg.default_class, RegionDefault::PubUnknown) {
        RegionDefault::PubUnknown
    } else {
        RegionDefault::Secret
    };
    let stack_default_class = if target_uses_simd {
        RegionDefault::Secret
    } else {
        arg_default_class
    };
    let c_frame_len_n = c_dag.const_u64(c_budget as u64);
    c_regions.push(MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node: c_sb_node,
        len_node: c_frame_len_n,
        default_class: stack_default_class,
        is_sink: false,
        is_dma: false,
    });
    region_binds.push(CalleeRegionBind {
        caller_region_idx: s_hr,
        const_sub_off: Some(sb_sub_off),
        sub_off_node: None,
        sub_base_add_node: caller_sb_sub_node,
        base_eq_step: None,
        sub_end_add_node: 0,
        end_no_ovf_step: None,
        end_bound_step: None,
        sub_stride_slot: None,
    });

    // Callee Region 1: `StackRetAddr` `[v_sb + c_budget, 8)`
    let c_rsp_node = c_dag.addr_offset(c_sb_node, c_budget as u64);
    let c_eight_n = c_dag.const_u64(8);
    c_regions.push(MemRegionSpec {
        kind: RegionKind::StackRetAddr {
            ret_node: c_ret_node,
        },
        base_node: c_rsp_node,
        len_node: c_eight_n,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    });
    let caller_rsp_off_n = caller_dag.addr_offset(caller_stack_reg.base_node, c_off_ret as u64);
    let rsp_base_eq = if sb_sub_off == 0 {
        None
    } else {
        let mapped_rsp = caller_dag.addr_offset(caller_sb_sub_node, c_budget as u64);
        Some(
            caller_ctx
                .prove_eq(caller_dag, caller_rsp_off_n, mapped_rsp)
                .ok_or_else(|| format!("{caller_name}: callee ret-addr base eq failed"))?,
        )
    };
    region_binds.push(CalleeRegionBind {
        caller_region_idx: s_hr,
        const_sub_off: Some(c_off_ret),
        sub_off_node: None,
        sub_base_add_node: caller_rsp_off_n,
        base_eq_step: rsp_base_eq,
        sub_end_add_node: 0,
        end_no_ovf_step: None,
        end_bound_step: None,
        sub_stride_slot: None,
    });

    // Callee Region 2: `StackArgRo` `[v_sb + c_budget_args, c_arg_win_len)`
    let reg2_tight_len = refinements
        .and_then(|rs| rs.get(2))
        .and_then(|re| re.tight_len);
    let _reg2_needed = refinements
        .and_then(|rs| rs.get(2))
        .and_then(|re| re.needed_pub_offs.as_deref());
    let c_arg_win_len = reg2_tight_len.map_or(arg_win_len, |tl| arg_win_len.min(tl));
    let c_args_base = c_dag.addr_offset(c_sb_node, c_budget_args as u64);
    let c_args_len_n = c_dag.const_u64(c_arg_win_len);
    c_regions.push(MemRegionSpec {
        kind: RegionKind::StackArgRo,
        base_node: c_args_base,
        len_node: c_args_len_n,
        default_class: arg_default_class,
        is_sink: false,
        is_dma: false,
    });
    let caller_args_off_n = caller_dag.addr_offset(caller_stack_reg.base_node, c_off_args as u64);
    let args_base_eq = if sb_sub_off == 0 {
        None
    } else {
        let mapped_args = caller_dag.addr_offset(caller_sb_sub_node, c_budget_args as u64);
        Some(
            caller_ctx
                .prove_eq(caller_dag, caller_args_off_n, mapped_args)
                .ok_or_else(|| format!("{caller_name}: callee arg-win base eq failed"))?,
        )
    };
    region_binds.push(CalleeRegionBind {
        caller_region_idx: s_hr,
        const_sub_off: Some(c_off_args),
        sub_off_node: None,
        sub_base_add_node: caller_args_off_n,
        base_eq_step: args_base_eq,
        sub_end_add_node: 0,
        end_no_ovf_step: None,
        end_bound_step: None,
        sub_stride_slot: None,
    });

    // Total stack `NoOverflowAdd` precondition for Callee Regions 0, 1, 2:
    let total_c_stack = (c_budget_args as u64) + c_arg_win_len;
    let total_c_stack_n = c_dag.const_u64(total_c_stack);
    c_preconds.push(Constraint::NoOverflowAdd {
        a: c_sb_node,
        b: total_c_stack_n,
    });
    if let Some(stack_top) = m2_stack_top {
        let non_isr_floor = (stack_top - 512 * 1024) + 128;
        let floor_c = c_dag.const_u64(non_isr_floor);
        let max_sb_c = c_dag.const_u64(stack_top.saturating_sub(c_budget as u64));
        c_preconds.push(Constraint::Ule {
            a: floor_c,
            b: c_sb_node,
        });
        c_preconds.push(Constraint::Ule {
            a: c_sb_node,
            b: max_sb_c,
        });
    }

    // Static constant regions (`.rdata` + referenced `.data`/`.bss` globals in M2):
    for &(sr_hr, sr_kind, sr_base, sr_len, sr_def, sr_sink, sr_dma) in static_const_regions {
        let c_sr_base = c_dag.const_u64(sr_base);
        let c_sr_len = c_dag.const_u64(sr_len);
        c_regions.push(MemRegionSpec {
            kind: sr_kind,
            base_node: c_sr_base,
            len_node: c_sr_len,
            default_class: sr_def,
            is_sink: sr_sink,
            is_dma: sr_dma,
        });
        c_preconds.push(Constraint::Disjoint {
            b1: c_sb_node,
            l1: total_c_stack_n,
            b2: c_sr_base,
            l2: c_sr_len,
        });
        region_binds.push(CalleeRegionBind {
            caller_region_idx: sr_hr,
            const_sub_off: Some(0),
            sub_off_node: None,
            sub_base_add_node: 0,
            base_eq_step: None,
            sub_end_add_node: 0,
            end_no_ovf_step: None,
            end_bound_step: None,
            sub_stride_slot: None,
        });
    }
    let first_dyn_cr = c_regions.len();

    // Map from `ptr_infos` index -> `Option<(callee_region_idx, callee_ptr_node, const_sub_len)>`
    let mut ptr_callee_nodes: Vec<Option<(u8, u16, Option<u64>)>> = Vec::new();
    // Track scalar/length variables `(callee_var_node, caller_node)` for relational preconditions!
    let mut scalar_vars: Vec<(u16, u16)> = Vec::new();
    // Track callee region capacity variables introduced purely by dynamic sub-slice bounds
    // (`Sub(limit, dyn_off)`) that are NOT directly passed as scalar arguments/overrides.
    let mut dyn_cap_vars: Vec<u16> = Vec::new();
    // Track scalar/capacity variables generalized from concrete caller constants on M2
    // 2nd-call generalization so precondition emission avoids pinning exact constant values.
    let mut gen_const_vars: Vec<u16> = Vec::new();

    let get_or_alloc_scalar_var = |c_dag: &mut SymDag,
                                   var_subst: &mut Vec<u16>,
                                   scalar_vars: &mut Vec<(u16, u16)>,
                                   gen_const_vars: &mut Vec<u16>,
                                   caller_dag: &mut SymDag,
                                   caller_ctx: &mut ProofCtx,
                                   cn: u16|
     -> u16 {
        if let Some(c) = caller_dag.eval_ground_u64(cn) {
            let g_cn = caller_dag.const_u64(c);
            let in_static_region = static_const_regions
                .iter()
                .any(|&(_, _, sb, sl, _, _, _)| c >= sb && (c - sb) < sl);
            if generalize_consts && !in_static_region && !is_chkstk {
                let v_s = c_dag.alloc_var();
                let vn = c_dag.var(v_s);
                var_subst.push(cn);
                scalar_vars.push((vn, cn));
                gen_const_vars.push(vn);
                return vn;
            }
            let keep_const = m2_stack_top.is_none() || c <= 65536 || in_static_region || is_chkstk;
            if keep_const && (cn == g_cn || caller_ctx.prove_eq(caller_dag, cn, g_cn).is_some()) {
                return c_dag.const_u64(c);
            }
        }
        let cn_is_pack = matches!(
            caller_dag.nodes.get(cn as usize),
            Some(SymNode::PackBytes { .. })
        );
        for &(cv_n, existing_cn) in scalar_vars.iter() {
            let ex_is_pack = matches!(
                caller_dag.nodes.get(existing_cn as usize),
                Some(SymNode::PackBytes { .. })
            );
            if existing_cn == cn
                || (!cn_is_pack
                    && !ex_is_pack
                    && caller_ctx.prove_eq(caller_dag, existing_cn, cn).is_some())
            {
                return cv_n;
            }
        }
        let v = c_dag.alloc_var();
        let vn = c_dag.var(v);
        var_subst.push(cn);
        scalar_vars.push((vn, cn));
        vn
    };

    let mut ptr_cr_idxs: Vec<Option<usize>> = Vec::with_capacity(ptr_infos.len());
    {
        let mut next_cr = c_regions.len();
        for info in ptr_infos {
            let h_reg = caller_regions[info.hr as usize];
            if matches!(
                h_reg.kind,
                RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
            ) || static_const_regions.iter().any(|x| x.0 == info.hr)
            {
                ptr_cr_idxs.push(None);
            } else {
                ptr_cr_idxs.push(Some(next_cr));
                next_cr += 1;
            }
        }
    }

    for pi in 0..ptr_infos.len() {
        let info = ptr_infos[pi].clone();
        let h_reg = caller_regions[info.hr as usize];
        if matches!(
            h_reg.kind,
            RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
        ) || static_const_regions.iter().any(|x| x.0 == info.hr)
        {
            ptr_callee_nodes.push(None);
            continue;
        }
        let cr_idx = c_regions.len() as u8;
        let ref_entry = refinements.and_then(|rs| rs.get(cr_idx as usize));
        let may_overlap_ro_sibling =
            matches!(ref_entry, Some(RegionRefinement { written: false, .. }))
                && ptr_infos.iter().enumerate().any(|(pj, other)| {
                    if pj == pi || other.hr != info.hr {
                        return false;
                    }
                    if info.dyn_off.is_none() && other.dyn_off.is_none() {
                        return false;
                    }
                    let Some(ocr) = ptr_cr_idxs[pj] else {
                        return false;
                    };
                    let other_ro = refinements
                        .and_then(|rs| rs.get(ocr))
                        .is_some_and(|re| !re.written);
                    other_ro && {
                        let sep_key = if pi < pj { (pi, pj) } else { (pj, pi) };
                        let cached_sep = scalar_cache.borrow().dyn_rw_sep.get(&sep_key).copied();
                        let sep = match cached_sep {
                            Some(v) => v,
                            None => {
                                let v = dyn_rw_pair_provably_separated(
                                    caller_dag,
                                    caller_ctx,
                                    h_reg.len_node,
                                    info.const_off,
                                    info.dyn_off,
                                    other.const_off,
                                    other.dyn_off,
                                );
                                scalar_cache.borrow_mut().dyn_rw_sep.insert(sep_key, v);
                                v
                            }
                        };
                        !sep
                    }
                });

        let v_ptr = c_dag.alloc_var();
        let c_ptr_n = c_dag.var(v_ptr);

        if let Some(c_off) = info.const_off {
            let exact_ptr_caller = if c_off == 0 {
                h_reg.base_node
            } else {
                caller_dag.addr_offset(h_reg.base_node, c_off as u64)
            };
            let v_ptr_subst_idx = var_subst.len();
            var_subst.push(info.ptr_caller_node);
            let base_eq_step = if c_off == 0 {
                if info.ptr_caller_node == h_reg.base_node {
                    None
                } else {
                    Some(
                        caller_ctx
                            .prove_eq(caller_dag, info.ptr_caller_node, h_reg.base_node)
                            .ok_or_else(|| format!("{caller_name}: ptr base eq failed"))?,
                    )
                }
            } else if exact_ptr_caller == info.ptr_caller_node {
                None
            } else {
                Some(
                    caller_ctx
                        .prove_eq(caller_dag, exact_ptr_caller, info.ptr_caller_node)
                        .ok_or_else(|| format!("{caller_name}: ptr offset eq failed"))?,
                )
            };

            if let Some(hl_const) = caller_dag.const_of(h_reg.len_node) {
                let mut limit = if info.hr == s_hr && (c_off as u64) < stack_param_floor {
                    stack_param_floor
                } else {
                    hl_const
                };
                if region_uses_overrides_exec(h_reg.kind) {
                    for (pj, other) in ptr_infos.iter().enumerate() {
                        if pj != pi && other.hr == info.hr {
                            if let Some(o_off) = other.const_off {
                                if o_off > c_off {
                                    limit = limit.min(o_off as u64);
                                }
                            } else if let Some(o_dyn) = other.dyn_off {
                                if let Some(o_lb) = proven_dyn_off_const_lb(
                                    caller_dag,
                                    caller_ctx,
                                    o_dyn,
                                    c_off as u64,
                                    limit,
                                ) {
                                    limit = limit.min(o_lb);
                                }
                            }
                        }
                    }
                }
                let mut upper_sub_len = limit.saturating_sub(c_off as u64);
                let mut memcpy_dst_exact_len: Option<u64> = None;
                if is_m3
                    && ((target_sym == "memcpy" || target_sym.ends_with("::memcpy"))
                        || (target_sym == "memset" || target_sym.ends_with("::memset")))
                {
                    let is_len_bounded_arg = reg_arg_nodes.iter().any(|&(r, n)| {
                        n == info.ptr_caller_node
                            && (r == REG_RCX
                                || (r == REG_RDX
                                    && (target_sym == "memcpy"
                                        || target_sym.ends_with("::memcpy"))))
                    });
                    if is_len_bounded_arg {
                        if let Some(l) = reg_arg_nodes
                            .iter()
                            .find(|&&(r, _)| r == REG_R8)
                            .and_then(|&(_, ln)| caller_dag.eval_ground_u64(ln))
                        {
                            if l > 0 && l <= upper_sub_len {
                                if reg_arg_nodes
                                    .iter()
                                    .any(|&(r, n)| r == REG_RCX && n == info.ptr_caller_node)
                                {
                                    memcpy_dst_exact_len = Some(l);
                                }
                                if l < upper_sub_len {
                                    upper_sub_len = l;
                                }
                            }
                        }
                    }
                }
                if ref_entry.is_none_or(|re| re.tight_len.is_none())
                    && !caller_strided_sub_is_pub(h_reg, c_off, upper_sub_len)
                {
                    if let RegionDefault::StridedSecretRanges {
                        stride,
                        num_ranges,
                        ranges,
                    } = h_reg.default_class
                    {
                        if stride > 0 {
                            let rem = c_off % stride;
                            let all_r = [
                                ranges.r0, ranges.r1, ranges.r2, ranges.r3, ranges.r4, ranges.r5,
                                ranges.r6, ranges.r7,
                            ];
                            let active = &all_r[..(num_ranges as usize).min(8)];
                            if rem == 0 {
                                let next_sec_lo = active
                                    .iter()
                                    .map(|sr| sr.start)
                                    .min()
                                    .unwrap_or(stride)
                                    .min(stride);
                                let pub_span = next_sec_lo as u64;
                                let keep_strided_dst = memcpy_dst_exact_len
                                    .is_some_and(|l| l > pub_span && l <= (stride as u64));
                                let paired_fits_pub = is_m3
                                    && allow_pub_span_trim
                                    && pub_span > 0
                                    && reg_arg_nodes
                                        .iter()
                                        .find_map(|&(r, n)| {
                                            (n == info.ptr_caller_node).then_some(match r {
                                                REG_RCX => Some(REG_RDX),
                                                REG_RDX => Some(REG_R8),
                                                REG_R8 => Some(REG_R9),
                                                _ => None,
                                            })
                                        })
                                        .flatten()
                                        .and_then(|lr| {
                                            reg_arg_nodes
                                                .iter()
                                                .find(|&&(r, _)| r == lr)
                                                .map(|&(_, ln)| ln)
                                        })
                                        .is_some_and(|ln| {
                                            if let Some(l) = caller_dag.eval_ground_u64(ln) {
                                                l > 0 && l <= pub_span
                                            } else {
                                                let (s_try, n_try) = (
                                                    caller_ctx.steps.len(),
                                                    caller_dag.nodes.len(),
                                                );
                                                let pub_n = caller_dag.const_u64(pub_span);
                                                let ok = caller_ctx
                                                    .prove_ule_depth(caller_dag, ln, pub_n, 3)
                                                    .is_some();
                                                if !ok {
                                                    caller_ctx
                                                        .rollback_to(caller_dag, s_try, n_try);
                                                }
                                                ok
                                            }
                                        });
                                if !keep_strided_dst
                                    && paired_fits_pub
                                    && pub_span > 0
                                    && pub_span < upper_sub_len
                                {
                                    upper_sub_len = pub_span;
                                }
                            } else {
                                if let Some(sec_sr) =
                                    active.iter().find(|sr| rem >= sr.start && rem < sr.end)
                                {
                                    let sec_span = sec_sr.end.saturating_sub(rem) as u64;
                                    let paired_fits_sec = is_m3
                                        && reg_arg_nodes
                                            .iter()
                                            .find_map(|&(r, n)| {
                                                (n == info.ptr_caller_node).then_some(match r {
                                                    REG_RCX => Some(REG_RDX),
                                                    REG_RDX => Some(REG_R8),
                                                    REG_R8 => Some(REG_R9),
                                                    _ => None,
                                                })
                                            })
                                            .flatten()
                                            .and_then(|lr| {
                                                reg_arg_nodes
                                                    .iter()
                                                    .find(|&&(r, _)| r == lr)
                                                    .map(|&(_, ln)| ln)
                                            })
                                            .is_some_and(|ln| {
                                                if let Some(l) = caller_dag.eval_ground_u64(ln) {
                                                    l > 0 && l <= sec_span
                                                } else {
                                                    let (s_try, n_try) = (
                                                        caller_ctx.steps.len(),
                                                        caller_dag.nodes.len(),
                                                    );
                                                    let sec_n = caller_dag.const_u64(sec_span);
                                                    let ok = caller_ctx
                                                        .prove_ule_depth(caller_dag, ln, sec_n, 3)
                                                        .is_some();
                                                    if !ok {
                                                        caller_ctx
                                                            .rollback_to(caller_dag, s_try, n_try);
                                                    }
                                                    ok
                                                }
                                            });
                                    if paired_fits_sec && sec_span > 0 && sec_span < upper_sub_len {
                                        upper_sub_len = sec_span;
                                    }
                                } else {
                                    let next_sec_lo = active
                                        .iter()
                                        .filter(|sr| sr.start > rem)
                                        .map(|sr| sr.start)
                                        .min()
                                        .unwrap_or(stride)
                                        .min(stride);
                                    let pub_span = next_sec_lo.saturating_sub(rem) as u64;
                                    let keep_strided_dst = memcpy_dst_exact_len.is_some_and(|l| {
                                        l > pub_span && (rem as u64) + l <= (stride as u64)
                                    });
                                    if !keep_strided_dst && pub_span > 0 && pub_span < upper_sub_len
                                    {
                                        upper_sub_len = pub_span;
                                    }
                                }
                            }
                        }
                    }
                }
                if is_m3
                    && allow_pub_span_trim
                    && !may_overlap_ro_sibling
                    && ref_entry.is_none_or(|re| !re.written && re.tight_len.is_none())
                    && region_uses_overrides_exec(h_reg.kind)
                    && !h_reg.is_dma
                    && matches!(h_reg.default_class, RegionDefault::Secret)
                {
                    let paired_len_reg = reg_arg_nodes.iter().find_map(|&(r, n)| {
                        if n == info.ptr_caller_node {
                            match r {
                                REG_RCX => Some(REG_RDX),
                                REG_RDX => Some(REG_R8),
                                REG_R8 => Some(REG_R9),
                                _ => None,
                            }
                        } else {
                            None
                        }
                    });
                    if let Some(len_reg) = paired_len_reg {
                        if let Some(&(_, ln)) = reg_arg_nodes.iter().find(|&&(r, _)| r == len_reg) {
                            if let Some(l) = caller_dag.eval_ground_u64(ln) {
                                if (1..=4096).contains(&l)
                                    && l < upper_sub_len
                                    && (c_off as u64) + l <= (u32::MAX as u64)
                                {
                                    let l_u32 = l as u32;
                                    let is_pub_at = |off: u32| {
                                        matches!(
                                            post_push_ov_map.get(&(info.hr, off)).copied(),
                                            Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                        )
                                    };
                                    let all_ovs_pub = (0..l_u32).all(|k| is_pub_at(c_off + k));
                                    let pr_covers = if all_ovs_pub {
                                        false
                                    } else {
                                        let off_n = caller_dag.const_u64(c_off as u64);
                                        let len_n = caller_dag.const_u64(l);
                                        caller_pr_covers_slice(
                                            caller_dag, caller_ctx, caller_prs, info.hr, off_n,
                                            len_n,
                                        )
                                    };
                                    if all_ovs_pub || pr_covers {
                                        upper_sub_len = l;
                                    }
                                }
                            } else {
                                for spr in caller_prs.iter().rev() {
                                    if spr.region_idx != info.hr {
                                        continue;
                                    }
                                    let (Some(spr_off), Some(spr_len)) = (
                                        caller_dag.eval_ground_u64(spr.off_node),
                                        caller_dag.eval_ground_u64(spr.len_node),
                                    ) else {
                                        continue;
                                    };
                                    let c_off_u64 = c_off as u64;
                                    if spr_off <= c_off_u64
                                        && c_off_u64 < spr_off.saturating_add(spr_len)
                                    {
                                        let mut end = spr_off.saturating_add(spr_len);
                                        loop {
                                            let mut next_end = end;
                                            for other in caller_prs.iter() {
                                                if other.region_idx != info.hr {
                                                    continue;
                                                }
                                                if let (Some(oo), Some(ol)) = (
                                                    caller_dag.eval_ground_u64(other.off_node),
                                                    caller_dag.eval_ground_u64(other.len_node),
                                                ) {
                                                    let oe = oo.saturating_add(ol);
                                                    if oo <= end && oe > next_end {
                                                        next_end = oe;
                                                    }
                                                }
                                            }
                                            if next_end == end {
                                                break;
                                            }
                                            end = next_end;
                                        }
                                        let avail = end - c_off_u64;
                                        if avail > 0 && avail < upper_sub_len {
                                            let (s_try, n_try) =
                                                (caller_ctx.steps.len(), caller_dag.nodes.len());
                                            let avail_n = caller_dag.const_u64(avail);
                                            let ok = caller_ctx
                                                .prove_ule_depth(caller_dag, ln, avail_n, 3)
                                                .is_some();
                                            if ok {
                                                upper_sub_len = avail;
                                                break;
                                            }
                                            caller_ctx.rollback_to(caller_dag, s_try, n_try);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                let mut sym_pr_handled = false;
                if is_m3
                    && !may_overlap_ro_sibling
                    && region_uses_overrides_exec(h_reg.kind)
                    && !h_reg.is_dma
                    && matches!(h_reg.default_class, RegionDefault::Secret)
                    && matches!(
                        ref_entry,
                        Some(RegionRefinement {
                            written: false,
                            tight_len: None,
                            ..
                        })
                    )
                    && !caller_prs.is_empty()
                {
                    for spr in caller_prs.iter().rev() {
                        if spr.region_idx != info.hr
                            || caller_dag.eval_ground_u64(spr.off_node) != Some(c_off as u64)
                            || caller_dag.eval_ground_u64(spr.len_node).is_some()
                        {
                            continue;
                        }
                        let pr_len = spr.len_node;
                        let (s_try, n_try) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                        let upper_n = caller_dag.const_u64(upper_sub_len);
                        let fit_upper = caller_ctx
                            .prove_ule_depth(caller_dag, pr_len, upper_n, 3)
                            .is_some();
                        let geom_ok = if fit_upper {
                            if c_off == 0 {
                                caller_ctx
                                    .prove_ule(caller_dag, pr_len, h_reg.len_node)
                                    .map(|bs| (None, 0u16, None, Some(bs)))
                            } else {
                                let off_cn = caller_dag.const_u64(c_off as u64);
                                let end_add =
                                    caller_dag.alu_val(Width::W64, AluOp::Add, off_cn, pr_len);
                                match (
                                    caller_ctx.prove_no_overflow_add(caller_dag, off_cn, pr_len),
                                    caller_ctx.prove_ule(caller_dag, end_add, h_reg.len_node),
                                ) {
                                    (Some(nos), Some(bs)) => {
                                        Some((Some(off_cn), end_add, Some(nos), Some(bs)))
                                    }
                                    _ => None,
                                }
                            }
                        } else {
                            None
                        };
                        if let Some((
                            sub_off_node,
                            sub_end_add_node,
                            end_no_ovf_step,
                            end_bound_step,
                        )) = geom_ok
                        {
                            let c_len_n = get_or_alloc_scalar_var(
                                &mut c_dag,
                                &mut var_subst,
                                &mut scalar_vars,
                                &mut gen_const_vars,
                                caller_dag,
                                caller_ctx,
                                pr_len,
                            );
                            c_preconds.push(Constraint::RegionValid {
                                base: c_ptr_n,
                                len: c_len_n,
                            });
                            if caller_ctx
                                .prove_no_overflow_add(caller_dag, info.ptr_caller_node, pr_len)
                                .is_some()
                            {
                                c_preconds.push(Constraint::NoOverflowAdd {
                                    a: c_ptr_n,
                                    b: c_len_n,
                                });
                            }
                            c_regions.push(MemRegionSpec {
                                kind: RegionKind::StackArgRo,
                                base_node: c_ptr_n,
                                len_node: c_len_n,
                                default_class: RegionDefault::PubUnknown,
                                is_sink: false,
                                is_dma: false,
                            });
                            region_binds.push(CalleeRegionBind {
                                caller_region_idx: info.hr,
                                const_sub_off: Some(c_off),
                                sub_off_node,
                                sub_base_add_node: exact_ptr_caller,
                                base_eq_step,
                                sub_end_add_node,
                                end_no_ovf_step,
                                end_bound_step,
                                sub_stride_slot: None,
                            });
                            ptr_callee_nodes.push(Some((cr_idx, c_ptr_n, None)));
                            sym_pr_handled = true;
                            break;
                        }
                        caller_ctx.rollback_to(caller_dag, s_try, n_try);
                    }
                }
                if !sym_pr_handled {
                    let mut sub_len = match ref_entry {
                        Some(RegionRefinement {
                            tight_len: Some(tight),
                            ..
                        }) => (*tight).min(upper_sub_len),
                        _ => upper_sub_len,
                    };
                    let is_memcpy = target_sym == "memcpy" || target_sym.ends_with("::memcpy");
                    let is_memset = target_sym == "memset" || target_sym.ends_with("::memset");
                    if is_m3
                        && allow_pub_span_trim
                        && (info.hr == s_hr
                            || ((is_memcpy || is_memset)
                                && region_uses_overrides_exec(h_reg.kind)
                                && !h_reg.is_dma))
                        && !may_overlap_ro_sibling
                        && matches!(h_reg.default_class, RegionDefault::Secret)
                    {
                        let paired_len_node = reg_arg_nodes
                            .iter()
                            .find_map(|&(r, n)| {
                                (n == info.ptr_caller_node).then_some(if is_memcpy {
                                    match r {
                                        REG_RCX | REG_RDX => Some(REG_R8),
                                        _ => None,
                                    }
                                } else if is_memset {
                                    match r {
                                        REG_RCX => Some(REG_R8),
                                        _ => None,
                                    }
                                } else {
                                    match r {
                                        REG_RCX => Some(REG_RDX),
                                        REG_RDX => Some(REG_R8),
                                        REG_R8 => Some(REG_R9),
                                        _ => None,
                                    }
                                })
                            })
                            .flatten()
                            .and_then(|lr| {
                                reg_arg_nodes
                                    .iter()
                                    .find(|&&(r, _)| r == lr)
                                    .map(|&(_, ln)| ln)
                            });
                        if let Some(len_n) = paired_len_node {
                            let max_len = caller_dag
                                .eval_ground_u64(len_n)
                                .or_else(|| caller_ctx.tight_const_max_of(caller_dag, len_n));
                            if let Some(ml) = max_len.filter(|&ml| ml >= 1 && ml < sub_len) {
                                let lo_hi = (c_off as u64).saturating_add(ml);
                                let sub_hi = (c_off as u64).saturating_add(sub_len);
                                let preserves_higher_pr = caller_prs.iter().any(|pr| {
                                    pr.region_idx == info.hr
                                        && caller_dag
                                            .eval_ground_u64(pr.off_node)
                                            .is_some_and(|po| po >= lo_hi && po < sub_hi)
                                });
                                if preserves_higher_pr {
                                    sub_len = ml;
                                }
                            }
                        }
                    }
                    if is_m3
                        && allow_pub_span_trim
                        && !may_overlap_ro_sibling
                        && region_uses_overrides_exec(h_reg.kind)
                        && !h_reg.is_dma
                        && matches!(h_reg.default_class, RegionDefault::Secret)
                        && matches!(
                            ref_entry,
                            Some(RegionRefinement {
                                written: false,
                                tight_len: None,
                                ..
                            })
                        )
                    {
                        let allow_b4_merge = !post_push_ovs.iter().any(|ov| {
                            ov.region_idx == info.hr && matches!(ov.val, AbsByte::Param(_))
                        });
                        let (best_pub_span, _) = contiguous_secrecy_pub_span_from_off(
                            caller_dag,
                            caller_prs,
                            info.hr,
                            c_off,
                            upper_sub_len,
                            allow_b4_merge,
                            |off| {
                                matches!(
                                    post_push_ov_map.get(&(info.hr, off)).copied(),
                                    Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                )
                            },
                        );
                        if best_pub_span >= 1 && best_pub_span < sub_len {
                            sub_len = best_pub_span;
                        }
                    }

                    let needed_pub_offs = ref_entry.and_then(|re| re.needed_pub_offs.as_deref());
                    let ov_scan = sub_len.min(512);
                    let has_pub_or_const_ov = region_uses_overrides_exec(h_reg.kind)
                        && post_push_ovs.iter().any(|ov| {
                            ov.region_idx == info.hr
                                && ov.off >= c_off
                                && ((ov.off - c_off) as u64) < ov_scan
                                && needed_pub_offs.is_none_or(|offs| {
                                    offs.binary_search(&(ov.off - c_off)).is_ok()
                                })
                                && matches!(
                                    post_push_ov_map.get(&(info.hr, ov.off)).copied(),
                                    Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                )
                        });

                    let h_is_pub_unk = matches!(h_reg.default_class, RegionDefault::PubUnknown);
                    let sub_len_caller_n = caller_dag.const_u64(sub_len);
                    let h_keep_strided = region_uses_overrides_exec(h_reg.kind)
                        && match h_reg.default_class {
                            RegionDefault::StridedSecretRanges { stride, .. }
                            | RegionDefault::StridedPubPrefix { stride, .. } => {
                                stride > 0 && (c_off % stride) == 0
                            }
                            _ => false,
                        };
                    let h_strided_sub_pub = caller_strided_sub_is_pub(h_reg, c_off, sub_len);
                    let h_pr_pub = is_m3
                        && !may_overlap_ro_sibling
                        && !h_is_pub_unk
                        && !h_strided_sub_pub
                        && region_uses_overrides_exec(h_reg.kind)
                        && !h_reg.is_dma
                        && {
                            let off_n = caller_dag.const_u64(c_off as u64);
                            caller_pr_covers_slice(
                                caller_dag,
                                caller_ctx,
                                caller_prs,
                                info.hr,
                                off_n,
                                sub_len_caller_n,
                            )
                        };
                    let has_entry_pr_prefix = is_m3
                        && !may_overlap_ro_sibling
                        && !h_is_pub_unk
                        && !h_strided_sub_pub
                        && !h_pr_pub
                        && region_uses_overrides_exec(h_reg.kind)
                        && !h_reg.is_dma
                        && caller_pr_starts_at_slice(
                            caller_dag,
                            caller_prs,
                            info.hr,
                            Some(c_off),
                            None,
                        );
                    let c_kind = select_internal_slice_kind(
                        h_reg.kind,
                        ref_entry,
                        may_overlap_ro_sibling,
                        has_pub_or_const_ov
                            || h_is_pub_unk
                            || h_strided_sub_pub
                            || h_pr_pub
                            || h_keep_strided
                            || has_entry_pr_prefix,
                    );

                    let c_default_class = if ((matches!(c_kind, RegionKind::StackArgRo)
                        || (is_m3
                            && matches!(c_kind, RegionKind::BufferRw)
                            && (sub_len <= 3 || target_is_pub_simd)))
                        && region_uses_overrides_exec(h_reg.kind)
                        && sub_len > 0
                        && sub_len <= 4096
                        && (c_off as u64) + sub_len <= (u32::MAX as u64)
                        && (0..(sub_len as u32)).all(|k| {
                            let abs_k = c_off + k;
                            matches!(
                                post_push_ov_map.get(&(info.hr, abs_k)).copied(),
                                Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                            ) || (target_is_pub_simd && is_m3 && {
                                let abs_u64 = abs_k as u64;
                                let fast_covered = caller_prs.iter().any(|pr| {
                                    pr.region_idx == info.hr
                                        && caller_dag
                                            .eval_ground_u64(pr.off_node)
                                            .zip(caller_dag.eval_ground_u64(pr.len_node))
                                            .is_some_and(|(po, pl)| {
                                                po <= abs_u64 && abs_u64 - po < pl
                                            })
                                });
                                if fast_covered {
                                    true
                                } else {
                                    let (s_k, n_k) =
                                        (caller_ctx.steps.len(), caller_dag.nodes.len());
                                    let bo = caller_dag.const_u64(abs_u64);
                                    let bl = caller_dag.const_u64(1);
                                    let ok = caller_pr_covers_slice(
                                        caller_dag, caller_ctx, caller_prs, info.hr, bo, bl,
                                    );
                                    caller_ctx.rollback_to(caller_dag, s_k, n_k);
                                    ok
                                }
                            })
                        }))
                        || (region_uses_overrides_exec(c_kind)
                            && (region_is_pub_ro_exec(h_reg.kind)
                                || (region_uses_overrides_exec(h_reg.kind)
                                    && (h_is_pub_unk
                                        || h_strided_sub_pub
                                        || (h_pr_pub
                                            && (matches!(c_kind, RegionKind::StackArgRo)
                                                || (target_is_pub_simd
                                                    && is_m3
                                                    && matches!(c_kind, RegionKind::BufferRw))))))))
                    {
                        RegionDefault::PubUnknown
                    } else if region_uses_overrides_exec(c_kind) && h_keep_strided {
                        h_reg.default_class
                    } else {
                        RegionDefault::Secret
                    };
                    // For M2 variable-length slice regions (`tight_len == None`, no needed
                    // entry overrides, and no constant arg `65..=sub_len` depending on the
                    // exact constant size), symbolize `len_node` as a `dyn_cap_var` so callers
                    // passing different-sized stack buffers share one cached certificate!
                    let symbolize_const_len = m2_stack_top.is_some()
                        && (sub_len >= 64 || (generalize_consts && sub_len >= 4))
                        && !has_pub_or_const_ov
                        && !(matches!(c_kind, RegionKind::BufferRw) && info.hr == s_hr)
                        && (matches!(c_default_class, RegionDefault::PubUnknown)
                            || matches!(c_kind, RegionKind::SecretRo | RegionKind::PublicRo))
                        && ref_entry.is_some_and(|re| {
                            re.tight_len.is_none()
                                && re.needed_pub_offs.as_deref().is_some_and(|o| o.is_empty())
                        })
                        && (generalize_consts
                            || !all_arg_nodes.iter().any(|&(n, _)| {
                                caller_dag
                                    .eval_ground_u64(n)
                                    .is_some_and(|c| c > 64 && c <= sub_len)
                            }));
                    let (mut c_len_n, mut ptr_const_sub_len) = if symbolize_const_len {
                        let v_len = c_dag.alloc_var();
                        let vn = c_dag.var(v_len);
                        var_subst.push(sub_len_caller_n);
                        scalar_vars.push((vn, sub_len_caller_n));
                        dyn_cap_vars.push(vn);
                        if generalize_consts {
                            gen_const_vars.push(vn);
                        }
                        (vn, None)
                    } else {
                        (c_dag.const_u64(sub_len), Some(sub_len))
                    };
                    let mut eff_c_off = c_off;
                    let mut eff_exact_ptr_caller = exact_ptr_caller;
                    let mut eff_base_eq_step = base_eq_step;
                    let mut eff_sub_len_caller_n = sub_len_caller_n;
                    let mut eff_c_kind = c_kind;
                    let mut eff_c_default_class = c_default_class;
                    let mut eff_c_ptr_arg = c_ptr_n;
                    let mut widened_mixed_noovf_base = info.ptr_caller_node;
                    if is_m3
                        && region_uses_overrides_exec(c_kind)
                        && !h_reg.is_dma
                        && !matches!(c_default_class, RegionDefault::PubUnknown)
                        && !symbolize_const_len
                        && !ptr_infos
                            .iter()
                            .enumerate()
                            .any(|(pj, other)| pj != pi && other.hr == info.hr)
                    {
                        if let Some(stride) = strided_region_stride(h_reg.default_class) {
                            let rem = c_off % stride;
                            if rem > 0
                                && matches!(
                                    classify_strided_slice(h_reg.default_class, rem, sub_len),
                                    Some(StridedSliceClass::Mixed)
                                )
                            {
                                let slot_c_off = c_off - rem;
                                let slot_len = stride as u64;
                                if (slot_c_off as u64)
                                    .checked_add(slot_len)
                                    .is_some_and(|e| e <= hl_const)
                                {
                                    let slot_base_caller = if slot_c_off == 0 {
                                        h_reg.base_node
                                    } else {
                                        caller_dag.addr_offset(h_reg.base_node, slot_c_off as u64)
                                    };
                                    let (s_try, n_try) =
                                        (caller_ctx.steps.len(), caller_dag.nodes.len());
                                    let cand_ptr_caller =
                                        caller_dag.addr_offset(slot_base_caller, rem as u64);
                                    if cand_ptr_caller == info.ptr_caller_node
                                        || caller_ctx
                                            .prove_eq(
                                                caller_dag,
                                                cand_ptr_caller,
                                                info.ptr_caller_node,
                                            )
                                            .is_some()
                                    {
                                        var_subst[v_ptr_subst_idx] = slot_base_caller;
                                        eff_c_off = slot_c_off;
                                        eff_exact_ptr_caller = slot_base_caller;
                                        eff_base_eq_step = None;
                                        c_len_n = c_dag.const_u64(slot_len);
                                        ptr_const_sub_len = Some(slot_len);
                                        eff_sub_len_caller_n = caller_dag.const_u64(slot_len);
                                        eff_c_kind = select_internal_slice_kind(
                                            h_reg.kind,
                                            ref_entry,
                                            may_overlap_ro_sibling,
                                            true,
                                        );
                                        eff_c_default_class =
                                            if region_uses_overrides_exec(eff_c_kind) {
                                                h_reg.default_class
                                            } else {
                                                RegionDefault::Secret
                                            };
                                        eff_c_ptr_arg = c_dag.addr_offset(c_ptr_n, rem as u64);
                                        widened_mixed_noovf_base = slot_base_caller;
                                    } else {
                                        caller_ctx.rollback_to(caller_dag, s_try, n_try);
                                    }
                                }
                            }
                        }
                    }
                    c_preconds.push(Constraint::RegionValid {
                        base: c_ptr_n,
                        len: c_len_n,
                    });
                    if caller_ctx
                        .prove_no_overflow_add(
                            caller_dag,
                            widened_mixed_noovf_base,
                            eff_sub_len_caller_n,
                        )
                        .is_some()
                    {
                        c_preconds.push(Constraint::NoOverflowAdd {
                            a: c_ptr_n,
                            b: c_len_n,
                        });
                    }
                    c_regions.push(MemRegionSpec {
                        kind: eff_c_kind,
                        base_node: c_ptr_n,
                        len_node: c_len_n,
                        default_class: if target_uses_simd
                            && m2_stack_top.is_some()
                            && !is_m3
                            && region_is_writable_exec(eff_c_kind)
                            && !h_reg.is_dma
                            && !h_reg.is_sink
                        {
                            RegionDefault::Secret
                        } else {
                            eff_c_default_class
                        },
                        is_sink: region_is_writable_exec(eff_c_kind) && h_reg.is_sink,
                        is_dma: h_reg.is_dma,
                    });
                    region_binds.push(CalleeRegionBind {
                        caller_region_idx: info.hr,
                        const_sub_off: Some(eff_c_off),
                        sub_off_node: None,
                        sub_base_add_node: eff_exact_ptr_caller,
                        base_eq_step: eff_base_eq_step,
                        sub_end_add_node: 0,
                        end_no_ovf_step: None,
                        end_bound_step: None,
                        sub_stride_slot: None,
                    });
                    ptr_callee_nodes.push(Some((cr_idx, eff_c_ptr_arg, ptr_const_sub_len)));
                }
            } else {
                // Symbolic caller region length `h_reg.len_node` (`hl`) with constant offset `c_off`:
                // Mirror the constant-length sibling split above (`o_off > c_off`): e.g.
                // `decrypt_tls13_record` passes `&record[..5]` (`c_off = 0`) and
                // `&record[5..]` (`o_off = 5`) from a symbolic-length `BufferRw`/`StackArgRo`
                // region; clamping the earlier sub-slice to `o_off - c_off` keeps them
                // `Disjoint` without shrinking past any offset before the sibling start.
                let sibling_const_limit: Option<u64> = if region_uses_overrides_exec(h_reg.kind) {
                    ptr_infos
                        .iter()
                        .enumerate()
                        .filter_map(|(pj, other)| {
                            if pj != pi && other.hr == info.hr {
                                other
                                    .const_off
                                    .filter(|&o_off| o_off > c_off)
                                    .map(|o_off| (o_off - c_off) as u64)
                            } else {
                                None
                            }
                        })
                        .min()
                } else {
                    None
                };
                let desired_tight: Option<u64> = match (
                    ref_entry.and_then(|re| re.tight_len).filter(|&t| t > 0),
                    sibling_const_limit,
                ) {
                    (Some(t), Some(s)) => Some(t.min(s)),
                    (Some(t), None) => Some(t),
                    (None, Some(s)) => Some(s),
                    (None, None) => None,
                };
                let tight_sym_bind = desired_tight.and_then(|tight| {
                    let (s_try, n_try) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                    let tight_caller = caller_dag.const_u64(tight);
                    if c_off == 0 {
                        if let Some(bs) =
                            caller_ctx.prove_ule(caller_dag, tight_caller, h_reg.len_node)
                        {
                            Some((
                                tight_caller,
                                c_dag.const_u64(tight),
                                None,
                                0u16,
                                None,
                                Some(bs),
                                Some(tight),
                            ))
                        } else {
                            caller_ctx.rollback_to(caller_dag, s_try, n_try);
                            None
                        }
                    } else {
                        let off_cn = caller_dag.const_u64(c_off as u64);
                        let end_add =
                            caller_dag.alu_val(Width::W64, AluOp::Add, off_cn, tight_caller);
                        if let Some((nos, bs)) = caller_ctx
                            .prove_no_overflow_add(caller_dag, off_cn, tight_caller)
                            .and_then(|nos| {
                                caller_ctx
                                    .prove_ule(caller_dag, end_add, h_reg.len_node)
                                    .map(|bs| (nos, bs))
                            })
                        {
                            Some((
                                tight_caller,
                                c_dag.const_u64(tight),
                                Some(off_cn),
                                end_add,
                                Some(nos),
                                Some(bs),
                                Some(tight),
                            ))
                        } else {
                            caller_ctx.rollback_to(caller_dag, s_try, n_try);
                            None
                        }
                    }
                });
                let (
                    cl_caller,
                    c_len_n,
                    sub_off_node,
                    sub_end_add_node,
                    end_no_ovf_step,
                    end_bound_step,
                    ptr_const_sub_len,
                ) = if let Some(tb) = tight_sym_bind {
                    tb
                } else {
                    let cl_caller = if c_off == 0 {
                        h_reg.len_node
                    } else {
                        let off_cn = caller_dag.const_u64(c_off as u64);
                        caller_dag.alu_val(Width::W64, AluOp::Sub, h_reg.len_node, off_cn)
                    };
                    let c_len_n = get_or_alloc_scalar_var(
                        &mut c_dag,
                        &mut var_subst,
                        &mut scalar_vars,
                        &mut gen_const_vars,
                        caller_dag,
                        caller_ctx,
                        cl_caller,
                    );
                    let (sub_off_node, sub_end_add_node, end_no_ovf_step, end_bound_step) = if c_off
                        == 0
                    {
                        (None, 0, None, None)
                    } else {
                        let off_cn = caller_dag.const_u64(c_off as u64);
                        let end_add = caller_dag.alu_val(Width::W64, AluOp::Add, off_cn, cl_caller);
                        let nos = caller_ctx
                            .prove_no_overflow_add(caller_dag, off_cn, cl_caller)
                            .ok_or_else(|| {
                                format!("{caller_name}: sub-slice NoOverflowAdd failed")
                            })?;
                        let bs = caller_ctx
                            .prove_ule(caller_dag, end_add, h_reg.len_node)
                            .ok_or_else(|| format!("{caller_name}: sub-slice Ule failed"))?;
                        (Some(off_cn), end_add, Some(nos), Some(bs))
                    };
                    (
                        cl_caller,
                        c_len_n,
                        sub_off_node,
                        sub_end_add_node,
                        end_no_ovf_step,
                        end_bound_step,
                        None,
                    )
                };
                c_preconds.push(Constraint::RegionValid {
                    base: c_ptr_n,
                    len: c_len_n,
                });
                if caller_ctx
                    .prove_no_overflow_add(caller_dag, info.ptr_caller_node, cl_caller)
                    .is_some()
                {
                    c_preconds.push(Constraint::NoOverflowAdd {
                        a: c_ptr_n,
                        b: c_len_n,
                    });
                }
                let h_is_pub_unk = matches!(h_reg.default_class, RegionDefault::PubUnknown);
                let h_keep_strided = region_uses_overrides_exec(h_reg.kind)
                    && match h_reg.default_class {
                        RegionDefault::StridedSecretRanges { stride, .. }
                        | RegionDefault::StridedPubPrefix { stride, .. } => {
                            stride > 0 && (c_off % stride) == 0
                        }
                        _ => false,
                    };
                let h_pr_pub = is_m3
                    && !may_overlap_ro_sibling
                    && !h_is_pub_unk
                    && region_uses_overrides_exec(h_reg.kind)
                    && !h_reg.is_dma
                    && {
                        let off_n = caller_dag.const_u64(c_off as u64);
                        caller_pr_covers_slice(
                            caller_dag, caller_ctx, caller_prs, info.hr, off_n, cl_caller,
                        )
                    };
                let has_entry_pr_prefix = is_m3
                    && !may_overlap_ro_sibling
                    && !h_is_pub_unk
                    && !h_pr_pub
                    && region_uses_overrides_exec(h_reg.kind)
                    && !h_reg.is_dma
                    && caller_pr_starts_at_slice(
                        caller_dag,
                        caller_prs,
                        info.hr,
                        Some(c_off),
                        None,
                    );
                let c_kind = select_internal_slice_kind(
                    h_reg.kind,
                    ref_entry,
                    may_overlap_ro_sibling,
                    h_is_pub_unk || h_pr_pub || h_keep_strided || has_entry_pr_prefix,
                );
                let c_default_class = if region_uses_overrides_exec(c_kind)
                    && (h_is_pub_unk
                        || (h_pr_pub
                            && (matches!(c_kind, RegionKind::StackArgRo)
                                || (target_is_pub_simd
                                    && is_m3
                                    && matches!(c_kind, RegionKind::BufferRw)))))
                {
                    RegionDefault::PubUnknown
                } else if region_uses_overrides_exec(c_kind) && h_keep_strided {
                    h_reg.default_class
                } else {
                    RegionDefault::Secret
                };
                c_regions.push(MemRegionSpec {
                    kind: c_kind,
                    base_node: c_ptr_n,
                    len_node: c_len_n,
                    default_class: if target_uses_simd
                        && m2_stack_top.is_some()
                        && !is_m3
                        && region_is_writable_exec(c_kind)
                        && !h_reg.is_dma
                        && !h_reg.is_sink
                    {
                        RegionDefault::Secret
                    } else {
                        c_default_class
                    },
                    is_sink: region_is_writable_exec(c_kind) && h_reg.is_sink,
                    is_dma: h_reg.is_dma,
                });
                region_binds.push(CalleeRegionBind {
                    caller_region_idx: info.hr,
                    const_sub_off: Some(c_off),
                    sub_off_node,
                    sub_base_add_node: exact_ptr_caller,
                    base_eq_step,
                    sub_end_add_node,
                    end_no_ovf_step,
                    end_bound_step,
                    sub_stride_slot: None,
                });
                ptr_callee_nodes.push(Some((cr_idx, c_ptr_n, ptr_const_sub_len)));
            }
        } else if let Some(dyn_off) = info.dyn_off {
            // Dynamic sub-offset `h_reg.base_node + dyn_off` -> remaining length `Sub(hl, dyn_off)`!
            let v_ptr_subst_idx = var_subst.len();
            var_subst.push(info.ptr_caller_node);
            let sub_base_add = caller_dag.alu_val(Width::W64, AluOp::Add, h_reg.base_node, dyn_off);
            let base_eq_step = if info.ptr_caller_node == sub_base_add {
                None
            } else {
                Some(
                    caller_ctx
                        .prove_eq(caller_dag, info.ptr_caller_node, sub_base_add)
                        .ok_or_else(|| format!("{caller_name}: dyn ptr base eq failed"))?,
                )
            };
            let base_limit_n = if info.hr == s_hr {
                let floor_n = caller_dag.const_u64(stack_param_floor);
                if caller_ctx.prove_ule(caller_dag, dyn_off, floor_n).is_some() {
                    floor_n
                } else {
                    h_reg.len_node
                }
            } else {
                h_reg.len_node
            };
            let limit_n = clamp_dyn_sub_region_limit(
                caller_dag,
                caller_ctx,
                h_reg,
                info.hr,
                pi,
                &ptr_infos,
                dyn_off,
                base_limit_n,
            );
            let has_rem_len_arg = all_arg_nodes.iter().any(|&(an, _)| {
                matches!(
                    caller_dag.nodes.get(an as usize).copied(),
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a,
                        b,
                        cf_in: AbsFlagPub::Const(false),
                    }) if a == limit_n && b == dyn_off
                )
            });
            let same_base_gap = if region_uses_overrides_exec(h_reg.kind) {
                let mut min_gap: Option<u64> = None;
                for (pj, other) in ptr_infos.iter().enumerate() {
                    if pj != pi && other.hr == info.hr {
                        if let Some(o_dyn) = other.dyn_off {
                            if let Some(gap) =
                                same_base_dyn_const_gap(caller_dag, caller_ctx, dyn_off, o_dyn)
                            {
                                min_gap = Some(min_gap.map_or(gap, |cur| cur.min(gap)));
                            }
                        }
                    }
                }
                min_gap
            } else {
                None
            };
            let strided_len = if !has_rem_len_arg {
                caller_dag.const_of(limit_n).and_then(|lc| {
                    strided_dyn_const_sub_len(
                        caller_dag,
                        caller_ctx,
                        dyn_off,
                        lc,
                        ref_entry.and_then(|re| re.tight_len),
                    )
                })
            } else {
                None
            };
            let ite_const_len = if !has_rem_len_arg && strided_len.is_none() {
                let is_ite_ptr = matches!(
                    caller_dag.nodes.get(info.ptr_caller_node as usize),
                    Some(SymNode::Ite { .. })
                ) || matches!(
                    caller_dag.nodes.get(dyn_off as usize),
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        a: sx,
                        ..
                    }) if matches!(
                        caller_dag.nodes.get(*sx as usize),
                        Some(SymNode::Ite { .. })
                    )
                );
                if is_ite_ptr {
                    caller_dag.const_of(limit_n).and_then(|lc| {
                        let max_off = caller_ctx.tight_const_max_of(caller_dag, dyn_off)?;
                        if max_off < lc {
                            let rem = lc - max_off;
                            Some(
                                ref_entry
                                    .and_then(|re| re.tight_len)
                                    .filter(|&t| t > 0)
                                    .map_or(rem, |t| t.min(rem)),
                            )
                        } else {
                            None
                        }
                    })
                } else {
                    None
                }
            } else {
                None
            };
            let strided_len = strided_len.or(ite_const_len);
            let sub_len_opt = match (strided_len, same_base_gap) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(
                    ref_entry
                        .and_then(|re| re.tight_len)
                        .map_or(b, |t| t.min(b)),
                ),
                (None, None) => {
                    if !has_rem_len_arg {
                        ref_entry.and_then(|re| re.tight_len).filter(|&t| t > 0)
                    } else {
                        None
                    }
                }
            };
            let const_strided_bind = if let Some(sub_len) = sub_len_opt {
                let (s_try, n_try) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                let cl_const_caller = caller_dag.const_u64(sub_len);
                let sub_end_add_c =
                    caller_dag.alu_val(Width::W64, AluOp::Add, dyn_off, cl_const_caller);
                let nos_bs = caller_ctx
                    .prove_no_overflow_add(caller_dag, dyn_off, cl_const_caller)
                    .and_then(|nos_c| {
                        caller_ctx
                            .prove_ule(caller_dag, sub_end_add_c, h_reg.len_node)
                            .map(|bs_c| (nos_c, bs_c))
                    });
                if let Some((nos_c, bs_c)) = nos_bs {
                    Some((
                        cl_const_caller,
                        c_dag.const_u64(sub_len),
                        sub_end_add_c,
                        nos_c,
                        bs_c,
                    ))
                } else {
                    caller_ctx.rollback_to(caller_dag, s_try, n_try);
                    None
                }
            } else {
                None
            };
            let memcpy_dyn_bind = if const_strided_bind.is_none()
                && is_m3
                && ((target_sym == "memcpy" || target_sym.ends_with("::memcpy"))
                    || (target_sym == "memset" || target_sym.ends_with("::memset")))
                && reg_arg_nodes.iter().any(|&(r, n)| {
                    n == info.ptr_caller_node
                        && (r == REG_RCX
                            || (r == REG_RDX
                                && (target_sym == "memcpy" || target_sym.ends_with("::memcpy"))))
                }) {
                reg_arg_nodes
                    .iter()
                    .find(|&&(r, _)| r == REG_R8)
                    .and_then(|&(_, r8_n)| {
                        if caller_dag.const_of(r8_n) == Some(0) {
                            return None;
                        }
                        let (s_try, n_try) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                        let sub_end_add = caller_dag.alu_val(Width::W64, AluOp::Add, dyn_off, r8_n);
                        let nos_bs = caller_ctx
                            .prove_no_overflow_add(caller_dag, dyn_off, r8_n)
                            .and_then(|nos_m| {
                                let bs_lim =
                                    caller_ctx.prove_ule(caller_dag, sub_end_add, limit_n)?;
                                let bs_m = if limit_n == h_reg.len_node {
                                    bs_lim
                                } else {
                                    caller_ctx.prove_ule(caller_dag, sub_end_add, h_reg.len_node)?
                                };
                                Some((nos_m, bs_m))
                            });
                        if let Some((nos_m, bs_m)) = nos_bs {
                            let c_len_n = if let Some(cv) = caller_dag.const_of(r8_n) {
                                c_dag.const_u64(cv)
                            } else {
                                get_or_alloc_scalar_var(
                                    &mut c_dag,
                                    &mut var_subst,
                                    &mut scalar_vars,
                                    &mut gen_const_vars,
                                    caller_dag,
                                    caller_ctx,
                                    r8_n,
                                )
                            };
                            Some((r8_n, c_len_n, sub_end_add, nos_m, bs_m))
                        } else {
                            caller_ctx.rollback_to(caller_dag, s_try, n_try);
                            None
                        }
                    })
            } else {
                None
            };
            let (mut cl_caller, mut c_len_n, mut sub_end_add, mut nos, mut bs) = if let Some(b) =
                const_strided_bind.or(memcpy_dyn_bind)
            {
                b
            } else {
                let cl_caller = caller_dag.alu_val(Width::W64, AluOp::Sub, limit_n, dyn_off);
                let prev_sv_len = scalar_vars.len();
                let c_len_n = get_or_alloc_scalar_var(
                    &mut c_dag,
                    &mut var_subst,
                    &mut scalar_vars,
                    &mut gen_const_vars,
                    caller_dag,
                    caller_ctx,
                    cl_caller,
                );
                if scalar_vars.len() > prev_sv_len {
                    dyn_cap_vars.push(c_len_n);
                }
                let sub_end_add = caller_dag.alu_val(Width::W64, AluOp::Add, dyn_off, cl_caller);
                if limit_n != h_reg.len_node {
                    let _ = caller_ctx.prove_eq(caller_dag, sub_end_add, limit_n);
                }
                let _ = caller_ctx.prove_ule(caller_dag, dyn_off, limit_n);
                let nos = caller_ctx
                    .prove_no_overflow_add(caller_dag, dyn_off, cl_caller)
                    .ok_or_else(|| format!("{caller_name}: dyn sub-slice NoOverflowAdd failed"))?;
                let bs = caller_ctx
                    .prove_ule(caller_dag, sub_end_add, h_reg.len_node)
                    .ok_or_else(|| format!("{caller_name}: dyn sub-slice Ule failed"))?;
                (cl_caller, c_len_n, sub_end_add, nos, bs)
            };
            let h_is_pub_unk = matches!(h_reg.default_class, RegionDefault::PubUnknown);
            let h_pr_pub = is_m3
                && !may_overlap_ro_sibling
                && !h_is_pub_unk
                && region_uses_overrides_exec(h_reg.kind)
                && !h_reg.is_dma
                && caller_pr_covers_slice(
                    caller_dag, caller_ctx, caller_prs, info.hr, dyn_off, cl_caller,
                );
            let has_entry_pr_prefix = is_m3
                && !may_overlap_ro_sibling
                && !h_is_pub_unk
                && !h_pr_pub
                && region_uses_overrides_exec(h_reg.kind)
                && !h_reg.is_dma
                && caller_pr_starts_at_slice(caller_dag, caller_prs, info.hr, None, Some(dyn_off));
            let mut eff_const_sub_off: Option<u32> = None;
            let mut eff_const_sub_len: Option<u64> = None;
            let mut eff_sub_off = dyn_off;
            let mut eff_sub_base_add = sub_base_add;
            let mut eff_base_eq_step = base_eq_step;
            let mut eff_ptr_noovf_base = info.ptr_caller_node;
            let mut eff_sub_stride_slot: Option<MemStrideSlotCert> = None;
            let mut eff_c_kind = select_internal_slice_kind(
                h_reg.kind,
                ref_entry,
                may_overlap_ro_sibling,
                h_is_pub_unk || h_pr_pub || has_entry_pr_prefix,
            );
            let mut eff_c_default_class = if region_uses_overrides_exec(eff_c_kind)
                && (h_is_pub_unk
                    || (h_pr_pub
                        && (matches!(eff_c_kind, RegionKind::StackArgRo)
                            || (target_is_pub_simd
                                && is_m3
                                && matches!(eff_c_kind, RegionKind::BufferRw)))))
            {
                RegionDefault::PubUnknown
            } else {
                RegionDefault::Secret
            };
            let mut eff_c_ptr_arg = c_ptr_n;

            if is_m3
                && !may_overlap_ro_sibling
                && !h_is_pub_unk
                && region_uses_overrides_exec(h_reg.kind)
                && !h_reg.is_dma
            {
                let mut used_str = false;
                if let Some(stride) = strided_region_stride(h_reg.default_class) {
                    if stride > 1 {
                        let (s_str, n_str) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                        if let Some(ss) =
                            caller_ctx.try_infer_mem_stride_slot(caller_dag, h_reg, dyn_off, 1)
                        {
                            let const_cl_opt = c_dag.const_of(c_len_n);
                            if ss.field_off == 0 && (ss.start_off % stride) == 0 {
                                if let Some(cl) = const_cl_opt {
                                    if cl > 0
                                        && cl <= (stride as u64)
                                        && check_stride_slot_at_off_node(
                                            &caller_dag.nodes,
                                            caller_dag.num_vars,
                                            &caller_ctx.steps,
                                            dyn_off,
                                            cl,
                                            ss,
                                        )
                                    {
                                        eff_c_kind = select_internal_slice_kind(
                                            h_reg.kind,
                                            ref_entry,
                                            may_overlap_ro_sibling,
                                            true,
                                        );
                                        eff_c_default_class =
                                            if region_uses_overrides_exec(eff_c_kind) {
                                                h_reg.default_class
                                            } else {
                                                RegionDefault::Secret
                                            };
                                        eff_sub_stride_slot = Some(ss);
                                        used_str = true;
                                    }
                                }
                            } else if ss.field_off > 0 && (ss.start_off % stride) == 0 {
                                let direct_cls = const_cl_opt.and_then(|cl| {
                                    (cl > 0
                                        && (ss.field_off as u64) + cl <= (stride as u64)
                                        && check_stride_slot_at_off_node(
                                            &caller_dag.nodes,
                                            caller_dag.num_vars,
                                            &caller_ctx.steps,
                                            dyn_off,
                                            cl,
                                            ss,
                                        ))
                                    .then(|| {
                                        classify_strided_slice(
                                            h_reg.default_class,
                                            ss.field_off,
                                            cl,
                                        )
                                    })
                                    .flatten()
                                });
                                match direct_cls {
                                    Some(StridedSliceClass::WhollyPublic) => {
                                        eff_c_kind = select_internal_slice_kind(
                                            h_reg.kind,
                                            ref_entry,
                                            may_overlap_ro_sibling,
                                            true,
                                        );
                                        eff_c_default_class =
                                            if region_uses_overrides_exec(eff_c_kind) {
                                                RegionDefault::PubUnknown
                                            } else {
                                                RegionDefault::Secret
                                            };
                                        eff_sub_stride_slot = Some(ss);
                                        used_str = true;
                                    }
                                    Some(StridedSliceClass::WhollyOneSecret) => {
                                        eff_c_default_class = RegionDefault::Secret;
                                        eff_sub_stride_slot = Some(ss);
                                        used_str = true;
                                    }
                                    Some(StridedSliceClass::Mixed) => {
                                        let no_sibling = !ptr_infos
                                            .iter()
                                            .enumerate()
                                            .any(|(pj, other)| pj != pi && other.hr == info.hr);
                                        if no_sibling {
                                            let slot_off = if ss.start_off == 0 {
                                                ss.mul_node
                                            } else {
                                                let start_cn =
                                                    caller_dag.const_u64(ss.start_off as u64);
                                                caller_dag.alu_val(
                                                    Width::W64,
                                                    AluOp::Add,
                                                    ss.mul_node,
                                                    start_cn,
                                                )
                                            };
                                            let ss_zero = MemStrideSlotCert { field_off: 0, ..ss };
                                            if check_stride_slot_at_off_node(
                                                &caller_dag.nodes,
                                                caller_dag.num_vars,
                                                &caller_ctx.steps,
                                                slot_off,
                                                stride as u64,
                                                ss_zero,
                                            ) {
                                                let slot_base_add = caller_dag.alu_val(
                                                    Width::W64,
                                                    AluOp::Add,
                                                    h_reg.base_node,
                                                    slot_off,
                                                );
                                                let slot_len_caller =
                                                    caller_dag.const_u64(stride as u64);
                                                let slot_end_add = caller_dag.alu_val(
                                                    Width::W64,
                                                    AluOp::Add,
                                                    slot_off,
                                                    slot_len_caller,
                                                );
                                                let cand_ptr = caller_dag.addr_offset(
                                                    slot_base_add,
                                                    ss.field_off as u64,
                                                );
                                                if let (Some(sn), Some(sb)) = (
                                                    caller_ctx.prove_no_overflow_add(
                                                        caller_dag,
                                                        slot_off,
                                                        slot_len_caller,
                                                    ),
                                                    caller_ctx.prove_ule(
                                                        caller_dag,
                                                        slot_end_add,
                                                        h_reg.len_node,
                                                    ),
                                                ) {
                                                    if cand_ptr == info.ptr_caller_node
                                                        || caller_ctx
                                                            .prove_eq(
                                                                caller_dag,
                                                                cand_ptr,
                                                                info.ptr_caller_node,
                                                            )
                                                            .is_some()
                                                    {
                                                        var_subst[v_ptr_subst_idx] = slot_base_add;
                                                        cl_caller = slot_len_caller;
                                                        c_len_n = c_dag.const_u64(stride as u64);
                                                        sub_end_add = slot_end_add;
                                                        nos = sn;
                                                        bs = sb;
                                                        eff_sub_off = slot_off;
                                                        eff_sub_base_add = slot_base_add;
                                                        eff_base_eq_step = None;
                                                        eff_ptr_noovf_base = slot_base_add;
                                                        eff_c_kind = select_internal_slice_kind(
                                                            h_reg.kind,
                                                            ref_entry,
                                                            may_overlap_ro_sibling,
                                                            true,
                                                        );
                                                        eff_c_default_class =
                                                            if region_uses_overrides_exec(
                                                                eff_c_kind,
                                                            ) {
                                                                h_reg.default_class
                                                            } else {
                                                                RegionDefault::Secret
                                                            };
                                                        eff_sub_stride_slot = Some(ss_zero);
                                                        eff_c_ptr_arg = c_dag.addr_offset(
                                                            c_ptr_n,
                                                            ss.field_off as u64,
                                                        );
                                                        used_str = true;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if !used_str {
                                caller_ctx.rollback_to(caller_dag, s_str, n_str);
                            }
                        } else {
                            caller_ctx.rollback_to(caller_dag, s_str, n_str);
                        }
                    }
                }
                if !used_str {
                    if let RegionDefault::StridedSecretRanges {
                        stride,
                        num_ranges,
                        ranges,
                    } = h_reg.default_class
                    {
                        if let Some(h_len) = caller_dag.const_of(h_reg.len_node) {
                            if stride > 1 && h_len == (stride as u64) {
                                let (dyn_idx, win_lo) = match caller_dag.as_base_plus_disp(dyn_off)
                                {
                                    (idx, d) if d > 0 => (idx, d),
                                    _ => match caller_dag.nodes.get(dyn_off as usize).copied() {
                                        Some(SymNode::AluVal {
                                            bin_op: AluOp::Sub,
                                            w: Width::W64,
                                            a: sx,
                                            b: sy,
                                            cf_in: AbsFlagPub::Const(false),
                                        }) => {
                                            let (sa, sd) = caller_dag.as_base_plus_disp(sx);
                                            if sd > 0 && sd < h_len {
                                                (
                                                    caller_dag.alu_val(
                                                        Width::W64,
                                                        AluOp::Sub,
                                                        sa,
                                                        sy,
                                                    ),
                                                    sd,
                                                )
                                            } else {
                                                (dyn_off, 0)
                                            }
                                        }
                                        _ => (dyn_off, 0),
                                    },
                                };
                                let no_bad_sibling =
                                    !ptr_infos.iter().enumerate().any(|(pj, other)| {
                                        pj != pi
                                            && other.hr == info.hr
                                            && other
                                                .const_off
                                                .is_none_or(|oo| (oo as u64) <= win_lo)
                                    });
                                if win_lo < h_len
                                    && no_bad_sibling
                                    && (win_lo == 0 || dyn_idx != dyn_off)
                                {
                                    let mut win_hi = h_len;
                                    let rng_arr = [
                                        ranges.r0, ranges.r1, ranges.r2, ranges.r3, ranges.r4,
                                        ranges.r5, ranges.r6, ranges.r7,
                                    ];
                                    let n_rng = (num_ranges as usize).min(rng_arr.len());
                                    let mut win_is_secret = false;
                                    for rng in &rng_arr[..n_rng] {
                                        let rs = rng.start as u64;
                                        let re = rng.end as u64;
                                        if rs <= win_lo && win_lo < re {
                                            win_hi = re;
                                            win_is_secret = true;
                                            break;
                                        }
                                        if rs > win_lo {
                                            win_hi = win_hi.min(rs);
                                        }
                                    }
                                    for (pj, other) in ptr_infos.iter().enumerate() {
                                        if pj != pi && other.hr == info.hr {
                                            if let Some(oo) = other.const_off {
                                                if (oo as u64) > win_lo {
                                                    win_hi = win_hi.min(oo as u64);
                                                }
                                            }
                                        }
                                    }
                                    let win_ok = win_hi > win_lo
                                        && if win_is_secret {
                                            check_range_inside_one_secret_range(
                                                num_ranges, ranges, win_lo, win_hi,
                                            )
                                        } else {
                                            caller_strided_sub_is_pub(
                                                h_reg,
                                                win_lo as u32,
                                                win_hi - win_lo,
                                            )
                                        };
                                    if win_ok {
                                        let (s_w, n_w) =
                                            (caller_ctx.steps.len(), caller_dag.nodes.len());
                                        let win_len = win_hi - win_lo;
                                        let win_len_n = caller_dag.const_u64(win_len);
                                        let win_base_add = if win_lo == 0 {
                                            h_reg.base_node
                                        } else {
                                            caller_dag.addr_offset(h_reg.base_node, win_lo)
                                        };
                                        let cand_ptr = caller_dag.alu_val(
                                            Width::W64,
                                            AluOp::Add,
                                            win_base_add,
                                            dyn_idx,
                                        );
                                        let geom_ok = (cand_ptr == info.ptr_caller_node
                                            || caller_ctx
                                                .prove_eq(
                                                    caller_dag,
                                                    cand_ptr,
                                                    info.ptr_caller_node,
                                                )
                                                .is_some())
                                            && caller_ctx
                                                .prove_ule_depth(caller_dag, dyn_idx, win_len_n, 3)
                                                .is_some()
                                            && caller_ctx
                                                .prove_no_overflow_add(
                                                    caller_dag,
                                                    win_base_add,
                                                    win_len_n,
                                                )
                                                .is_some();
                                        if geom_ok {
                                            let c_idx_v = get_or_alloc_scalar_var(
                                                &mut c_dag,
                                                &mut var_subst,
                                                &mut scalar_vars,
                                                &mut gen_const_vars,
                                                caller_dag,
                                                caller_ctx,
                                                dyn_idx,
                                            );
                                            var_subst[v_ptr_subst_idx] = win_base_add;
                                            cl_caller = win_len_n;
                                            c_len_n = c_dag.const_u64(win_len);
                                            eff_const_sub_off = Some(win_lo as u32);
                                            eff_const_sub_len = Some(win_len);
                                            eff_sub_base_add = win_base_add;
                                            eff_base_eq_step = None;
                                            eff_ptr_noovf_base = win_base_add;
                                            eff_c_kind = select_internal_slice_kind(
                                                h_reg.kind,
                                                ref_entry,
                                                may_overlap_ro_sibling,
                                                !win_is_secret,
                                            );
                                            eff_c_default_class = if !win_is_secret
                                                && region_uses_overrides_exec(eff_c_kind)
                                            {
                                                RegionDefault::PubUnknown
                                            } else {
                                                RegionDefault::Secret
                                            };
                                            eff_sub_stride_slot = None;
                                            eff_c_ptr_arg = c_dag.alu_val(
                                                Width::W64,
                                                AluOp::Add,
                                                c_ptr_n,
                                                c_idx_v,
                                            );
                                            let u_idx = Constraint::Ule {
                                                a: c_idx_v,
                                                b: c_len_n,
                                            };
                                            if !c_preconds.contains(&u_idx) {
                                                c_preconds.push(u_idx);
                                            }
                                            if let Some(ln) = stack_qword_args
                                                .iter()
                                                .find(|&&(_, sz, n)| {
                                                    sz == 8 && n == info.ptr_caller_node
                                                })
                                                .and_then(|&(off, _, _)| {
                                                    stack_qword_args
                                                        .iter()
                                                        .find(|&&(off2, sz2, _)| {
                                                            off2 == off + 8 && sz2 == 8
                                                        })
                                                        .map(|&(_, _, ln)| ln)
                                                })
                                                .or_else(|| {
                                                    let is_mem_op = target_sym == "memcpy"
                                                        || target_sym.ends_with("::memcpy")
                                                        || target_sym == "memset"
                                                        || target_sym.ends_with("::memset");
                                                    if is_mem_op
                                                        && reg_arg_nodes.iter().any(|&(r, n)| {
                                                            r == REG_RCX
                                                                && n == info.ptr_caller_node
                                                        })
                                                    {
                                                        reg_arg_nodes
                                                            .iter()
                                                            .find(|&&(r, _)| r == REG_R8)
                                                            .map(|&(_, ln)| ln)
                                                    } else {
                                                        None
                                                    }
                                                })
                                            {
                                                let (s_p, n_p) = (
                                                    caller_ctx.steps.len(),
                                                    caller_dag.nodes.len(),
                                                );
                                                let sum_caller = caller_dag.alu_val(
                                                    Width::W64,
                                                    AluOp::Add,
                                                    dyn_idx,
                                                    ln,
                                                );
                                                if caller_ctx
                                                    .prove_no_overflow_add(caller_dag, dyn_idx, ln)
                                                    .is_some()
                                                    && caller_ctx
                                                        .prove_ule_depth(
                                                            caller_dag, sum_caller, win_len_n, 3,
                                                        )
                                                        .is_some()
                                                {
                                                    let c_plen = get_or_alloc_scalar_var(
                                                        &mut c_dag,
                                                        &mut var_subst,
                                                        &mut scalar_vars,
                                                        &mut gen_const_vars,
                                                        caller_dag,
                                                        caller_ctx,
                                                        ln,
                                                    );
                                                    let p_novf = Constraint::NoOverflowAdd {
                                                        a: c_idx_v,
                                                        b: c_plen,
                                                    };
                                                    if !c_preconds.contains(&p_novf) {
                                                        c_preconds.push(p_novf);
                                                    }
                                                    let c_sum = c_dag.alu_val(
                                                        Width::W64,
                                                        AluOp::Add,
                                                        c_idx_v,
                                                        c_plen,
                                                    );
                                                    let p_ule = Constraint::Ule {
                                                        a: c_sum,
                                                        b: c_len_n,
                                                    };
                                                    if !c_preconds.contains(&p_ule) {
                                                        c_preconds.push(p_ule);
                                                    }
                                                } else {
                                                    caller_ctx.rollback_to(caller_dag, s_p, n_p);
                                                }
                                            }
                                        } else {
                                            caller_ctx.rollback_to(caller_dag, s_w, n_w);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            c_preconds.push(Constraint::RegionValid {
                base: c_ptr_n,
                len: c_len_n,
            });
            let has_ptr_no_ovf = caller_ctx
                .prove_no_overflow_add(caller_dag, eff_sub_base_add, cl_caller)
                .and_then(|s_sub| {
                    if eff_sub_base_add == eff_ptr_noovf_base {
                        Some(s_sub)
                    } else {
                        let eq_ba =
                            eff_base_eq_step.and_then(|s| caller_ctx.emit_eq_sym(caller_dag, s))?;
                        caller_ctx.try_emit(
                            caller_dag,
                            Constraint::NoOverflowAdd {
                                a: eff_ptr_noovf_base,
                                b: cl_caller,
                            },
                            ProofRule::SubstConstraint {
                                c_idx: s_sub,
                                eq_idx: eq_ba,
                            },
                        )
                    }
                })
                .or_else(|| {
                    caller_ctx.prove_no_overflow_add(caller_dag, eff_ptr_noovf_base, cl_caller)
                })
                .is_some();
            if has_ptr_no_ovf {
                c_preconds.push(Constraint::NoOverflowAdd {
                    a: c_ptr_n,
                    b: c_len_n,
                });
            }
            c_regions.push(MemRegionSpec {
                kind: eff_c_kind,
                base_node: c_ptr_n,
                len_node: c_len_n,
                default_class: if target_uses_simd
                    && m2_stack_top.is_some()
                    && !is_m3
                    && region_is_writable_exec(eff_c_kind)
                    && !h_reg.is_dma
                    && !h_reg.is_sink
                {
                    RegionDefault::Secret
                } else {
                    eff_c_default_class
                },
                is_sink: region_is_writable_exec(eff_c_kind) && h_reg.is_sink,
                is_dma: h_reg.is_dma,
            });
            if eff_const_sub_off.is_some() {
                region_binds.push(CalleeRegionBind {
                    caller_region_idx: info.hr,
                    const_sub_off: eff_const_sub_off,
                    sub_off_node: None,
                    sub_base_add_node: eff_sub_base_add,
                    base_eq_step: eff_base_eq_step,
                    sub_end_add_node: 0,
                    end_no_ovf_step: None,
                    end_bound_step: None,
                    sub_stride_slot: None,
                });
            } else {
                region_binds.push(CalleeRegionBind {
                    caller_region_idx: info.hr,
                    const_sub_off: None,
                    sub_off_node: Some(eff_sub_off),
                    sub_base_add_node: eff_sub_base_add,
                    base_eq_step: eff_base_eq_step,
                    sub_end_add_node: sub_end_add,
                    end_no_ovf_step: Some(nos),
                    end_bound_step: Some(bs),
                    sub_stride_slot: eff_sub_stride_slot,
                });
            }
            ptr_callee_nodes.push(Some((cr_idx, eff_c_ptr_arg, eff_const_sub_len)));
        }
    }

    // Pairwise `Disjoint` preconditions in `c_preconds` between non-stack callee regions
    // (and against stack `v_sb .. v_sb + total_c_stack`).
    let stack_span_reg = MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node: c_sb_node,
        len_node: total_c_stack_n,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    };
    for i in first_dyn_cr..c_regions.len() {
        let ri = c_regions[i];
        let ri_hr = region_binds[i].caller_region_idx;
        for (s_off, &sr) in c_regions[3..first_dyn_cr].iter().enumerate() {
            let s_idx = 3 + s_off;
            let sr_hr = region_binds[s_idx].caller_region_idx;
            let emit_disj =
                !uws_x86_ct::symbolic::domain::regions_may_overlap_exec(sr.kind, ri.kind)
                    || (sr_hr != ri_hr && {
                        let s_save = caller_ctx.steps.len();
                        let n_save = caller_dag.nodes.len();
                        let h_sr = caller_regions[sr_hr as usize];
                        let h_ri = caller_regions[ri_hr as usize];
                        let ok = caller_ctx
                            .prove_disjoint(
                                caller_dag,
                                h_sr.base_node,
                                h_sr.len_node,
                                h_ri.base_node,
                                h_ri.len_node,
                            )
                            .is_some();
                        if !ok {
                            caller_ctx.rollback_to(caller_dag, s_save, n_save);
                        }
                        ok
                    });
            if emit_disj {
                c_preconds.push(Constraint::Disjoint {
                    b1: sr.base_node,
                    l1: sr.len_node,
                    b2: ri.base_node,
                    l2: ri.len_node,
                });
            }
        }
        c_preconds.push(Constraint::Disjoint {
            b1: stack_span_reg.base_node,
            l1: stack_span_reg.len_node,
            b2: ri.base_node,
            l2: ri.len_node,
        });
        for j in (i + 1)..c_regions.len() {
            let rj = c_regions[j];
            if uws_x86_ct::symbolic::domain::regions_may_overlap_exec(ri.kind, rj.kind) {
                continue;
            }
            if region_binds[i].caller_region_idx != region_binds[j].caller_region_idx
                || region_binds[i].const_sub_off != region_binds[j].const_sub_off
                || region_binds[i].sub_off_node != region_binds[j].sub_off_node
            {
                c_preconds.push(Constraint::Disjoint {
                    b1: ri.base_node,
                    l1: ri.len_node,
                    b2: rj.base_node,
                    l2: rj.len_node,
                });
            }
        }
    }

    // Populate `c_entry_regs` (using `AbsByte::Param(slot)` for all non-argument registers!)
    // and `c_entry_overrides` (for `StackArgRo` arguments + any public/const overrides in sub-buffers!).
    let _ = is_probestack;
    let use_m2_vcs =
        matches!(stack_default_class, RegionDefault::PubUnknown) || m2_stack_top.is_some() || is_m3;
    let mut c_entry_regs = [AbsByte::Secret; 128];
    if !use_m2_vcs {
        for slot in 0u8..128u8 {
            c_entry_regs[slot as usize] = AbsByte::Param(slot);
        }
    }
    write_reg_local(
        &mut c_entry_regs,
        REG_RSP,
        Width::W64,
        true,
        abs_word_from_node(c_rsp_node),
    );

    let mut folded_sub_map: Vec<(u16, u16)> = Vec::new();
    for &(fn_n, hr, d_off) in folded_ro_subslices {
        let Some(pos) = ptr_infos
            .iter()
            .position(|p| p.hr == hr && p.const_off == Some(0) && p.dyn_off.is_none())
        else {
            continue;
        };
        let Some((parent_cr, c_parent_base, _)) = ptr_callee_nodes.get(pos).and_then(|o| *o) else {
            continue;
        };
        let c_d = get_or_alloc_scalar_var(
            &mut c_dag,
            &mut var_subst,
            &mut scalar_vars,
            &mut gen_const_vars,
            caller_dag,
            caller_ctx,
            d_off,
        );
        let c_sub_ptr = if matches!(
            caller_dag.nodes.get(fn_n as usize),
            Some(SymNode::AddrVal {
                scale: 1,
                disp: 0,
                mask: u64::MAX,
                ..
            })
        ) {
            c_dag.addr_val(Some(c_parent_base), Some(c_d), 1, 0, u64::MAX)
        } else {
            c_dag.alu_val(Width::W64, AluOp::Add, c_parent_base, c_d)
        };
        let c_parent_len = c_regions[parent_cr as usize].len_node;
        for cnd in [
            Constraint::NoOverflowAdd {
                a: c_parent_base,
                b: c_d,
            },
            Constraint::Ule {
                a: c_d,
                b: c_parent_len,
            },
        ] {
            if !c_preconds.contains(&cnd) {
                c_preconds.push(cnd);
            }
        }
        let h_len = caller_regions[hr as usize].len_node;
        let scalar_arg_cands = reg_arg_nodes.iter().map(|&(_, ln)| ln).chain(
            stack_qword_args
                .iter()
                .filter(|&&(_, nb, _)| nb == 8)
                .map(|&(_, _, ln)| ln),
        );
        for ln in scalar_arg_cands {
            if ln == fn_n || ln == d_off {
                continue;
            }
            let is_sub_match = matches!(
                caller_dag.nodes.get(ln as usize),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: sub_a,
                    b: sub_b,
                    cf_in: AbsFlagPub::Const(false),
                }) if *sub_a == h_len && *sub_b == d_off
            );
            let fits_parent = if is_sub_match {
                true
            } else {
                let (s_ln, n_ln) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                let end_ln = caller_dag.alu_val(Width::W64, AluOp::Add, d_off, ln);
                let ok = caller_ctx
                    .prove_no_overflow_add(caller_dag, d_off, ln)
                    .is_some()
                    && caller_ctx.prove_ule(caller_dag, end_ln, h_len).is_some();
                if !ok {
                    caller_ctx.rollback_to(caller_dag, s_ln, n_ln);
                }
                ok
            };
            if fits_parent {
                let c_ln = get_or_alloc_scalar_var(
                    &mut c_dag,
                    &mut var_subst,
                    &mut scalar_vars,
                    &mut gen_const_vars,
                    caller_dag,
                    caller_ctx,
                    ln,
                );
                let c_end = c_dag.alu_val(Width::W64, AluOp::Add, c_d, c_ln);
                for cnd in [
                    Constraint::NoOverflowAdd { a: c_d, b: c_ln },
                    Constraint::Ule {
                        a: c_end,
                        b: c_parent_len,
                    },
                ] {
                    if !c_preconds.contains(&cnd) {
                        c_preconds.push(cnd);
                    }
                }
            }
        }
        folded_sub_map.push((fn_n, c_sub_ptr));
    }

    let mut mapped_cache: Vec<(u16, u16)> = Vec::new();
    let mut map_arg_to_callee = |c_dag: &mut SymDag,
                                 var_subst: &mut Vec<u16>,
                                 scalar_vars: &mut Vec<(u16, u16)>,
                                 dyn_cap_vars: &mut Vec<u16>,
                                 gen_const_vars: &mut Vec<u16>,
                                 allow_const_dedup: bool,
                                 caller_dag: &mut SymDag,
                                 caller_ctx: &mut ProofCtx,
                                 n: u16|
     -> u16 {
        let skip_dedup =
            generalize_consts && !allow_const_dedup && caller_dag.eval_ground_u64(n).is_some();
        if !skip_dedup {
            if let Some(&(_, cached)) = mapped_cache.iter().find(|&&(k, _)| k == n) {
                dyn_cap_vars.retain(|&v| v != cached);
                return cached;
            }
        }
        let res = if let Some(&(_, c_sub_ptr)) = folded_sub_map.iter().find(|&&(k, _)| k == n) {
            c_sub_ptr
        } else if let Some(pos) = ptr_infos.iter().position(|p| {
            p.ptr_caller_node == n
                || caller_ctx
                    .prove_eq(caller_dag, p.ptr_caller_node, n)
                    .is_some()
        }) {
            if let Some(Some(&(_cr, c_ptr_n, _))) = ptr_callee_nodes.get(pos).map(|o| o.as_ref()) {
                c_ptr_n
            } else {
                get_or_alloc_scalar_var(
                    c_dag,
                    var_subst,
                    scalar_vars,
                    gen_const_vars,
                    caller_dag,
                    caller_ctx,
                    n,
                )
            }
        } else {
            get_or_alloc_scalar_var(
                c_dag,
                var_subst,
                scalar_vars,
                gen_const_vars,
                caller_dag,
                caller_ctx,
                n,
            )
        };
        dyn_cap_vars.retain(|&v| v != res);
        if !skip_dedup {
            mapped_cache.push((n, res));
        }
        res
    };

    for &(r, n) in reg_arg_nodes {
        let rbase = (r as usize) * 8;
        let zext_sub = match post_push_core.regs[rbase] {
            AbsByte::PubExpr {
                node: nk,
                byte_idx: 0,
            } if nk != n => [1usize, 2, 4].into_iter().find_map(|wb| {
                if (1..wb).all(|k| {
                    post_push_core.regs[rbase + k]
                        == AbsByte::PubExpr {
                            node: nk,
                            byte_idx: k as u8,
                        }
                }) && (wb..8).all(|k| post_push_core.regs[rbase + k] == AbsByte::Const(0))
                {
                    Some((wb, nk))
                } else {
                    None
                }
            }),
            _ => None,
        };
        if let Some((wb, _nk)) = zext_sub {
            let cn = map_arg_to_callee(
                &mut c_dag,
                &mut var_subst,
                &mut scalar_vars,
                &mut dyn_cap_vars,
                &mut gen_const_vars,
                false,
                caller_dag,
                caller_ctx,
                n,
            );
            for k in 0..wb {
                c_entry_regs[rbase + k] = AbsByte::PubExpr {
                    node: cn,
                    byte_idx: k as u8,
                };
            }
            for k in wb..8 {
                c_entry_regs[rbase + k] = AbsByte::Const(0);
            }
        } else {
            let cn = map_arg_to_callee(
                &mut c_dag,
                &mut var_subst,
                &mut scalar_vars,
                &mut dyn_cap_vars,
                &mut gen_const_vars,
                false,
                caller_dag,
                caller_ctx,
                n,
            );
            write_reg_local(
                &mut c_entry_regs,
                r,
                Width::W64,
                true,
                abs_word_from_node(cn),
            );
        }
    }
    for &(r, wb, n) in sub_reg_arg_nodes {
        let rbase = (r as usize) * 8;
        let cn = get_or_alloc_scalar_var(
            &mut c_dag,
            &mut var_subst,
            &mut scalar_vars,
            &mut gen_const_vars,
            caller_dag,
            caller_ctx,
            n,
        );
        for k in 0..wb {
            c_entry_regs[rbase + k] = AbsByte::PubExpr {
                node: cn,
                byte_idx: k as u8,
            };
        }
    }

    if use_m2_vcs {
        let preserved_regs: &[u8] = if is_chkstk {
            &[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
        } else {
            &[3, 5, 6, 7, 12, 13, 14, 15]
        };
        for &r in preserved_regs {
            if reg_arg_nodes.iter().any(|&(ar, _)| ar == r) {
                continue;
            }
            if !live_in_regs[r as usize] {
                let base = (r as usize) * 8;
                for k in 0..8 {
                    c_entry_regs[base + k] = AbsByte::Param((base + k) as u8);
                }
                continue;
            }
            if !is_chkstk && (vcs_mask & (1u16 << r)) == 0 {
                let base = (r as usize) * 8;
                if is_m3 {
                    let bytes = &post_push_core.regs[base..base + 8];
                    for wb in [4usize, 2, 1] {
                        if let AbsByte::PubExpr {
                            node: n_lo,
                            byte_idx: 0,
                        } = bytes[0]
                        {
                            if (1..wb).all(|k| {
                                bytes[k]
                                    == AbsByte::PubExpr {
                                        node: n_lo,
                                        byte_idx: k as u8,
                                    }
                            }) {
                                let v_lo = c_dag.alloc_var();
                                let vn_lo = c_dag.var(v_lo);
                                var_subst.push(n_lo);
                                for k in 0..wb {
                                    c_entry_regs[base + k] = AbsByte::PubExpr {
                                        node: vn_lo,
                                        byte_idx: k as u8,
                                    };
                                }
                                break;
                            }
                        } else if bytes[..wb].iter().all(|b| matches!(b, AbsByte::Const(_))) {
                            c_entry_regs[base..(wb + base)].copy_from_slice(&bytes[..wb]);
                            break;
                        }
                    }
                }
                continue;
            }
            let base = (r as usize) * 8;
            if let Some((wb, lo_rn, hi_rn)) =
                split_mixed_pub_word(caller_dag, &post_push_core.regs[base..base + 8])
            {
                let v_lo = c_dag.alloc_var();
                let vn_lo = c_dag.var(v_lo);
                var_subst.push(lo_rn);
                let v_hi = c_dag.alloc_var();
                let vn_hi = c_dag.var(v_hi);
                var_subst.push(hi_rn);
                for k in 0..wb {
                    c_entry_regs[base + k] = AbsByte::PubExpr {
                        node: vn_lo,
                        byte_idx: k as u8,
                    };
                }
                for k in wb..8 {
                    c_entry_regs[base + k] = AbsByte::PubExpr {
                        node: vn_hi,
                        byte_idx: k as u8,
                    };
                }
            } else if let Some(caller_rn) = raw_word_node_w64(caller_dag, &post_push_core.regs, r) {
                let v_cs = c_dag.alloc_var();
                let vn = c_dag.var(v_cs);
                var_subst.push(caller_rn);
                write_reg_local(
                    &mut c_entry_regs,
                    r,
                    Width::W64,
                    true,
                    abs_word_from_node(vn),
                );
            }
        }
    }

    // Map any caller `RegionValInv`s whose owner (and target, for `PtrInRegion`) are bound
    // at offset 0, a shifted stride-aligned `const_sub_off`, or a matching `sub_stride_slot`.

    Ok(CalleeSpecRegions {
        c_dag,
        var_subst,
        c_ret_node,
        c_preconds,
        c_regions,
        region_binds,
        c_entry_regs,
        ptr_callee_nodes,
        c_arg_win_len,
        first_dyn_cr,
        scalar_vars,
        dyn_cap_vars,
        gen_const_vars,
        folded_sub_map,
        mapped_cache,
    })
}
