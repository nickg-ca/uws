//! Compositional boundary call binding (`bind_declared_contract_call`) and
//! declared exit specification enforcement (`enforce_declared_exit_spec`).

use std::collections::HashMap;

use uws_x86_ct::isa::model::{AluOp, ReleasePointSpec, Width, X86Inst};
use uws_x86_ct::symbolic::cert::CalleeRegionBind;
use uws_x86_ct::symbolic::cert::{MAX_PUB_RANGES, PubMemRange, PubRangeOp};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlagPub, AbsWord, Constraint, FreshLoadBind, MAX_BLOCK_NODES,
    MemRegionSpec, ProofRule, RegionDefault, RegionKind, SymNode, TrackedMemByte, VerifiedStep,
    check_node_embedding, compute_node_var_bounds_exec, lookup_override_abs_exec,
    map_constraint_exec, region_is_pub_ro_exec, region_is_writable_exec,
    region_uses_overrides_exec,
};
use uws_x86_ct::symbolic::release::{check_releases_at_rip_exec, step_m3_inst_exec};
use uws_x86_ct::symbolic::step::{
    MAX_OVERRIDES, StepBlockCtx, SymCoreState, check_stride_slot_at_off_node, is_ext_nonterm_inst,
    step_sym_ext_inst, step_sym_hw_rng_single_trace, step_sym_inst,
};

use super::types::{
    BoundaryCallEdge, BoundaryModuleContract, DeclaredFnSpec, WIN64_NONVOLATILE_REGS,
};
use crate::explorer::{
    BundleBuilder, OwnedBlockCert, OwnedFuncCert, OwnedFuncReleaseCert, OwnedTermCert,
    build_secrecy_edge_range_maps, classify_caller_ptr, decode_at_rip, embed_nodes_into_dag,
    probe_declared_entry_pub_ok, prove_abs_byte_embed_subsumes, prove_abs_flag_embed_subsumes,
    prove_constraint_in_ctx, try_synthesize_b4a_merge_region, try_synthesize_b4b_promote_ovs,
};
use uws_ct_dag::dag::{
    ProofCtx, REG_RSP, SymDag, abs_word_from_node, raw_word_node_w64_from_word, write_reg_local,
};
use uws_ct_dag::pe::PeSections;

// ============================================================================
// Compositional Boundary Call Hook (`bind_declared_contract_call`)
// ============================================================================

/// Discharge a `CALL target` against a declared `BoundaryModuleContract` WITHOUT exploring `target`'s body.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn bind_declared_contract_call(
    builder: &mut BundleBuilder<'_>,
    caller_name: &str,
    caller_regions: &[MemRegionSpec],
    caller_dag: &mut SymDag,
    caller_ctx: &mut ProofCtx,
    post_push_core: &SymCoreState,
    post_push_ovs: &[TrackedMemByte],
    caller_prs: &[PubMemRange],
    target: u64,
    fallthrough: u64,
    s_hr: u8,
    c_off_ret: u32,
    ret_addr_const_node: u16,
    contract: &BoundaryModuleContract,
) -> Result<
    (
        usize,
        Vec<u16>,
        Vec<u16>,
        Vec<u16>,
        u16,
        [Option<u16>; 128],
        [Option<u16>; 8],
        Vec<Option<u16>>,
        Vec<CalleeRegionBind>,
    ),
    String,
> {
    let mut avail_nv_mask: u16 = 0;
    for &r in &WIN64_NONVOLATILE_REGS {
        let base = (r as usize) * 8;
        if extract_caller_word_node(caller_dag, &post_push_core.regs[base..(base + 8)], 8).is_some()
        {
            avail_nv_mask |= 1u16 << r;
        }
    }

    let mut errors: Vec<String> = Vec::new();
    for variant in 0..contract.num_variants() {
        let base_spec = contract.spec_variant(variant).expect("valid variant");
        let base_nv = base_spec.preserved_nonvol_mask();
        let eff_nv = base_nv & avail_nv_mask;
        let eff_spec = if eff_nv == base_nv {
            base_spec.clone()
        } else {
            base_spec.project_nonvol_mask(eff_nv)
        };
        let (s0, n0) = (caller_ctx.steps.len(), caller_dag.nodes.len());
        match try_bind_declared_spec(
            builder,
            caller_name,
            caller_regions,
            caller_dag,
            caller_ctx,
            post_push_core,
            post_push_ovs,
            target,
            fallthrough,
            s_hr,
            c_off_ret,
            ret_addr_const_node,
            &eff_spec,
        ) {
            Ok((
                var_subst,
                callee_node_map,
                callee_precond_proofs,
                entry_reg_eq_steps,
                entry_flag_eq_steps,
                entry_ov_eq_steps,
                region_binds,
            )) => {
                let is_m3 = builder.m3.is_some();
                if is_m3 && variant + 1 < contract.num_variants() {
                    if let Err(reason) = probe_declared_entry_pub_ok(
                        caller_dag,
                        caller_ctx,
                        caller_regions,
                        &eff_spec.regions,
                        &eff_spec.entry_pub_ranges,
                        &callee_node_map,
                        &region_binds,
                        post_push_ovs,
                        caller_prs,
                    ) {
                        caller_ctx.rollback_to(caller_dag, s0, n0);
                        errors.push(format!(
                            "variant[{variant}]: m3 entry pub requirement not met ({reason})"
                        ));
                        continue;
                    }
                }
                let stub_idx = *builder
                    .contract_stub_indices
                    .entry((target, variant, eff_nv))
                    .or_insert_with(|| {
                        let idx = builder.postorder_callees.len();
                        let release = is_m3.then(|| eff_spec.to_opaque_stub_release_cert());
                        builder
                            .postorder_callees
                            .push(crate::explorer::OwnedCertifiedFunc::new(
                                eff_spec.to_opaque_stub_cert(),
                                release,
                            ));
                        idx
                    });
                let caller_stack_len = caller_dag
                    .const_of(caller_regions[s_hr as usize].len_node)
                    .unwrap_or(0) as u32;
                builder.boundary_calls.push(BoundaryCallEdge {
                    caller_name: caller_name.to_string(),
                    callee_id: contract.id,
                    callee_rip: target,
                    spec_variant: variant,
                    nonvol_mask: eff_nv,
                    caller_stack_len,
                    call_stack_headroom: c_off_ret,
                    callee_max_stack_bytes: eff_spec.max_stack_bytes,
                });
                return Ok((
                    stub_idx,
                    var_subst,
                    callee_node_map,
                    callee_precond_proofs,
                    ret_addr_const_node,
                    entry_reg_eq_steps,
                    entry_flag_eq_steps,
                    entry_ov_eq_steps,
                    region_binds,
                ));
            }
            Err(e) => {
                caller_ctx.rollback_to(caller_dag, s0, n0);
                errors.push(format!("variant[{variant}]: {e}"));
            }
        }
    }
    Err(format!(
        "{caller_name}: declared contract binding failed for `{}` ({:#x}): {}",
        contract.id.name(),
        target,
        errors.join(" | ")
    ))
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn try_bind_declared_spec(
    builder: &BundleBuilder<'_>,
    caller_name: &str,
    caller_regions: &[MemRegionSpec],
    caller_dag: &mut SymDag,
    caller_ctx: &mut ProofCtx,
    post_push_core: &SymCoreState,
    post_push_ovs: &[TrackedMemByte],
    target: u64,
    fallthrough: u64,
    s_hr: u8,
    c_off_ret: u32,
    ret_addr_const_node: u16,
    spec: &DeclaredFnSpec,
) -> Result<
    (
        Vec<u16>,
        Vec<u16>,
        Vec<u16>,
        [Option<u16>; 128],
        [Option<u16>; 8],
        Vec<Option<u16>>,
        Vec<CalleeRegionBind>,
    ),
    String,
> {
    let is_m3 = builder.m3.is_some();
    let k_regs = spec.regions.len();
    if k_regs < 3 {
        return Err("declared spec has fewer than 3 stack regions".to_string());
    }
    let caller_stack_reg = caller_regions[s_hr as usize];
    let caller_stack_len = caller_dag
        .const_of(caller_stack_reg.len_node)
        .ok_or_else(|| "caller StackFrame has non-constant length".to_string())?;
    let c_budget = spec.max_stack_bytes;
    let Some(&SymNode::Const(spec_frame_len)) =
        spec.func_nodes.get(spec.regions[0].len_node as usize)
    else {
        return Err("declared spec StackFrame length is non-constant".to_string());
    };
    if spec_frame_len != c_budget as u64 {
        return Err(format!(
            "declared spec StackFrame len {spec_frame_len} != max_stack_bytes {c_budget}"
        ));
    }
    // 1. Stack budget check: `caller_headroom (c_off_ret) >= callee.max_stack_bytes`.
    if c_off_ret < c_budget {
        return Err(format!(
            "stack budget exceeded: caller headroom {c_off_ret} B < declared callee max_stack_bytes {c_budget} B"
        ));
    }
    let c_off_args = c_off_ret + 8;
    let Some(&SymNode::Const(c_arg_win)) = spec.func_nodes.get(spec.regions[2].len_node as usize)
    else {
        return Err("declared spec StackArgRo length is non-constant".to_string());
    };
    if (c_off_args as u64).saturating_add(c_arg_win) > caller_stack_len {
        return Err(format!(
            "caller stack arg window overflow: {c_off_args} + {c_arg_win} > {caller_stack_len}"
        ));
    }

    let mut subst: Vec<Option<u16>> = vec![None; spec.num_func_vars as usize];
    let mut region_binds: Vec<Option<CalleeRegionBind>> = vec![None; k_regs];

    let bind_var = |subst: &mut [Option<u16>],
                    caller_dag: &mut SymDag,
                    caller_ctx: &mut ProofCtx,
                    v: u16,
                    caller_n: u16|
     -> Result<(), String> {
        let idx = v as usize;
        if idx >= subst.len() {
            return Err(format!("var {v} out of range {}", subst.len()));
        }
        match subst[idx] {
            None => {
                subst[idx] = Some(caller_n);
                Ok(())
            }
            Some(prev) => {
                if prev == caller_n || caller_ctx.prove_eq(caller_dag, prev, caller_n).is_some() {
                    Ok(())
                } else {
                    Err(format!(
                        "conflicting binding for callee Var({v}): prev={:?} vs new={:?}",
                        caller_dag.nodes.get(prev as usize),
                        caller_dag.nodes.get(caller_n as usize),
                    ))
                }
            }
        }
    };

    let match_spec_node = |subst: &mut [Option<u16>],
                           caller_dag: &mut SymDag,
                           caller_ctx: &mut ProofCtx,
                           cn: u16,
                           caller_n: u16|
     -> Result<(), String> {
        match spec.func_nodes.get(cn as usize).copied() {
            Some(SymNode::Var(v)) => bind_var(subst, caller_dag, caller_ctx, v, caller_n),
            Some(SymNode::Const(c)) => {
                if caller_dag.eval_ground_u64(caller_n) == Some(c) {
                    Ok(())
                } else {
                    let cn_c = caller_dag.const_u64(c);
                    if caller_ctx.prove_eq(caller_dag, caller_n, cn_c).is_some() {
                        Ok(())
                    } else {
                        Err(format!(
                            "expected Const({c:#x}), got {:?}",
                            caller_dag.nodes.get(caller_n as usize)
                        ))
                    }
                }
            }
            Some(SymNode::AddrVal {
                base: Some(cb),
                index: None,
                scale: 1,
                disp,
                mask: u64::MAX,
            }) => {
                if let Some(&SymNode::Var(vb)) = spec.func_nodes.get(cb as usize) {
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
                Ok(())
            }
            _ => Ok(()),
        }
    };

    // 2. Bind `ret_addr_node` (`Var(0)`) and stack regions 0, 1, 2.
    match_spec_node(
        &mut subst,
        caller_dag,
        caller_ctx,
        spec.ret_addr_node,
        ret_addr_const_node,
    )?;

    let sb_sub_off: u32 = c_off_ret - c_budget;
    let caller_sb_sub_node = if sb_sub_off == 0 {
        caller_stack_reg.base_node
    } else {
        caller_dag.addr_offset(caller_stack_reg.base_node, sb_sub_off as u64)
    };
    region_binds[0] = Some(CalleeRegionBind {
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
    match_spec_node(
        &mut subst,
        caller_dag,
        caller_ctx,
        spec.regions[0].base_node,
        caller_sb_sub_node,
    )?;

    let caller_rsp_off_n = caller_dag.addr_offset(caller_stack_reg.base_node, c_off_ret as u64);
    let rsp_base_eq = if sb_sub_off == 0 {
        None
    } else {
        let mapped_rsp = caller_dag.addr_offset(caller_sb_sub_node, c_budget as u64);
        Some(
            caller_ctx
                .prove_eq(caller_dag, caller_rsp_off_n, mapped_rsp)
                .ok_or_else(|| "ret-addr base eq failed".to_string())?,
        )
    };
    region_binds[1] = Some(CalleeRegionBind {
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

    let caller_args_off_n = caller_dag.addr_offset(caller_stack_reg.base_node, c_off_args as u64);
    let args_base_eq = if sb_sub_off == 0 {
        None
    } else {
        let mapped_args = caller_dag.addr_offset(caller_sb_sub_node, (c_budget as u64) + 8);
        Some(
            caller_ctx
                .prove_eq(caller_dag, caller_args_off_n, mapped_args)
                .ok_or_else(|| "stack-arg base eq failed".to_string())?,
        )
    };
    region_binds[2] = Some(CalleeRegionBind {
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

    // Build fast lookup map of caller overrides.
    let mut post_push_ov_map: HashMap<(u8, u32), AbsByte> =
        HashMap::with_capacity(post_push_ovs.len());
    for ov in post_push_ovs {
        post_push_ov_map.insert((ov.region_idx, ov.off), ov.val);
    }

    // 3. Bind static constant regions in `spec.regions[3..]` against matching caller regions.
    let region_kind_compat = |c_reg: MemRegionSpec, h_reg: MemRegionSpec| -> bool {
        if region_is_writable_exec(c_reg.kind)
            && (!region_is_writable_exec(h_reg.kind) || c_reg.is_sink != h_reg.is_sink)
        {
            return false;
        }
        if c_reg.is_dma != h_reg.is_dma {
            return false;
        }
        if region_is_pub_ro_exec(c_reg.kind) && !region_is_pub_ro_exec(h_reg.kind) {
            return false;
        }
        if region_uses_overrides_exec(c_reg.kind)
            && matches!(c_reg.default_class, RegionDefault::PubUnknown)
            && !(region_is_pub_ro_exec(h_reg.kind)
                || (region_uses_overrides_exec(h_reg.kind)
                    && (is_m3 || matches!(h_reg.default_class, RegionDefault::PubUnknown))))
        {
            return false;
        }
        if is_m3
            && region_is_writable_exec(c_reg.kind)
            && matches!(c_reg.default_class, RegionDefault::Secret)
            && matches!(h_reg.default_class, RegionDefault::PubUnknown)
        {
            return false;
        }
        true
    };

    for r in 3..k_regs {
        let cr = spec.regions[r];
        if let (Some(&SymNode::Const(cb)), Some(&SymNode::Const(cl))) = (
            spec.func_nodes.get(cr.base_node as usize),
            spec.func_nodes.get(cr.len_node as usize),
        ) {
            let mut found = None;
            for (hri, hr_spec) in caller_regions.iter().enumerate() {
                if !region_kind_compat(cr, *hr_spec) {
                    continue;
                }
                if let (Some(hb), Some(hl)) = (
                    caller_dag.const_of(hr_spec.base_node),
                    caller_dag.const_of(hr_spec.len_node),
                ) {
                    if cb >= hb && (cb - hb).saturating_add(cl) <= hl {
                        let sub_off = (cb - hb) as u32;
                        let (sub_base_add_node, base_eq_step) = if sub_off == 0 {
                            (0u16, None)
                        } else {
                            let sba = caller_dag.addr_offset(hr_spec.base_node, sub_off as u64);
                            let cb_n = caller_dag.const_u64(cb);
                            let eq = caller_ctx.prove_eq(caller_dag, sba, cb_n);
                            if eq.is_none() {
                                continue;
                            }
                            (sba, eq)
                        };
                        found = Some(CalleeRegionBind {
                            caller_region_idx: hri as u8,
                            const_sub_off: Some(sub_off),
                            sub_off_node: None,
                            sub_base_add_node,
                            base_eq_step,
                            sub_end_add_node: 0,
                            end_no_ovf_step: None,
                            end_bound_step: None,
                            sub_stride_slot: None,
                        });
                        break;
                    }
                }
            }
            let Some(bind) = found else {
                return Err(format!(
                    "caller missing static region cr[{r}] ({:?} [{cb:#x}, +{cl:#x}))",
                    cr.kind
                ));
            };
            region_binds[r] = Some(bind);
        }
    }

    // 4. Bind register arguments & preserved non-volatile GPR variables from `spec.entry_core.regs`.
    for reg in 0..16usize {
        if reg == (REG_RSP as usize) {
            continue;
        }
        let base = reg * 8;
        if let AbsByte::PubExpr {
            node: cn,
            byte_idx: 0,
        } = spec.entry_core.regs[base]
        {
            let mut wb = 1usize;
            while wb < 8
                && spec.entry_core.regs[base + wb]
                    == (AbsByte::PubExpr {
                        node: cn,
                        byte_idx: wb as u8,
                    })
            {
                wb += 1;
            }
            let caller_rn = extract_caller_word_node(
                caller_dag,
                &post_push_core.regs[base..(base + 8)],
                wb,
            )
            .ok_or_else(|| {
                format!(
                    "caller reg r{reg} ({wb}B) is not public for declared spec node {cn} (bytes={:?})",
                    &post_push_core.regs[base..(base + wb)]
                )
            })?;
            match_spec_node(&mut subst, caller_dag, caller_ctx, cn, caller_rn)?;
        }
    }

    // 5. Bind stack-arg (`region 2`) and already-bound static region overrides from `spec.entry_overrides`.
    let mut oi = 0usize;
    while oi < spec.entry_overrides.len() {
        let cov = spec.entry_overrides[oi];
        if let AbsByte::PubExpr {
            node: cn,
            byte_idx: 0,
        } = cov.val
        {
            let mut wb = 1usize;
            while oi + wb < spec.entry_overrides.len() && wb < 8 {
                let nxt = spec.entry_overrides[oi + wb];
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
            if let Some(bind) = region_binds.get(cov.region_idx as usize).and_then(|o| *o) {
                if let Some(c_off) = bind.const_sub_off {
                    let mut cbytes = [AbsByte::Secret; 8];
                    for k in 0..wb {
                        cbytes[k] = post_push_ov_map
                            .get(&(bind.caller_region_idx, c_off + cov.off + (k as u32)))
                            .copied()
                            .unwrap_or(AbsByte::Secret);
                    }
                    let caller_wn =
                        extract_caller_word_node(caller_dag, &cbytes, wb).ok_or_else(|| {
                            format!(
                                "caller stack/region override (cr={}, off={:#x}, {wb}B) is not public",
                                cov.region_idx, cov.off
                            )
                        })?;
                    match_spec_node(&mut subst, caller_dag, caller_ctx, cn, caller_wn)?;
                }
            }
            oi += wb;
        } else {
            oi += 1;
        }
    }

    // 6. Bind dynamic pointer regions in `spec.regions[3..]` (including zero-len fast path and
    //    sibling-clamped capacities when `len_node` is an unbound capacity `Var`).
    // First collect all already-classified dynamic pointers so we can clamp unbound capacity vars
    // below any sibling pointer in the same caller region!
    let mut stack_param_floor = caller_stack_len;
    for ov in post_push_ovs {
        if ov.region_idx == s_hr
            && (ov.off as u64) >= (c_off_args as u64) + c_arg_win
            && matches!(ov.val, AbsByte::Param(_))
        {
            stack_param_floor = stack_param_floor.min(ov.off as u64);
        }
    }
    if let Some(save_floor) = builder.current_stack_save_floor {
        if save_floor >= (c_off_args as u64) + c_arg_win {
            stack_param_floor = stack_param_floor.min(save_floor);
        }
    }

    let mut dyn_ptrs: Vec<(usize, u16, Option<(u8, Option<u32>, Option<u16>)>)> = Vec::new();
    for r in 3..k_regs {
        if region_binds[r].is_some() {
            continue;
        }
        let cr = spec.regions[r];
        let caller_ptr = match spec.func_nodes.get(cr.base_node as usize).copied() {
            Some(SymNode::Var(vp)) => subst[vp as usize].ok_or_else(|| {
                format!("dynamic region cr[{r}] base Var({vp}) was not bound by entry args")
            })?,
            Some(SymNode::Const(cb)) => caller_dag.const_u64(cb),
            Some(SymNode::AddrVal {
                base: Some(bn),
                index: None,
                scale: 1,
                disp,
                mask: u64::MAX,
            }) => {
                let Some(SymNode::Var(vp)) = spec.func_nodes.get(bn as usize).copied() else {
                    return Err(format!(
                        "unsupported derived dynamic region cr[{r}] base inner node {:?}",
                        spec.func_nodes.get(bn as usize)
                    ));
                };
                let base_caller = subst[vp as usize].ok_or_else(|| {
                    format!(
                        "derived dynamic region cr[{r}] base Var({vp}) was not bound by entry args"
                    )
                })?;
                caller_dag.addr_offset(base_caller, disp)
            }
            other => {
                return Err(format!(
                    "unsupported dynamic region cr[{r}] base node {other:?}"
                ));
            }
        };
        let mut cls = classify_caller_ptr(caller_dag, caller_ctx, caller_regions, caller_ptr);
        if cls.is_none() && !region_is_writable_exec(cr.kind) {
            let allow_secret_ro = is_m3
                && (matches!(cr.kind, RegionKind::SecretRo)
                    || matches!(cr.default_class, RegionDefault::Secret));
            if let Some(cn) = caller_dag.eval_ground_u64(caller_ptr) {
                for (hi, hr) in caller_regions.iter().enumerate() {
                    if hr.kind == RegionKind::ImageRdata
                        || (allow_secret_ro && hr.kind == RegionKind::SecretRo)
                    {
                        if let (Some(rb), Some(rl)) = (
                            caller_dag.const_of(hr.base_node),
                            caller_dag.const_of(hr.len_node),
                        ) {
                            if cn >= rb && (cn - rb) < rl && (cn - rb) <= (u32::MAX as u64) {
                                cls = Some((hi as u8, Some((cn - rb) as u32), None));
                                break;
                            }
                        }
                    }
                }
            }
        }
        dyn_ptrs.push((r, caller_ptr, cls));
    }

    for &(r, caller_ptr, cls) in &dyn_ptrs {
        let cr = spec.regions[r];
        // Check zero-length fast path (e.g. `&[]` with `NonNull::dangling()` ptr `0x1`, len `0`).
        let existing_len_caller: Option<u16> =
            match spec.func_nodes.get(cr.len_node as usize).copied() {
                Some(SymNode::Const(cl)) => Some(caller_dag.const_u64(cl)),
                Some(SymNode::Var(vl)) => subst[vl as usize],
                _ => None,
            };
        if let Some(cl_n) = existing_len_caller {
            if caller_dag.eval_ground_u64(cl_n) == Some(0) {
                // Ensure the mapped `cl_m` is literally `SymNode::Const(0)` for `cert.rs` fast path.
                let zero_n = caller_dag.const_u64(0);
                if let Some(&SymNode::Var(vl)) = spec.func_nodes.get(cr.len_node as usize) {
                    if subst[vl as usize] != Some(zero_n) {
                        if caller_ctx.prove_eq(caller_dag, cl_n, zero_n).is_some() {
                            subst[vl as usize] = Some(zero_n);
                        }
                    }
                }
                let compat_hr = caller_regions
                    .iter()
                    .enumerate()
                    .find(|&(_, hr_spec)| region_kind_compat(cr, *hr_spec))
                    .map(|(i, _)| i as u8)
                    .ok_or_else(|| {
                        format!(
                            "no kind-compatible caller region for zero-len cr[{r}] ({:?})",
                            cr.kind
                        )
                    })?;
                region_binds[r] = Some(CalleeRegionBind {
                    caller_region_idx: compat_hr,
                    const_sub_off: None,
                    sub_off_node: None,
                    sub_base_add_node: 0,
                    base_eq_step: None,
                    sub_end_add_node: 0,
                    end_no_ovf_step: None,
                    end_bound_step: None,
                    sub_stride_slot: None,
                });
                continue;
            }
        }

        let Some((hr, const_off_opt, dyn_off_opt)) = cls else {
            return Err(format!(
                "cannot classify caller pointer {:?} for cr[{r}] ({:?})",
                caller_dag.nodes.get(caller_ptr as usize),
                cr.kind
            ));
        };
        let h_reg = caller_regions[hr as usize];
        if !region_kind_compat(cr, h_reg) {
            return Err(format!(
                "region kind mismatch: callee cr[{r}]={:?}/{:?} vs caller hr[{hr}]={:?}/{:?}",
                cr.kind, cr.default_class, h_reg.kind, h_reg.default_class
            ));
        }

        // Determine or bind `cl_caller` (length of `cr` in `caller_dag`).
        let cl_caller = match existing_len_caller {
            Some(n) => n,
            None => {
                // `cr.len_node` is an unbound capacity `Var(vl)` -> compute sibling-clamped max len!
                let Some(&SymNode::Var(vl)) = spec.func_nodes.get(cr.len_node as usize) else {
                    return Err(format!("unexpected cr[{r}] len_node"));
                };
                let cap_n = if let Some(c_off) = const_off_opt {
                    if let Some(hl_const) = caller_dag.const_of(h_reg.len_node) {
                        let mut limit = if hr == s_hr && (c_off as u64) < stack_param_floor {
                            stack_param_floor
                        } else {
                            hl_const
                        };
                        for &(or, _, ocls) in &dyn_ptrs {
                            if or != r {
                                if let Some((ohr, Some(o_off), _)) = ocls {
                                    if ohr == hr && o_off > c_off {
                                        limit = limit.min(o_off as u64);
                                    }
                                }
                            }
                        }
                        caller_dag.const_u64(limit.saturating_sub(c_off as u64))
                    } else if c_off == 0 {
                        h_reg.len_node
                    } else {
                        let off_cn = caller_dag.const_u64(c_off as u64);
                        caller_dag.alu_val(Width::W64, AluOp::Sub, h_reg.len_node, off_cn)
                    }
                } else if let Some(dyn_off) = dyn_off_opt {
                    caller_dag.alu_val(Width::W64, AluOp::Sub, h_reg.len_node, dyn_off)
                } else {
                    return Err(format!("cannot compute capacity for cr[{r}]"));
                };
                subst[vl as usize] = Some(cap_n);
                cap_n
            }
        };

        // Construct `CalleeRegionBind` proving geometric containment of `[caller_ptr, +cl_caller)` in `h_reg`.
        let bind = build_dynamic_region_bind(
            caller_dag,
            caller_ctx,
            hr,
            h_reg,
            caller_ptr,
            cl_caller,
            const_off_opt,
            dyn_off_opt,
        )
        .map_err(|e| format!("cr[{r}] -> hr[{hr}]: {e}"))?;
        region_binds[r] = Some(bind);
    }

    // 6b. Bind any symbolic variables carried in `spec.entry_overrides` on dynamic regions
    //     (`region_idx >= 3`) whose `region_binds` were just populated in Step 6.
    {
        let mut oi = 0usize;
        while oi < spec.entry_overrides.len() {
            let cov = spec.entry_overrides[oi];
            if cov.region_idx >= 3 {
                if let AbsByte::PubExpr {
                    node: cn,
                    byte_idx: 0,
                } = cov.val
                {
                    let mut wb = 1usize;
                    while oi + wb < spec.entry_overrides.len() && wb < 8 {
                        let nxt = spec.entry_overrides[oi + wb];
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
                    if let Some(bind) = region_binds.get(cov.region_idx as usize).and_then(|o| *o) {
                        if let Some(c_off) = bind.const_sub_off {
                            let mut cbytes = [AbsByte::Secret; 8];
                            for k in 0..wb {
                                cbytes[k] = post_push_ov_map
                                    .get(&(bind.caller_region_idx, c_off + cov.off + (k as u32)))
                                    .copied()
                                    .unwrap_or(AbsByte::Secret);
                            }
                            let caller_wn =
                                extract_caller_word_node(caller_dag, &cbytes, wb).ok_or_else(
                                    || {
                                        format!(
                                            "caller dynamic region override (cr={}, off={:#x}, {wb}B) is not public",
                                            cov.region_idx, cov.off
                                        )
                                    },
                                )?;
                            match_spec_node(&mut subst, caller_dag, caller_ctx, cn, caller_wn)?;
                        }
                    }
                    oi += wb;
                    continue;
                }
            }
            oi += 1;
        }
    }

    // 7. Check all callee `num_func_vars` are bound (unreferenced vars dropped by
    //    `project_nonvol_mask` bind safely to `Const(0)`).
    let zero_n = caller_dag.const_u64(0);
    let mut var_subst = Vec::with_capacity(subst.len());
    for (vi, slot) in subst.into_iter().enumerate() {
        let cn = match slot {
            Some(n) => n,
            None if !spec.var_is_referenced(vi as u16) => zero_n,
            None => return Err(format!("callee Var({vi}) was not bound at call site")),
        };
        var_subst.push(cn);
    }
    let region_binds: Vec<CalleeRegionBind> = region_binds
        .into_iter()
        .enumerate()
        .map(|(i, o)| o.ok_or_else(|| format!("region_binds[{i}] unbound")))
        .collect::<Result<_, _>>()?;

    // 8. Embed `spec.func_nodes[..entry_func_node_len]` into `caller_dag`.
    let efn = spec.entry_func_node_len as usize;
    let callee_node_map = embed_nodes_into_dag(&spec.func_nodes, efn, &var_subst, caller_dag)?;
    if !check_node_embedding(
        &spec.func_nodes,
        efn,
        spec.num_func_vars,
        &caller_dag.nodes,
        caller_dag.num_vars,
        &var_subst,
        &callee_node_map,
    ) {
        return Err(format!(
            "{caller_name}: check_node_embedding failed for declared contract 0x{target:x}"
        ));
    }

    // 9. Prove every declared precondition in `spec.preconditions`!
    let mut precond_proofs_opt: Vec<Option<u16>> = vec![None; spec.preconditions.len()];
    for pass in 0..3u8 {
        for (pi, &pc) in spec.preconditions.iter().enumerate() {
            let mc = map_constraint_exec(pc, &callee_node_map);
            let cls = match (pc, mc) {
                (Constraint::Ult { .. }, _) => 1u8,
                (Constraint::Ule { a, b }, Constraint::Ule { a: ma, b: mb })
                    if is_sub_sym_node(&spec.func_nodes, a)
                        || is_sub_sym_node(&spec.func_nodes, b)
                        || is_sub_sym_node(&caller_dag.nodes, ma)
                        || is_sub_sym_node(&caller_dag.nodes, mb) =>
                {
                    2u8
                }
                _ => 0u8,
            };
            if cls != pass {
                continue;
            }
            let step = prove_mapped_constraint_strong(
                caller_dag,
                caller_ctx,
                caller_regions,
                Some((spec, &region_binds, &callee_node_map)),
                mc,
            )
            .ok_or_else(|| {
                let extra = match mc {
                    Constraint::Disjoint { b1, l1, b2, l2 } => format!(
                        " [b1={:?}, l1={:?}, b2={:?}, l2={:?}]",
                        caller_dag.nodes.get(b1 as usize),
                        caller_dag.nodes.get(l1 as usize),
                        caller_dag.nodes.get(b2 as usize),
                        caller_dag.nodes.get(l2 as usize),
                    ),
                    Constraint::Ule { a, b } | Constraint::Ult { a, b } => format!(
                        " [a={:?}, b={:?}]",
                        caller_dag.nodes.get(a as usize),
                        caller_dag.nodes.get(b as usize),
                    ),
                    _ => String::new(),
                };
                format!("failed to prove declared precondition {pc:?} (mapped {mc:?}{extra})")
            })?;
            precond_proofs_opt[pi] = Some(step);
        }
    }
    let callee_precond_proofs: Vec<u16> = precond_proofs_opt
        .into_iter()
        .map(|o| o.expect("all preconditions proved"))
        .collect();

    // 10. Prove entry register, flag, and override subsumption.
    let mut entry_reg_eq_steps = [None; 128];
    for ri in 0..128usize {
        let cb = spec.entry_core.regs[ri];
        if matches!(cb, AbsByte::Param(slot) if slot as usize == ri) {
            entry_reg_eq_steps[ri] = None;
        } else {
            entry_reg_eq_steps[ri] = prove_abs_byte_embed_subsumes(
                caller_dag,
                caller_ctx,
                cb,
                &callee_node_map,
                post_push_core.regs[ri],
            )
            .map_err(|_| format!("entry reg byte {ri} mismatch"))?;
        }
    }
    let cf = spec.entry_core.flags;
    let hf = post_push_core.flags;
    let entry_flag_eq_steps = [
        prove_abs_flag_embed_subsumes(caller_dag, caller_ctx, cf.cf, &callee_node_map, hf.cf)
            .map_err(|_| "entry cf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(caller_dag, caller_ctx, cf.pf, &callee_node_map, hf.pf)
            .map_err(|_| "entry pf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(caller_dag, caller_ctx, cf.af, &callee_node_map, hf.af)
            .map_err(|_| "entry af mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(caller_dag, caller_ctx, cf.zf, &callee_node_map, hf.zf)
            .map_err(|_| "entry zf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(caller_dag, caller_ctx, cf.sf, &callee_node_map, hf.sf)
            .map_err(|_| "entry sf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(caller_dag, caller_ctx, cf.of, &callee_node_map, hf.of)
            .map_err(|_| "entry of mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(caller_dag, caller_ctx, cf.df, &callee_node_map, hf.df)
            .map_err(|_| "entry df mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            caller_dag,
            caller_ctx,
            cf.if_flag,
            &callee_node_map,
            hf.if_flag,
        )
        .map_err(|_| "entry if_flag mismatch".to_string())?,
    ];

    let mut entry_ov_eq_steps = Vec::with_capacity(spec.entry_overrides.len());
    for cov in &spec.entry_overrides {
        let bind = region_binds[cov.region_idx as usize];
        let Some(c_off) = bind.const_sub_off else {
            return Err(format!(
                "entry override on cr={} requires const_sub_off",
                cov.region_idx
            ));
        };
        let caller_b = lookup_override_abs_exec(
            post_push_ovs,
            post_push_ovs.len(),
            bind.caller_region_idx,
            c_off + cov.off,
        );
        let eq_s = prove_abs_byte_embed_subsumes(
            caller_dag,
            caller_ctx,
            cov.val,
            &callee_node_map,
            caller_b,
        )
        .map_err(|_| {
            format!(
                "entry override mismatch at cr={} off={:#x} (hr={} off={:#x})",
                cov.region_idx,
                cov.off,
                bind.caller_region_idx,
                c_off + cov.off
            )
        })?;
        entry_ov_eq_steps.push(eq_s);
    }

    // 11. Sanity-check `RegionValInv` preservation (mirrors `check_call_region_invs_exec`):
    //     every caller `RegionValInv` whose region is bound to a writable callee region must be
    //     disjoint from the callee sub-region OR re-established by a matching `WordRange` on the callee.
    for h_inv in &builder.current_region_invs {
        for (cr_i, bind) in region_binds.iter().enumerate() {
            if bind.caller_region_idx == h_inv.region_idx
                && region_is_writable_exec(spec.regions[cr_i].kind)
            {
                // Case (a): disjoint constant subrange (mirrors `cert.rs:10241`).
                if let (Some(c_off), Some(&SymNode::Const(const_cl))) = (
                    bind.const_sub_off,
                    spec.func_nodes.get(spec.regions[cr_i].len_node as usize),
                ) {
                    if (const_cl <= (h_inv.start_off as u64)
                        && (c_off as u64).saturating_add(const_cl) <= (h_inv.start_off as u64))
                        || (h_inv.end_off as u64) <= (c_off as u64)
                    {
                        continue;
                    }
                }
                let c_off = bind.const_sub_off.unwrap_or(0);
                let preserved = spec.region_invs.iter().any(|c_inv| {
                    c_inv.region_idx == (cr_i as u8)
                        && c_inv.start_off + c_off == h_inv.start_off
                        && c_inv.end_off + c_off == h_inv.end_off
                        && c_inv.stride == h_inv.stride
                        && c_inv.field_off == h_inv.field_off
                });
                if !preserved {
                    return Err(format!(
                        "caller RegionValInv on hr={} [{:#x}..{:#x}) not preserved by writable callee cr={cr_i}",
                        h_inv.region_idx, h_inv.start_off, h_inv.end_off
                    ));
                }
            }
        }
    }

    let _ = fallthrough;
    Ok((
        var_subst,
        callee_node_map,
        callee_precond_proofs,
        entry_reg_eq_steps,
        entry_flag_eq_steps,
        entry_ov_eq_steps,
        region_binds,
    ))
}

fn is_sub_sym_node(nodes: &[SymNode], n: u16) -> bool {
    matches!(
        nodes.get(n as usize),
        Some(SymNode::AluVal {
            bin_op: AluOp::Sub,
            ..
        })
    )
}

fn try_disjoint_const_bases_bounded_order(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    b1: u16,
    l1: u16,
    b2: u16,
    l2: u16,
) -> Option<u16> {
    let cb1 = dag.eval_ground_u64(b1)?;
    let cb2 = dag.eval_ground_u64(b2)?;
    let ub1 = dag
        .eval_ground_u64(l1)
        .or_else(|| ctx.tight_const_max_of(dag, l1))?;
    if cb1.checked_add(ub1).is_some_and(|end1| end1 <= cb2) {
        let no_ovf = ctx.prove_no_overflow_add(dag, b1, l1)?;
        let end1 = dag.alu_val(Width::W64, AluOp::Add, b1, l1);
        let ule_s = ctx.prove_ule_depth(dag, end1, b2, 4).or_else(|| {
            let ub1_n = dag.const_u64(ub1);
            let _ = ctx.prove_ule(dag, l1, ub1_n)?;
            let end_ub = dag.alu_val(Width::W64, AluOp::Add, b1, ub1_n);
            let s1 = ctx.prove_ule_depth(dag, end1, end_ub, 4)?;
            let s2 = ctx.prove_ule_depth(dag, end_ub, b2, 4)?;
            ctx.try_emit(
                dag,
                Constraint::Ule { a: end1, b: b2 },
                ProofRule::OrderBasic {
                    p1: Some(s1),
                    p2: Some(s2),
                },
            )
        })?;
        return ctx.try_emit(
            dag,
            Constraint::Disjoint { b1, l1, b2, l2 },
            ProofRule::DisjointRule {
                p1: no_ovf,
                p2: Some(ule_s),
                p3: None,
                p4: None,
                p5: None,
            },
        );
    }
    None
}

fn try_disjoint_via_enclosing_region(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    caller_regions: &[MemRegionSpec],
    b1: u16,
    l1: u16,
    b2: u16,
    l2: u16,
) -> Option<u16> {
    // If `[b1, +l1)` lies inside a constant static caller region `hr` and `hr` is provably
    // disjoint from `[b2, +l2)`, derive `Disjoint(b1, l1, b2, l2)` via `DisjointSubrange`.
    let cb1 = dag.eval_ground_u64(b1)?;
    let ub1 = dag
        .eval_ground_u64(l1)
        .or_else(|| ctx.tight_const_max_of(dag, l1))?;
    for hr in caller_regions {
        let (Some(hb), Some(hl)) = (
            dag.eval_ground_u64(hr.base_node),
            dag.eval_ground_u64(hr.len_node),
        ) else {
            continue;
        };
        if cb1 < hb || cb1 - hb > hl || ub1 > hl - (cb1 - hb) {
            continue;
        }
        let off_val = cb1 - hb;
        let disj_sup = ctx
            .prove_disjoint(dag, hr.base_node, hr.len_node, b2, l2)
            .or_else(|| {
                try_disjoint_const_bases_bounded_order(dag, ctx, hr.base_node, hr.len_node, b2, l2)
            })
            .or_else(|| {
                let rev = try_disjoint_const_bases_bounded_order(
                    dag,
                    ctx,
                    b2,
                    l2,
                    hr.base_node,
                    hr.len_node,
                )?;
                ctx.try_emit(
                    dag,
                    Constraint::Disjoint {
                        b1: hr.base_node,
                        l1: hr.len_node,
                        b2,
                        l2,
                    },
                    ProofRule::DisjointRule {
                        p1: rev,
                        p2: None,
                        p3: None,
                        p4: None,
                        p5: None,
                    },
                )
            })?;
        let rv_sup = ctx.prove_region_valid(dag, hr.base_node, hr.len_node)?;
        let off_n = dag.const_u64(off_val);
        let sup_plus_off = dag.alu_val(Width::W64, AluOp::Add, hr.base_node, off_n);
        let eq_b1 = ctx.prove_eq(dag, b1, sup_plus_off)?;
        let no_ovf_off = ctx.prove_no_overflow_add(dag, off_n, l1)?;
        let off_plus_l1 = dag.alu_val(Width::W64, AluOp::Add, off_n, l1);
        let ule_end = ctx
            .prove_ule_depth(dag, off_plus_l1, hr.len_node, 4)
            .or_else(|| {
                let ub1_n = dag.const_u64(ub1);
                let _ = ctx.prove_ule(dag, l1, ub1_n)?;
                let off_plus_ub = dag.alu_val(Width::W64, AluOp::Add, off_n, ub1_n);
                let s1 = ctx.prove_ule_depth(dag, off_plus_l1, off_plus_ub, 4)?;
                let s2 = ctx.prove_ule_depth(dag, off_plus_ub, hr.len_node, 4)?;
                ctx.try_emit(
                    dag,
                    Constraint::Ule {
                        a: off_plus_l1,
                        b: hr.len_node,
                    },
                    ProofRule::OrderBasic {
                        p1: Some(s1),
                        p2: Some(s2),
                    },
                )
            })?;
        if let Some(s) = ctx.try_emit(
            dag,
            Constraint::Disjoint { b1, l1, b2, l2 },
            ProofRule::DisjointRule {
                p1: disj_sup,
                p2: Some(rv_sup),
                p3: Some(eq_b1),
                p4: Some(no_ovf_off),
                p5: Some(ule_end),
            },
        ) {
            return Some(s);
        }
    }
    None
}

fn try_no_ovf_or_region_valid_via_binds(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    caller_regions: &[MemRegionSpec],
    bind_info: (&DeclaredFnSpec, &[CalleeRegionBind], &[u16]),
    mc: Constraint,
) -> Option<u16> {
    let (spec, region_binds, callee_node_map) = bind_info;
    let (target_base, target_len, want_rv) = match mc {
        Constraint::NoOverflowAdd { a, b } => (a, b, false),
        Constraint::RegionValid { base, len } => (base, len, true),
        _ => return None,
    };
    for (r, cr) in spec.regions.iter().enumerate() {
        let cb_m = callee_node_map[cr.base_node as usize];
        let cl_m = callee_node_map[cr.len_node as usize];
        if cb_m != target_base || cl_m != target_len {
            continue;
        }
        let bind = region_binds[r];
        let h_reg = caller_regions[bind.caller_region_idx as usize];
        let off_n = if let Some(co) = bind.const_sub_off {
            dag.const_u64(co as u64)
        } else if let Some(doff) = bind.sub_off_node {
            doff
        } else {
            continue;
        };
        let off_plus_len = dag.alu_val(Width::W64, AluOp::Add, off_n, target_len);
        let no_ovf_off_len = bind
            .end_no_ovf_step
            .or_else(|| ctx.prove_no_overflow_add(dag, off_n, target_len))?;
        let ule_end_hl = bind
            .end_bound_step
            .or_else(|| ctx.prove_ule_depth(dag, off_plus_len, h_reg.len_node, 4))?;
        if want_rv {
            // `RegionSubOffset`: `RegionValid(hb, hl) && NoOverflowAdd(off, cl) && Ule(off+cl, hl) && Ult(0, cl) => RegionValid(hb+off, cl)`
            let rv_h = ctx.prove_region_valid(dag, h_reg.base_node, h_reg.len_node)?;
            let zero_n = dag.const_u64(0);
            if let Some(ult_z) = ctx.prove_ult(dag, zero_n, target_len) {
                let hb_plus_off = dag.alu_val(Width::W64, AluOp::Add, h_reg.base_node, off_n);
                if let Some(rv_add) = ctx.try_emit(
                    dag,
                    Constraint::RegionValid {
                        base: hb_plus_off,
                        len: target_len,
                    },
                    ProofRule::OverflowAndRegion {
                        p1: rv_h,
                        p2: Some(no_ovf_off_len),
                        p3: Some(ule_end_hl),
                        p4: Some(ult_z),
                    },
                ) {
                    if hb_plus_off == target_base {
                        return Some(rv_add);
                    }
                    if let Some(eq_s) = ctx.prove_eq(dag, hb_plus_off, target_base) {
                        if let Some(res) = ctx.try_emit(
                            dag,
                            mc,
                            ProofRule::SubstConstraint {
                                c_idx: rv_add,
                                eq_idx: eq_s,
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
        }
        // `NoOverflowAdd(hb, hl) && Ule(hb, hb) && Ule(off+cl, hl) => NoOverflowAdd(hb, off+cl)`
        // then Associativity: `NoOverflowAdd(off, cl) && NoOverflowAdd(hb, off+cl) => NoOverflowAdd(hb+off, cl)`
        let no_ovf_h = ctx.prove_no_overflow_add(dag, h_reg.base_node, h_reg.len_node)?;
        let ule_hb_refl = ctx.prove_ule(dag, h_reg.base_node, h_reg.base_node)?;
        let no_ovf_hb_end = ctx.try_emit(
            dag,
            Constraint::NoOverflowAdd {
                a: h_reg.base_node,
                b: off_plus_len,
            },
            ProofRule::OverflowAndRegion {
                p1: no_ovf_h,
                p2: Some(ule_hb_refl),
                p3: Some(ule_end_hl),
                p4: None,
            },
        )?;
        let hb_plus_off = dag.alu_val(Width::W64, AluOp::Add, h_reg.base_node, off_n);
        let no_ovf_add = ctx.try_emit(
            dag,
            Constraint::NoOverflowAdd {
                a: hb_plus_off,
                b: target_len,
            },
            ProofRule::OverflowAndRegion {
                p1: no_ovf_off_len,
                p2: Some(no_ovf_hb_end),
                p3: None,
                p4: None,
            },
        )?;
        let no_ovf_target = if hb_plus_off == target_base {
            no_ovf_add
        } else {
            let eq_s = ctx.prove_eq(dag, hb_plus_off, target_base)?;
            ctx.try_emit(
                dag,
                Constraint::NoOverflowAdd {
                    a: target_base,
                    b: target_len,
                },
                ProofRule::SubstConstraint {
                    c_idx: no_ovf_add,
                    eq_idx: eq_s,
                },
            )?
        };
        if !want_rv {
            return Some(no_ovf_target);
        }
        if let Some(rv_s) = ctx.try_emit(
            dag,
            mc,
            ProofRule::OverflowAndRegion {
                p1: no_ovf_target,
                p2: None,
                p3: None,
                p4: None,
            },
        ) {
            return Some(rv_s);
        }
    }
    None
}

fn prove_mapped_constraint_strong(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    caller_regions: &[MemRegionSpec],
    bind_info: Option<(&DeclaredFnSpec, &[CalleeRegionBind], &[u16])>,
    mc: Constraint,
) -> Option<u16> {
    prove_constraint_in_ctx(dag, ctx, mc).or_else(|| match mc {
        Constraint::Ule { a, b } => ctx.prove_ule_depth(dag, a, b, 4),
        Constraint::Ult { a, b } => {
            if let Some(ma) = ctx.tight_const_max_of(dag, a) {
                let ma_n = dag.const_u64(ma);
                let _ = ctx.prove_ule(dag, a, ma_n);
            }
            ctx.prove_ult(dag, a, b)
        }
        Constraint::NoOverflowAdd { .. } | Constraint::RegionValid { .. } => bind_info
            .and_then(|bi| try_no_ovf_or_region_valid_via_binds(dag, ctx, caller_regions, bi, mc)),
        Constraint::Disjoint { b1, l1, b2, l2 } => {
            try_disjoint_const_bases_bounded_order(dag, ctx, b1, l1, b2, l2)
                .or_else(|| {
                    let rev = try_disjoint_const_bases_bounded_order(dag, ctx, b2, l2, b1, l1)?;
                    ctx.try_emit(
                        dag,
                        mc,
                        ProofRule::DisjointRule {
                            p1: rev,
                            p2: None,
                            p3: None,
                            p4: None,
                            p5: None,
                        },
                    )
                })
                .or_else(|| {
                    try_disjoint_via_enclosing_region(dag, ctx, caller_regions, b1, l1, b2, l2)
                })
                .or_else(|| {
                    let rev = try_disjoint_via_enclosing_region(
                        dag,
                        ctx,
                        caller_regions,
                        b2,
                        l2,
                        b1,
                        l1,
                    )?;
                    ctx.try_emit(
                        dag,
                        mc,
                        ProofRule::DisjointRule {
                            p1: rev,
                            p2: None,
                            p3: None,
                            p4: None,
                            p5: None,
                        },
                    )
                })
        }
        _ => None,
    })
}

fn extract_caller_word_node(dag: &mut SymDag, bytes: &[AbsByte], wb: usize) -> Option<u16> {
    if wb == 8 {
        let mut b8 = [AbsByte::Secret; 8];
        b8.copy_from_slice(&bytes[..8]);
        return raw_word_node_w64_from_word(dag, AbsWord { bytes: b8 });
    }
    if let AbsByte::PubExpr {
        node: hn,
        byte_idx: 0,
    } = bytes[0]
    {
        if (1..wb).all(|k| {
            bytes[k]
                == (AbsByte::PubExpr {
                    node: hn,
                    byte_idx: k as u8,
                })
        }) {
            return Some(hn);
        }
    }
    if bytes[..wb].iter().all(|b| matches!(b, AbsByte::Const(_))) {
        let mut v = 0u64;
        for (k, b) in bytes[..wb].iter().enumerate() {
            if let AbsByte::Const(c) = *b {
                v |= (c as u64) << (8 * k);
            }
        }
        return Some(dag.const_u64(v));
    }
    let mut b8 = [AbsByte::Const(0); 8];
    b8[..wb].copy_from_slice(&bytes[..wb]);
    raw_word_node_w64_from_word(dag, AbsWord { bytes: b8 })
}

#[allow(clippy::too_many_arguments)]
fn build_dynamic_region_bind(
    caller_dag: &mut SymDag,
    caller_ctx: &mut ProofCtx,
    hr: u8,
    h_reg: MemRegionSpec,
    caller_ptr: u16,
    cl_caller: u16,
    const_off_opt: Option<u32>,
    dyn_off_opt: Option<u16>,
) -> Result<CalleeRegionBind, String> {
    if let Some(c_off) = const_off_opt {
        let exact_ptr_caller = if c_off == 0 {
            h_reg.base_node
        } else {
            caller_dag.addr_offset(h_reg.base_node, c_off as u64)
        };
        let base_eq_step = if c_off == 0 {
            if caller_ptr == h_reg.base_node {
                None
            } else {
                Some(
                    caller_ctx
                        .prove_eq(caller_dag, caller_ptr, h_reg.base_node)
                        .ok_or_else(|| "base eq failed at c_off=0".to_string())?,
                )
            }
        } else if exact_ptr_caller == caller_ptr {
            None
        } else {
            Some(
                caller_ctx
                    .prove_eq(caller_dag, exact_ptr_caller, caller_ptr)
                    .ok_or_else(|| format!("base eq failed at c_off={c_off:#x}"))?,
            )
        };

        let (sub_off_node, sub_end_add_node, end_no_ovf_step, end_bound_step) =
            if let (Some(cl_v), Some(hl_v)) = (
                caller_dag.const_of(cl_caller),
                caller_dag.const_of(h_reg.len_node),
            ) {
                if cl_v > hl_v || (c_off as u64) > hl_v - cl_v {
                    return Err(format!(
                        "constant region overflow: {c_off} + {cl_v} > {hl_v}"
                    ));
                }
                (None, 0u16, None, None)
            } else if c_off == 0 && cl_caller == h_reg.len_node {
                (None, 0u16, None, None)
            } else if c_off == 0 {
                let bs = caller_ctx
                    .prove_ule_depth(caller_dag, cl_caller, h_reg.len_node, 4)
                    .ok_or_else(|| "length Ule(cl, hl) failed at c_off=0".to_string())?;
                (None, 0u16, None, Some(bs))
            } else {
                let off_cn = caller_dag.const_u64(c_off as u64);
                let end_add = caller_dag.alu_val(Width::W64, AluOp::Add, off_cn, cl_caller);
                let nos = caller_ctx
                    .prove_no_overflow_add_depth(caller_dag, off_cn, cl_caller, 3)
                    .ok_or_else(|| "sub-region NoOverflowAdd(c_off, cl) failed".to_string())?;
                let bs = caller_ctx
                    .prove_ule_depth(caller_dag, end_add, h_reg.len_node, 4)
                    .ok_or_else(|| "sub-region Ule(c_off + cl, hl) failed".to_string())?;
                (Some(off_cn), end_add, Some(nos), Some(bs))
            };
        Ok(CalleeRegionBind {
            caller_region_idx: hr,
            const_sub_off: Some(c_off),
            sub_off_node,
            sub_base_add_node: exact_ptr_caller,
            base_eq_step,
            sub_end_add_node,
            end_no_ovf_step,
            end_bound_step,
            sub_stride_slot: None,
        })
    } else if let Some(dyn_off) = dyn_off_opt {
        let sub_base_add = caller_dag.alu_val(Width::W64, AluOp::Add, h_reg.base_node, dyn_off);
        let base_eq_step = if caller_ptr == sub_base_add {
            None
        } else {
            Some(
                caller_ctx
                    .prove_eq(caller_dag, caller_ptr, sub_base_add)
                    .ok_or_else(|| "dyn ptr base eq failed".to_string())?,
            )
        };
        let sub_end_add = caller_dag.alu_val(Width::W64, AluOp::Add, dyn_off, cl_caller);
        let nos = caller_ctx
            .prove_no_overflow_add_depth(caller_dag, dyn_off, cl_caller, 3)
            .ok_or_else(|| "dyn sub-region NoOverflowAdd failed".to_string())?;
        let bs = caller_ctx
            .prove_ule_depth(caller_dag, sub_end_add, h_reg.len_node, 4)
            .ok_or_else(|| "dyn sub-region Ule failed".to_string())?;
        let sub_stride_slot = if matches!(
            h_reg.default_class,
            RegionDefault::StridedSecretRanges { .. } | RegionDefault::StridedPubPrefix { .. }
        ) {
            if let Some(const_cl) = caller_dag.const_of(cl_caller)
                && const_cl > 0
            {
                let (s_try, n_try) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                match caller_ctx.try_infer_mem_stride_slot(caller_dag, h_reg, dyn_off, const_cl) {
                    Some(ss)
                        if check_stride_slot_at_off_node(
                            &caller_dag.nodes,
                            caller_dag.num_vars,
                            &caller_ctx.steps,
                            dyn_off,
                            const_cl,
                            ss,
                        ) =>
                    {
                        Some(ss)
                    }
                    _ => {
                        caller_ctx.rollback_to(caller_dag, s_try, n_try);
                        None
                    }
                }
            } else {
                None
            }
        } else {
            None
        };
        Ok(CalleeRegionBind {
            caller_region_idx: hr,
            const_sub_off: None,
            sub_off_node: Some(dyn_off),
            sub_base_add_node: sub_base_add,
            base_eq_step,
            sub_end_add_node: sub_end_add,
            end_no_ovf_step: Some(nos),
            end_bound_step: Some(bs),
            sub_stride_slot,
        })
    } else {
        Err("neither const_off nor dyn_off available".to_string())
    }
}

// ============================================================================
// Declared Exit Spec Enforcement (`enforce_declared_exit_spec`)
// ============================================================================

fn validate_entry_cert_against_spec(
    cert: &OwnedFuncCert,
    spec: &DeclaredFnSpec,
) -> Result<(), String> {
    let efn = spec.entry_func_node_len as usize;
    if cert.entry_rip != spec.entry_rip
        || cert.num_func_vars != spec.num_func_vars
        || cert.entry_func_node_len != spec.entry_func_node_len
        || cert.ret_addr_node != spec.ret_addr_node
        || cert.func_nodes.len() < efn
        || cert.func_nodes[..efn] != spec.func_nodes[..efn]
        || cert.preconditions != spec.preconditions
        || cert.regions != spec.regions
        || cert.region_invs != spec.region_invs
        || cert.entry_core != spec.entry_core
        || cert.entry_overrides != spec.entry_overrides
    {
        return Err(format!(
            "module `{}` entry cert diverged from declared FnSpec",
            spec.name
        ));
    }
    Ok(())
}

fn build_block_dag_and_ctx(blk: &OwnedBlockCert) -> (SymDag, ProofCtx) {
    let mut dag = SymDag::from_nodes(blk.num_vars, blk.nodes.clone());
    let mut steps_with_premises = blk.steps.clone();
    let old_step_len = steps_with_premises.len();
    for (ai, &c) in blk.assumptions.iter().enumerate() {
        if !steps_with_premises.iter().any(|st| st.out == c) {
            steps_with_premises.push(VerifiedStep {
                rule: ProofRule::Premise { idx: ai as u16 },
                out: c,
            });
        }
    }
    let mut ctx = ProofCtx::with_existing_steps(blk.assumptions.clone(), steps_with_premises);
    if ctx.steps.len() > old_step_len {
        ctx.saturate_from(&mut dag, old_step_len);
    }
    (dag, ctx)
}

fn apply_declared_exit_spec_fields(cert: &mut OwnedFuncCert, spec: &DeclaredFnSpec) {
    cert.num_exit_vars = spec.num_exit_vars;
    cert.func_nodes = spec.func_nodes.clone();
    cert.postconditions = spec.postconditions.clone();
    cert.exit_core = spec.exit_core;
    cert.exit_overrides = spec.exit_overrides.clone();
    cert.alt_exit = spec.alt_exit.clone();
    // Ensure M2 stack lower/upper `Ule` premises are materialized in `cert.precond_steps`
    // for frozen `uws_x86_ct::symbolic::safety_cfi::check_m2_func_stack_ok`.
    if let Some(sb_node) = cert.regions.first().map(|r| r.base_node) {
        for (pi, c) in cert.preconditions.iter().enumerate() {
            if let Constraint::Ule { a, b } = *c {
                if (a == sb_node || b == sb_node)
                    && !cert.precond_steps.iter().any(|st| st.out == *c)
                {
                    cert.precond_steps.push(VerifiedStep {
                        rule: ProofRule::Premise { idx: pi as u16 },
                        out: *c,
                    });
                }
            }
        }
    }
}

/// Re-target every `Ret` block of a certified `OwnedFuncCert` so that it proves `spec`'s EXACT
/// declared exit specification (`num_exit_vars`, `func_nodes`, `postconditions`, `exit_core`,
/// `exit_overrides`, `alt_exit`). Fails closed if ANY return site violates the declared contract!
pub fn enforce_declared_exit_spec(
    cert: &mut OwnedFuncCert,
    spec: &DeclaredFnSpec,
    pe: &PeSections,
) -> Result<(), String> {
    enforce_declared_exit_spec_with_release(cert, None, spec, pe, &[])
}

/// Unified exit-contract enforcer for both base (M2) and release-overlay (M3) certificates.
/// When `m3_cert` is `Some`, also replays release points, `PubMemRange` operations, and discharges
/// `exit_pub_ranges` / `alt_exit_pub_ranges` & `exit_ranges` against `spec`.
pub fn enforce_declared_exit_spec_with_release(
    cert: &mut OwnedFuncCert,
    mut m3_cert: Option<&mut OwnedFuncReleaseCert>,
    spec: &DeclaredFnSpec,
    pe: &PeSections,
    rps: &[ReleasePointSpec],
) -> Result<(), String> {
    validate_entry_cert_against_spec(cert, spec)?;
    if let Some(m3) = m3_cert.as_deref() {
        if cert.blocks.len() != m3.blocks.len() {
            return Err(format!(
                "module `{}` M3 block count {} != FuncCert block count {}",
                spec.name,
                m3.blocks.len(),
                cert.blocks.len()
            ));
        }
        if m3.entry_pub_ranges != spec.entry_pub_ranges {
            return Err(format!(
                "module `{}` M3 entry_pub_ranges diverged from declared FnSpec",
                spec.name
            ));
        }
    }

    let is_m3 = m3_cert.is_some();
    for bi in 0..cert.blocks.len() {
        let blk = &mut cert.blocks[bi];
        let new_rsp_node = match blk.term {
            OwnedTermCert::Ret(ref rc) => rc.new_rsp_node,
            _ => continue,
        };
        let mut m3_blk = m3_cert.as_deref_mut().map(|m| &mut m.blocks[bi]);

        let mut core = blk.entry_core;
        let mut ov_buf = vec![
            TrackedMemByte {
                region_idx: 0,
                off: 0,
                val: AbsByte::Secret,
            };
            MAX_OVERRIDES
        ];
        let mut ov_len = blk.entry_overrides.len();
        ov_buf[..ov_len].copy_from_slice(&blk.entry_overrides);
        let mut cur_var = blk.num_entry_vars;

        let mut pub_ranges = [PubMemRange {
            region_idx: 0,
            off_node: 0,
            len_node: 0,
        }; MAX_PUB_RANGES];
        let mut pr_len = 0usize;
        let mut var_bounds = [0u16; MAX_BLOCK_NODES];
        let bctx = StepBlockCtx {
            num_entry_vars: blk.num_entry_vars,
            fresh_vars: &blk.fresh_vars,
            region_invs: &cert.region_invs,
        };

        if let Some(mb) = m3_blk.as_deref() {
            if blk.inst_hints.len() != mb.inst_certs.len() {
                return Err(format!(
                    "{} block[{bi}]: inst_hints len {} != inst_certs len {}",
                    spec.name,
                    blk.inst_hints.len(),
                    mb.inst_certs.len()
                ));
            }
            if blk.nodes.len() > MAX_BLOCK_NODES {
                return Err(format!(
                    "{} block[{bi}]: node count {} exceeds MAX_BLOCK_NODES {MAX_BLOCK_NODES}",
                    spec.name,
                    blk.nodes.len()
                ));
            }
            if mb.entry_pub_ranges.len() > MAX_PUB_RANGES {
                return Err(format!(
                    "{} block[{bi}]: entry_pub_ranges len {} exceeds MAX_PUB_RANGES {MAX_PUB_RANGES}",
                    spec.name,
                    mb.entry_pub_ranges.len()
                ));
            }
            if !compute_node_var_bounds_exec(&blk.nodes, blk.num_vars, &mut var_bounds) {
                return Err(format!(
                    "{} block[{bi}]: compute_node_var_bounds_exec failed",
                    spec.name
                ));
            }
            pr_len = mb.entry_pub_ranges.len();
            pub_ranges[..pr_len].copy_from_slice(&mb.entry_pub_ranges);
        }

        for (idx, hint) in blk.inst_hints.iter().enumerate() {
            if let Some(mb) = m3_blk.as_deref() {
                let m3_inst = &mb.inst_certs[idx];
                if !check_releases_at_rip_exec(
                    &blk.nodes,
                    blk.num_vars,
                    &cert.regions,
                    &blk.steps,
                    pe.rdata_base,
                    &pe.rdata,
                    &mut core,
                    &ov_buf,
                    ov_len,
                    &mut pub_ranges,
                    &mut pr_len,
                    bctx,
                    &mut cur_var,
                    &var_bounds,
                    rps,
                    &m3_inst.releases,
                ) {
                    return Err(format!(
                        "{} block[{bi}] inst[{idx}]: M3 pre-release replay failed during declared-exit enforcement",
                        spec.name
                    ));
                }
                let (inst, inst_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
                let mut bound_load: Option<FreshLoadBind> = None;
                let mut used_pub_r_idx: Option<u8> = None;
                let m3_inst_ref = m3_inst.as_ref();
                if !step_m3_inst_exec(
                    &blk.nodes,
                    blk.num_vars,
                    &cert.regions,
                    &blk.steps,
                    pe.rdata_base,
                    &pe.rdata,
                    &mut core,
                    &mut ov_buf,
                    &mut ov_len,
                    &mut pub_ranges,
                    &mut pr_len,
                    bctx,
                    &mut cur_var,
                    &var_bounds,
                    &mut bound_load,
                    &mut used_pub_r_idx,
                    inst,
                    inst_len as u64,
                    hint,
                    &m3_inst_ref,
                ) {
                    return Err(format!(
                        "{} block[{bi}] inst[{idx}]: M3 step replay failed during declared-exit enforcement",
                        spec.name
                    ));
                }
            } else {
                let (inst, inst_len) = decode_at_rip(pe.code_base, &pe.code, core.rip)?;
                if let Some(prom) = hint.st_promote {
                    crate::contracts::rsp_bounds::replay_apply_st_promote(
                        &mut core,
                        &mut cur_var,
                        prom,
                    );
                }
                let mut bound_load: Option<FreshLoadBind> = None;
                let is_st_hw_rng = matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. })
                    && hint.res_hi_node.is_some();
                let ok = if is_st_hw_rng {
                    step_sym_hw_rng_single_trace(
                        &blk.nodes,
                        blk.num_vars,
                        &cert.regions,
                        &blk.steps,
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
                        &blk.nodes,
                        blk.num_vars,
                        &cert.regions,
                        &blk.steps,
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
                        &blk.nodes,
                        blk.num_vars,
                        &cert.regions,
                        &blk.steps,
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
                    return Err(format!(
                        "{} block[{bi}] inst[{idx}]: replay failed during declared-exit enforcement",
                        spec.name
                    ));
                }
            }
        }

        if let Some(mb) = m3_blk.as_deref() {
            if !check_releases_at_rip_exec(
                &blk.nodes,
                blk.num_vars,
                &cert.regions,
                &blk.steps,
                pe.rdata_base,
                &pe.rdata,
                &mut core,
                &ov_buf,
                ov_len,
                &mut pub_ranges,
                &mut pr_len,
                bctx,
                &mut cur_var,
                &var_bounds,
                rps,
                &mb.term_releases,
            ) {
                return Err(format!(
                    "{} block[{bi}]: M3 term_releases replay failed at Ret @ {:#x} during declared-exit enforcement",
                    spec.name, core.rip
                ));
            }
            for &op in &mb.term_pub_range_ops {
                match op {
                    PubRangeOp::Merge {
                        idx_a,
                        idx_b,
                        new_off_node,
                        new_len_node,
                        ..
                    } => {
                        let ia = idx_a as usize;
                        let ib = idx_b as usize;
                        if ia >= pr_len || ib >= pr_len || ia == ib {
                            return Err(format!(
                                "{} block[{bi}]: invalid M3 Ret Merge op ({ia}, {ib}, pr_len={pr_len})",
                                spec.name
                            ));
                        }
                        let new_pr = PubMemRange {
                            region_idx: pub_ranges[ia].region_idx,
                            off_node: new_off_node,
                            len_node: new_len_node,
                        };
                        pub_ranges[ia] = new_pr;
                        let last = pr_len - 1;
                        if ib != last {
                            pub_ranges[ib] = pub_ranges[last];
                        }
                        pr_len = last;
                    }
                    PubRangeOp::PromoteOvs {
                        region_idx,
                        new_off_node,
                        new_len_node,
                        ..
                    } => {
                        if pr_len >= MAX_PUB_RANGES {
                            return Err(format!(
                                "{} block[{bi}]: M3 Ret PromoteOvs exceeded MAX_PUB_RANGES",
                                spec.name
                            ));
                        }
                        pub_ranges[pr_len] = PubMemRange {
                            region_idx,
                            off_node: new_off_node,
                            len_node: new_len_node,
                        };
                        pr_len += 1;
                    }
                }
            }
        }

        // Apply `ret` pop: RSP becomes `new_rsp_node`.
        let mut post_ret_core = core;
        write_reg_local(
            &mut post_ret_core.regs,
            REG_RSP,
            Width::W64,
            true,
            abs_word_from_node(new_rsp_node),
        );
        post_ret_core.rip = 0;
        let post_ret_ovs = &ov_buf[..ov_len];
        let active_prs = &pub_ranges[..pr_len];

        let (mut dag, mut ctx) = build_block_dag_and_ctx(blk);
        let (s0, n0) = (ctx.steps.len(), dag.nodes.len());
        let try_exit = |use_alt: bool, dag: &mut SymDag, ctx: &mut ProofCtx| {
            let (ev, enm, full_nm, pp, re, fe, oe) = try_discharge_declared_ret_with_nm(
                dag,
                ctx,
                spec,
                use_alt,
                &post_ret_core,
                post_ret_ovs,
            )?;
            if !is_m3 {
                return Ok::<_, String>((ev, enm, pp, re, fe, oe, Vec::new(), Vec::new()));
            }
            let target_prs = if use_alt {
                &spec.alt_exit_pub_ranges
            } else {
                &spec.exit_pub_ranges
            };
            let (exit_ranges, extra_ops) = if target_prs.is_empty() {
                (Vec::new(), Vec::new())
            } else {
                match build_secrecy_edge_range_maps(dag, ctx, &full_nm, active_prs, target_prs) {
                    Ok(maps) => (maps, Vec::new()),
                    Err(orig_err) => {
                        let (s_fb, n_fb) = (ctx.steps.len(), dag.nodes.len());
                        let mut cur_prs_vec = active_prs.to_vec();
                        let mut extra_ops: Vec<PubRangeOp> = Vec::new();
                        let mut seen_ridxs: Vec<u8> = Vec::new();
                        let cur_var_bound = dag.num_vars;
                        for tpr in target_prs {
                            let want_off = full_nm
                                .get(tpr.off_node as usize)
                                .and_then(|&n| dag.const_of(n));
                            let want_len = full_nm
                                .get(tpr.len_node as usize)
                                .and_then(|&n| dag.const_of(n));
                            try_synthesize_b4b_promote_ovs(
                                dag,
                                ctx,
                                &cert.regions,
                                post_ret_ovs,
                                &mut cur_prs_vec,
                                &mut extra_ops,
                                tpr.region_idx,
                                want_off,
                                want_len,
                            );
                        }
                        for tpr in target_prs {
                            if seen_ridxs.contains(&tpr.region_idx) {
                                continue;
                            }
                            seen_ridxs.push(tpr.region_idx);
                            try_synthesize_b4a_merge_region(
                                dag,
                                ctx,
                                &cert.regions,
                                cur_var_bound,
                                &mut cur_prs_vec,
                                &mut extra_ops,
                                tpr.region_idx,
                            );
                        }
                        if !extra_ops.is_empty() {
                            match build_secrecy_edge_range_maps(
                                dag,
                                ctx,
                                &full_nm,
                                &cur_prs_vec,
                                target_prs,
                            ) {
                                Ok(maps) => (maps, extra_ops),
                                Err(_) => {
                                    ctx.rollback_to(dag, s_fb, n_fb);
                                    return Err(orig_err);
                                }
                            }
                        } else {
                            ctx.rollback_to(dag, s_fb, n_fb);
                            return Err(orig_err);
                        }
                    }
                }
            };
            Ok::<_, String>((ev, enm, pp, re, fe, oe, exit_ranges, extra_ops))
        };

        let (
            use_alt,
            extra_vs,
            extra_nm,
            post_proofs,
            reg_eqs,
            flag_eqs,
            ov_eqs,
            exit_ranges,
            extra_ops,
        ) = match try_exit(false, &mut dag, &mut ctx) {
            Ok((ev, enm, pp, re, fe, oe, er, ops)) => (false, ev, enm, pp, re, fe, oe, er, ops),
            Err(pri_err) => {
                if spec.alt_exit.is_some() {
                    ctx.rollback_to(&mut dag, s0, n0);
                    match try_exit(true, &mut dag, &mut ctx) {
                        Ok((ev, enm, pp, re, fe, oe, er, ops)) => {
                            (true, ev, enm, pp, re, fe, oe, er, ops)
                        }
                        Err(alt_err) => {
                            return Err(format!(
                                "{} Ret block[{bi}] @ {:#x} violates declared{}exit contract: primary=({pri_err}); alt=({alt_err})",
                                spec.name,
                                core.rip,
                                if is_m3 { " M3 " } else { " " }
                            ));
                        }
                    }
                } else {
                    return Err(format!(
                        "{} Ret block[{bi}] @ {:#x} violates declared{}exit contract: {pri_err}",
                        spec.name,
                        core.rip,
                        if is_m3 { " M3 " } else { " " }
                    ));
                }
            }
        };

        blk.nodes = dag.nodes;
        blk.steps = ctx.steps;
        let OwnedTermCert::Ret(ref mut rc) = blk.term else {
            unreachable!();
        };
        rc.use_alt_exit = use_alt;
        rc.exit_extra_var_subst = extra_vs;
        rc.exit_extra_node_map = extra_nm;
        rc.exit_postcond_proofs = post_proofs;
        rc.exit_reg_eq_steps = reg_eqs;
        rc.exit_flag_eq_steps = flag_eqs;
        rc.exit_ov_eq_steps = ov_eqs;
        if let Some(mb) = m3_blk.as_deref_mut() {
            mb.term_pub_range_ops.extend(extra_ops);
            mb.exit_ranges = exit_ranges;
        }
    }

    apply_declared_exit_spec_fields(cert, spec);
    if let Some(m3) = m3_cert.as_deref_mut() {
        m3.exit_pub_ranges = spec.exit_pub_ranges.clone();
        m3.alt_exit_pub_ranges = spec.alt_exit_pub_ranges.clone();
    }
    Ok(())
}

/// Backward-compatible wrapper name removed in favor of `enforce_declared_exit_spec_with_release`.

// (dead wrapper `try_discharge_declared_ret` removed — callers use `try_discharge_declared_ret_with_nm`)

#[allow(clippy::type_complexity)]
fn try_discharge_declared_ret_with_nm(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    spec: &DeclaredFnSpec,
    use_alt: bool,
    post_ret_core: &SymCoreState,
    post_ret_ovs: &[TrackedMemByte],
) -> Result<
    (
        Vec<u16>,
        Vec<u16>,
        Vec<u16>,
        Vec<u16>,
        [Option<u16>; 128],
        [Option<u16>; 8],
        Vec<Option<u16>>,
    ),
    String,
> {
    let (target_ec, target_eo, target_posts): (SymCoreState, &[TrackedMemByte], &[Constraint]) =
        if use_alt {
            let alt = spec
                .alt_exit
                .as_ref()
                .ok_or_else(|| "no alt_exit declared".to_string())?;
            (alt.exit_core, &alt.exit_overrides, &alt.postconditions)
        } else {
            (spec.exit_core, &spec.exit_overrides, &spec.postconditions)
        };

    let efn = spec.entry_func_node_len as usize;
    let extra_vars = (spec.num_exit_vars - spec.num_func_vars) as usize;
    let has_extra = extra_vars > 0 || spec.func_nodes.len() > efn;

    let mut extra_subst: Vec<Option<u16>> = vec![None; extra_vars];
    let bind_exit_var = |extra_subst: &mut [Option<u16>],
                         dag: &mut SymDag,
                         ctx: &mut ProofCtx,
                         cn: u16,
                         blk_node: u16|
     -> Result<(), String> {
        if let Some(&SymNode::Var(v)) = spec.func_nodes.get(cn as usize) {
            if v >= spec.num_func_vars {
                let ei = (v - spec.num_func_vars) as usize;
                match extra_subst[ei] {
                    None => extra_subst[ei] = Some(blk_node),
                    Some(prev) => {
                        if prev != blk_node && ctx.prove_eq(dag, prev, blk_node).is_none() {
                            return Err(format!("conflicting witness for exit Var({v})"));
                        }
                    }
                }
            }
        }
        Ok(())
    };

    // Match exit register words to bind existential exit variables `num_func_vars..num_exit_vars`.
    for reg in 0..16usize {
        let base = reg * 8;
        if let AbsByte::PubExpr {
            node: cn,
            byte_idx: 0,
        } = target_ec.regs[base]
        {
            if (cn as usize) >= efn {
                let mut wb = 1usize;
                while wb < 8
                    && target_ec.regs[base + wb]
                        == (AbsByte::PubExpr {
                            node: cn,
                            byte_idx: wb as u8,
                        })
                {
                    wb += 1;
                }
                let blk_n =
                    extract_zext_word_node(dag, &post_ret_core.regs[base..(base + 8)], wb)
                        .ok_or_else(|| {
                            format!(
                                "post-ret reg r{reg} ({wb}B) not public for declared exit node {cn} (bytes={:?})",
                                &post_ret_core.regs[base..(base + wb)]
                            )
                        })?;
                bind_exit_var(&mut extra_subst, dag, ctx, cn, blk_n)?;
            }
        }
    }

    // Match exit overrides to bind existential exit variables.
    let mut oi = 0usize;
    while oi < target_eo.len() {
        let ov = target_eo[oi];
        if let AbsByte::PubExpr {
            node: cn,
            byte_idx: 0,
        } = ov.val
        {
            let mut wb = 1usize;
            while oi + wb < target_eo.len() && wb < 8 {
                let nxt = target_eo[oi + wb];
                if nxt.region_idx == ov.region_idx
                    && nxt.off == ov.off + (wb as u32)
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
            if (cn as usize) >= efn {
                let mut b8 = [AbsByte::Secret; 8];
                for k in 0..wb {
                    b8[k] = lookup_override_abs_exec(
                        post_ret_ovs,
                        post_ret_ovs.len(),
                        ov.region_idx,
                        ov.off + (k as u32),
                    );
                }
                let blk_n = extract_zext_word_node(dag, &b8, wb).ok_or_else(|| {
                    format!(
                        "post-ret override (r={}, off={:#x}, {wb}B) not public for declared exit node {cn}",
                        ov.region_idx, ov.off
                    )
                })?;
                bind_exit_var(&mut extra_subst, dag, ctx, cn, blk_n)?;
            }
            oi += wb;
        } else {
            oi += 1;
        }
    }

    // Any existential exit var unused on this branch (e.g. `ev_val` on `alt_exit` = `None`)
    // binds cleanly to `Const(0)`.
    let zero_n = dag.const_u64(0);
    let extra_vs: Vec<u16> = extra_subst
        .into_iter()
        .map(|o| o.unwrap_or(zero_n))
        .collect();

    let (exit_extra_var_subst, exit_extra_node_map, full_nm) = if !has_extra {
        (
            Vec::new(),
            Vec::new(),
            (0..spec.func_nodes.len() as u16).collect::<Vec<u16>>(),
        )
    } else {
        let mut full_nm: Vec<u16> = (0..efn as u16).collect();
        let mut extra_nm = Vec::with_capacity(spec.func_nodes.len() - efn);
        for &sn in &spec.func_nodes[efn..] {
            let mapped =
                map_and_intern_exit_node(dag, sn, spec.num_func_vars, &extra_vs, &full_nm)?;
            extra_nm.push(mapped);
            full_nm.push(mapped);
        }
        (extra_vs, extra_nm, full_nm)
    };

    let mut exit_postcond_proofs = Vec::with_capacity(target_posts.len());
    for &pc in target_posts {
        let mpc = map_constraint_exec(pc, &full_nm);
        let step = prove_mapped_constraint_strong(dag, ctx, &[], None, mpc).ok_or_else(|| {
            format!("declared postcondition {pc:?} (mapped {mpc:?}) could not be proven")
        })?;
        exit_postcond_proofs.push(step);
    }

    let mut exit_reg_eq_steps = [None; 128];
    for i in 0..128usize {
        exit_reg_eq_steps[i] = prove_abs_byte_embed_subsumes(
            dag,
            ctx,
            target_ec.regs[i],
            &full_nm,
            post_ret_core.regs[i],
        )
        .map_err(|_| {
            format!(
                "exit reg byte {i} mismatch (expected {:?}, got {:?})",
                target_ec.regs[i], post_ret_core.regs[i]
            )
        })?;
    }

    let exit_flag_eq_steps = [
        prove_abs_flag_embed_subsumes(
            dag,
            ctx,
            target_ec.flags.cf,
            &full_nm,
            post_ret_core.flags.cf,
        )
        .map_err(|_| "exit cf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            dag,
            ctx,
            target_ec.flags.pf,
            &full_nm,
            post_ret_core.flags.pf,
        )
        .map_err(|_| "exit pf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            dag,
            ctx,
            target_ec.flags.af,
            &full_nm,
            post_ret_core.flags.af,
        )
        .map_err(|_| "exit af mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            dag,
            ctx,
            target_ec.flags.zf,
            &full_nm,
            post_ret_core.flags.zf,
        )
        .map_err(|_| "exit zf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            dag,
            ctx,
            target_ec.flags.sf,
            &full_nm,
            post_ret_core.flags.sf,
        )
        .map_err(|_| "exit sf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            dag,
            ctx,
            target_ec.flags.of,
            &full_nm,
            post_ret_core.flags.of,
        )
        .map_err(|_| "exit of mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            dag,
            ctx,
            target_ec.flags.df,
            &full_nm,
            post_ret_core.flags.df,
        )
        .map_err(|_| "exit df mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            dag,
            ctx,
            target_ec.flags.if_flag,
            &full_nm,
            post_ret_core.flags.if_flag,
        )
        .map_err(|_| "exit if_flag mismatch".to_string())?,
    ];

    let mut exit_ov_eq_steps = Vec::with_capacity(target_eo.len());
    for ov in target_eo {
        let src_b =
            lookup_override_abs_exec(post_ret_ovs, post_ret_ovs.len(), ov.region_idx, ov.off);
        let step =
            prove_abs_byte_embed_subsumes(dag, ctx, ov.val, &full_nm, src_b).map_err(|_| {
                format!(
                    "exit override mismatch at r={} off={:#x}",
                    ov.region_idx, ov.off
                )
            })?;
        exit_ov_eq_steps.push(step);
    }

    Ok((
        exit_extra_var_subst,
        exit_extra_node_map,
        full_nm,
        exit_postcond_proofs,
        exit_reg_eq_steps,
        exit_flag_eq_steps,
        exit_ov_eq_steps,
    ))
}

fn extract_zext_word_node(dag: &mut SymDag, bytes: &[AbsByte], wb: usize) -> Option<u16> {
    if wb == 8 {
        let mut b8 = [AbsByte::Secret; 8];
        b8.copy_from_slice(&bytes[..8]);
        if let Some(n) = raw_word_node_w64_from_word(dag, AbsWord { bytes: b8 }) {
            return Some(n);
        }
        // Handle zero-extended 1/2/4-byte public values in 64-bit register.
        if let AbsByte::PubExpr {
            node: n0,
            byte_idx: 0,
        } = b8[0]
        {
            for k in [1usize, 2, 4] {
                if (1..k).all(|j| {
                    b8[j]
                        == (AbsByte::PubExpr {
                            node: n0,
                            byte_idx: j as u8,
                        })
                }) && (k..8).all(|j| b8[j] == AbsByte::Const(0))
                {
                    let mut pb = [AbsBytePub::Const(0); 8];
                    for j in 0..k {
                        pb[j] = AbsBytePub::SymByte {
                            node: n0,
                            byte_idx: j as u8,
                        };
                    }
                    return Some(dag.pack_bytes(pb));
                }
            }
        }
        None
    } else {
        extract_caller_word_node(dag, bytes, wb)
    }
}

fn map_and_intern_exit_node(
    dag: &mut SymDag,
    sn: SymNode,
    num_func_vars: u16,
    extra_vs: &[u16],
    full_nm: &[u16],
) -> Result<u16, String> {
    match sn {
        SymNode::Var(v) => {
            if v >= num_func_vars {
                Ok(extra_vs[(v - num_func_vars) as usize])
            } else {
                Ok(dag.var(v))
            }
        }
        SymNode::Const(c) => Ok(dag.const_u64(c)),
        SymNode::AluVal {
            bin_op,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
        } => Ok(dag.alu_val(w, bin_op, full_nm[a as usize], full_nm[b as usize])),
        SymNode::AddrVal {
            base,
            index,
            scale,
            disp,
            mask,
        } => Ok(dag.intern(SymNode::AddrVal {
            base: base.map(|x| full_nm[x as usize]),
            index: index.map(|x| full_nm[x as usize]),
            scale,
            disp,
            mask,
        })),
        other => Err(format!("unsupported extra exit node {other:?}")),
    }
}
