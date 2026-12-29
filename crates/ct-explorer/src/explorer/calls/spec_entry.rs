//! Callee entry invariants, overrides, `PubMemRange`s, and signature/shape keys.

use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn finish_spec_entry(
    env: &CalleeSpecEnv<'_>,
    st: CalleeSpecRegions,
    refinements: Option<&[RegionRefinement]>,
    _vcs_mask: u16,
    generalize_consts: bool,
    _allow_pub_span_trim: bool,
    caller_dag: &mut SymDag,
    caller_ctx: &mut ProofCtx,
) -> Result<CalleeSpecOutput, String> {
    let CalleeSpecEnv {
        caller_name: _,
        caller_regions,
        post_push_core,
        post_push_ovs,
        caller_prs,
        target,
        s_hr: _,
        c_off_ret: _,
        ret_addr_const_node: _,
        caller_stack_reg: _,
        is_chkstk,
        c_off_args: _,
        live_in_regs: _,
        all_arg_nodes: _,
        reg_arg_nodes,
        sub_reg_arg_nodes: _,
        stack_qword_args,
        arg_win_len: _,
        static_const_regions,
        stack_param_floor: _,
        ptr_infos,
        folded_ro_subslices: _,
        post_push_ov_map,
        base_caller_nodes,
        scalar_cache,
        caller_region_invs_snap,
        m2_stack_top,
        is_probestack: _,
        m2_est_budget: _,
        is_m3,
        target_uses_simd,
        target_is_pub_simd,
        target_sym,
    } = *env;
    let CalleeSpecRegions {
        mut c_dag,
        mut var_subst,
        c_ret_node,
        mut c_preconds,
        c_regions,
        region_binds,
        c_entry_regs,
        ptr_callee_nodes,
        c_arg_win_len,
        first_dyn_cr,
        mut scalar_vars,
        mut dyn_cap_vars,
        mut gen_const_vars,
        folded_sub_map,
        mut mapped_cache,
    } = st;
    let reg2_needed = refinements
        .and_then(|rs| rs.get(2))
        .and_then(|re| re.needed_pub_offs.as_deref());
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
    let mut c_region_invs: Vec<RegionValInv> = Vec::new();
    for inv in caller_region_invs_snap {
        for (owner_cr, b) in region_binds.iter().enumerate() {
            if b.caller_region_idx != inv.region_idx {
                continue;
            }
            if !region_uses_overrides_exec(c_regions[owner_cr].kind)
                || matches!(c_regions[owner_cr].kind, RegionKind::StackFrame)
                || c_regions[owner_cr].is_dma
            {
                continue;
            }
            let projected_range: Option<(u32, u32)> = if b.const_sub_off == Some(0) {
                Some((inv.start_off, inv.end_off))
            } else if let Some(c_off) = b.const_sub_off {
                if matches!(inv.kind, RegionValInvKind::WordRange { .. })
                    && inv.start_off <= c_off
                    && (c_off - inv.start_off) % inv.stride == 0
                    && (c_off as u64) + (inv.stride as u64) <= (inv.end_off as u64)
                    && c_dag
                        .const_of(c_regions[owner_cr].len_node)
                        .is_some_and(|cl| {
                            cl >= (inv.stride as u64)
                                && cl <= (inv.stride as u64) + (inv.field_off as u64)
                        })
                {
                    Some((0, inv.stride))
                } else {
                    None
                }
            } else if let Some(ss) = b.sub_stride_slot {
                if matches!(inv.kind, RegionValInvKind::WordRange { .. })
                    && ss.field_off == 0
                    && ss.stride == inv.stride
                    && inv.start_off <= ss.start_off
                    && (ss.start_off - inv.start_off) % inv.stride == 0
                    && (ss.start_off as u128) + (ss.max_count as u128) * (ss.stride as u128)
                        <= (inv.end_off as u128)
                    && c_dag
                        .const_of(c_regions[owner_cr].len_node)
                        .is_some_and(|cl| {
                            cl >= (inv.stride as u64)
                                && cl <= (inv.stride as u64) + (inv.field_off as u64)
                        })
                {
                    Some((0, inv.stride))
                } else {
                    None
                }
            } else {
                None
            };
            let Some((start_off, end_off)) = projected_range else {
                continue;
            };
            let mapped_kind = match inv.kind {
                RegionValInvKind::WordRange { width, lo, hi } => {
                    RegionValInvKind::WordRange { width, lo, hi }
                }
                RegionValInvKind::PtrInRegion {
                    target_region,
                    min_rem_len,
                    ..
                } => {
                    if b.const_sub_off != Some(0) {
                        continue;
                    }
                    let Some(t_cr) = region_binds.iter().position(|tb| {
                        tb.caller_region_idx == target_region && tb.const_sub_off == Some(0)
                    }) else {
                        continue;
                    };
                    RegionValInvKind::PtrInRegion {
                        target_region: t_cr as u8,
                        min_rem_len,
                        min_rem_const_node: 0,
                        target_len_bound_step: 0,
                    }
                }
            };
            let cand_inv = RegionValInv {
                region_idx: owner_cr as u8,
                start_off,
                end_off,
                stride: inv.stride,
                field_off: inv.field_off,
                kind: mapped_kind,
            };
            if !uws_x86_ct::symbolic::domain::check_region_inv_default_pub_ok(
                &cand_inv,
                c_regions[owner_cr],
            ) {
                continue;
            }
            c_region_invs.push(cand_inv);
        }
    }

    let has_secret_rw = is_m3
        && c_regions.iter().skip(3).any(|r| {
            region_is_writable_exec(r.kind) && matches!(r.default_class, RegionDefault::Secret)
        });
    let mut c_entry_ovs: Vec<TrackedMemByte> = Vec::new();
    for &(off, nb, n) in stack_qword_args {
        if (off as u64) + (nb as u64) > c_arg_win_len {
            continue;
        }
        if !has_secret_rw {
            if let Some(offs) = reg2_needed {
                if !(0..(nb as u32)).any(|k| offs.binary_search(&(off + k)).is_ok()) {
                    continue;
                }
            }
        }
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
        let aw = abs_word_from_node(cn);
        for k in 0..(nb as usize) {
            c_entry_ovs.push(TrackedMemByte {
                region_idx: 2, // `StackArgRo`
                off: off + (k as u32),
                val: aw.bytes[k],
            });
        }
    }

    // Propagate active `Const` / `PubExpr` overrides inside constant-offset sub-buffers
    // (`BufferRw` / `StackArgRo`) so callees like `Sha256::update`, `TrafficKeys` helpers,
    // and Win64 indirect `&[u8]` slices receive their public struct fields!
    for (pi, entry_opt) in ptr_callee_nodes.iter().enumerate() {
        let Some(&(cr_idx, _c_ptr_n, sub_len_opt)) = entry_opt.as_ref() else {
            continue;
        };
        let Some(sub_len) = sub_len_opt else {
            continue;
        };
        if !region_uses_overrides_exec(c_regions[cr_idx as usize].kind) {
            continue;
        }
        let info = &ptr_infos[pi];
        let Some(c_off) = region_binds[cr_idx as usize].const_sub_off else {
            continue;
        };
        let ov_scan = if target_is_pub_simd {
            sub_len.min(1024)
        } else {
            sub_len.min(512)
        };
        let needed_pub_offs = refinements
            .and_then(|rs| rs.get(cr_idx as usize))
            .and_then(|re| re.needed_pub_offs.as_deref());
        let mut rel_offs: Vec<u32> = post_push_ovs
            .iter()
            .filter_map(|ov| {
                if ov.region_idx == info.hr
                    && ov.off >= c_off
                    && ((ov.off - c_off) as u64) < ov_scan
                    && needed_pub_offs
                        .is_none_or(|offs| offs.binary_search(&(ov.off - c_off)).is_ok())
                {
                    Some(ov.off - c_off)
                } else {
                    None
                }
            })
            .collect();
        rel_offs.sort_unstable();
        rel_offs.dedup();
        let mut skip_until: u32 = 0;
        for &rel_off in &rel_offs {
            if rel_off < skip_until {
                continue;
            }
            if c_entry_ovs.len() + 64 >= MAX_OVERRIDES {
                break;
            }
            // If an aligned 8-byte slot holds a zero-extended 1/2/4-byte symbolic value
            // whose packed 64-bit node has a tighter bound or equality in `caller_ctx`
            // (e.g. `movzbl ..., %ebx; test %ebx, %ebx; je ...; mov %rbx, slot`),
            // propagate the packed node as a single callee scalar so its constraints carry over.
            if rel_off % 8 == 0
                && rel_off + 8 <= (ov_scan as u32)
                && !byte_covered_by_region_inv(&c_region_invs, cr_idx, rel_off, true)
            {
                if let Some(AbsByte::PubExpr {
                    node: sn,
                    byte_idx: 0,
                }) = post_push_ov_map.get(&(info.hr, c_off + rel_off)).copied()
                {
                    let mut wb_opt: Option<usize> = None;
                    for wb in [1usize, 2, 4] {
                        let ok_low = (1..wb).all(|k| {
                            post_push_ov_map
                                .get(&(info.hr, c_off + rel_off + (k as u32)))
                                .copied()
                                == Some(AbsByte::PubExpr {
                                    node: sn,
                                    byte_idx: k as u8,
                                })
                        });
                        let ok_hi = ok_low
                            && (wb..8).all(|k| {
                                post_push_ov_map
                                    .get(&(info.hr, c_off + rel_off + (k as u32)))
                                    .copied()
                                    == Some(AbsByte::Const(0))
                            });
                        if ok_hi {
                            wb_opt = Some(wb);
                            break;
                        }
                    }
                    if let Some(wb) = wb_opt {
                        let mut pb = [uws_x86_ct::symbolic::domain::AbsBytePub::Const(0); 8];
                        for k in 0..wb {
                            pb[k] = uws_x86_ct::symbolic::domain::AbsBytePub::SymByte {
                                node: sn,
                                byte_idx: k as u8,
                            };
                        }
                        let pack_n = caller_dag.pack_bytes(pb);
                        let (eff_pack_n, _) = caller_ctx.normalize_node(caller_dag, pack_n);
                        let natural_max = (1u64 << (8 * wb)) - 1;
                        let has_extra = caller_ctx
                            .tight_const_max_of(caller_dag, eff_pack_n)
                            .is_some_and(|m| m < natural_max);
                        if has_extra {
                            let cn = map_arg_to_callee(
                                &mut c_dag,
                                &mut var_subst,
                                &mut scalar_vars,
                                &mut dyn_cap_vars,
                                &mut gen_const_vars,
                                true,
                                caller_dag,
                                caller_ctx,
                                pack_n,
                            );
                            for k in 0..8usize {
                                let val = if let Some(gv) = c_dag.const_of(cn) {
                                    AbsByte::Const(((gv >> (8 * k)) & 0xff) as u8)
                                } else {
                                    AbsByte::PubExpr {
                                        node: cn,
                                        byte_idx: k as u8,
                                    }
                                };
                                c_entry_ovs.push(TrackedMemByte {
                                    region_idx: cr_idx,
                                    off: rel_off + (k as u32),
                                    val,
                                });
                            }
                            skip_until = rel_off + 8;
                            continue;
                        }
                    }
                }
            }
            match post_push_ov_map.get(&(info.hr, c_off + rel_off)).copied() {
                Some(AbsByte::Const(c)) => {
                    c_entry_ovs.push(TrackedMemByte {
                        region_idx: cr_idx,
                        off: rel_off,
                        val: AbsByte::Const(c),
                    });
                }
                Some(AbsByte::PubExpr {
                    node: sn,
                    byte_idx: si,
                }) => {
                    if byte_covered_by_region_inv(&c_region_invs, cr_idx, rel_off, true) {
                        continue;
                    }
                    let cn = map_arg_to_callee(
                        &mut c_dag,
                        &mut var_subst,
                        &mut scalar_vars,
                        &mut dyn_cap_vars,
                        &mut gen_const_vars,
                        true,
                        caller_dag,
                        caller_ctx,
                        sn,
                    );
                    let val = if let Some(gv) = c_dag.const_of(cn) {
                        AbsByte::Const(((gv >> (8 * (si as usize))) & 0xff) as u8)
                    } else {
                        AbsByte::PubExpr {
                            node: cn,
                            byte_idx: si,
                        }
                    };
                    c_entry_ovs.push(TrackedMemByte {
                        region_idx: cr_idx,
                        off: rel_off,
                        val,
                    });
                }
                _ => {}
            }
        }
    }

    // Also propagate concrete `Const` / `PubExpr` overrides for small static regions
    // (e.g. `content: &Content<'static>` carrying `(blob_ptr, blob_len)`).
    for (si, &(sr_hr, sr_kind, _sr_base, sr_len, _sr_def, _sr_sink, _sr_dma)) in
        static_const_regions.iter().enumerate()
    {
        if !region_uses_overrides_exec(sr_kind) || sr_len > 512 {
            continue;
        }
        let cr_idx = (3 + si) as u8;
        let mut rel_offs: Vec<u32> = post_push_ovs
            .iter()
            .filter_map(|ov| {
                if ov.region_idx == sr_hr && (ov.off as u64) < sr_len {
                    Some(ov.off)
                } else {
                    None
                }
            })
            .collect();
        rel_offs.sort_unstable();
        rel_offs.dedup();
        for rel_off in rel_offs {
            if c_entry_ovs.len() + 64 >= MAX_OVERRIDES {
                break;
            }
            match post_push_ov_map.get(&(sr_hr, rel_off)).copied() {
                Some(AbsByte::Const(c)) => {
                    c_entry_ovs.push(TrackedMemByte {
                        region_idx: cr_idx,
                        off: rel_off,
                        val: AbsByte::Const(c),
                    });
                }
                Some(AbsByte::PubExpr {
                    node: sn,
                    byte_idx: bi,
                }) => {
                    if byte_covered_by_region_inv(&c_region_invs, cr_idx, rel_off, false) {
                        continue;
                    }
                    let cn = map_arg_to_callee(
                        &mut c_dag,
                        &mut var_subst,
                        &mut scalar_vars,
                        &mut dyn_cap_vars,
                        &mut gen_const_vars,
                        true,
                        caller_dag,
                        caller_ctx,
                        sn,
                    );
                    let val = if let Some(gv) = c_dag.const_of(cn) {
                        AbsByte::Const(((gv >> (8 * (bi as usize))) & 0xff) as u8)
                    } else {
                        AbsByte::PubExpr {
                            node: cn,
                            byte_idx: bi,
                        }
                    };
                    c_entry_ovs.push(TrackedMemByte {
                        region_idx: cr_idx,
                        off: rel_off,
                        val,
                    });
                }
                _ => {}
            }
        }
    }

    let mut c_entry_prs: Vec<PubMemRange> = Vec::new();
    if is_m3 {
        let zero_c = c_dag.const_u64(0);
        let callee_has_writable_strided = c_regions.iter().any(|rg| {
            region_is_writable_exec(rg.kind)
                && matches!(rg.default_class, RegionDefault::StridedSecretRanges { .. })
        });
        for cr in first_dyn_cr..c_regions.len() {
            let c_reg = c_regions[cr];
            if (matches!(c_reg.default_class, RegionDefault::PubUnknown)
                && !region_is_writable_exec(c_reg.kind))
                || !region_uses_overrides_exec(c_reg.kind)
                || c_reg.is_dma
            {
                continue;
            }
            let bind = region_binds[cr];
            let caller_c_len_opt = c_dag
                .const_of(c_reg.len_node)
                .map(|rl| caller_dag.const_u64(rl))
                .or_else(|| {
                    scalar_vars
                        .iter()
                        .find(|&&(cv, _)| cv == c_reg.len_node)
                        .map(|&(_, cn)| cn)
                });
            if !caller_prs.is_empty() {
                if let Some(caller_c_len) = caller_c_len_opt {
                    for spr in caller_prs {
                        if spr.region_idx != bind.caller_region_idx {
                            continue;
                        }
                        if let Some(c_off) = bind.const_sub_off {
                            let off_n = caller_dag.const_u64(c_off as u64);
                            if caller_pr_covers_slice(
                                caller_dag,
                                caller_ctx,
                                &[*spr],
                                bind.caller_region_idx,
                                off_n,
                                caller_c_len,
                            ) {
                                c_entry_prs.push(PubMemRange {
                                    region_idx: cr as u8,
                                    off_node: zero_c,
                                    len_node: c_reg.len_node,
                                });
                                break;
                            }
                            if let (Some(p_off), Some(p_len)) = (
                                caller_dag.const_of(spr.off_node),
                                caller_dag.const_of(spr.len_node),
                            ) {
                                let co = c_off as u64;
                                if p_off <= co && co < p_off.saturating_add(p_len) {
                                    let avail = p_off.saturating_add(p_len) - co;
                                    let eff_len_opt = if let Some(cl) =
                                        c_dag.const_of(c_reg.len_node)
                                    {
                                        Some(avail.min(cl))
                                    } else {
                                        let avail_n = caller_dag.const_u64(avail);
                                        let s_u = caller_ctx.steps.len();
                                        let n_u = caller_dag.nodes.len();
                                        if caller_ctx
                                            .prove_ule_depth(caller_dag, avail_n, caller_c_len, 3)
                                            .is_some()
                                        {
                                            Some(avail)
                                        } else {
                                            caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                            None
                                        }
                                    };
                                    if let Some(eff_len) = eff_len_opt {
                                        let new_pr = PubMemRange {
                                            region_idx: cr as u8,
                                            off_node: zero_c,
                                            len_node: c_dag.const_u64(eff_len),
                                        };
                                        if !c_entry_prs.contains(&new_pr)
                                            && c_entry_prs.len()
                                                < uws_x86_ct::symbolic::cert::MAX_PUB_RANGES
                                        {
                                            c_entry_prs.push(new_pr);
                                        }
                                        if c_dag
                                            .const_of(c_reg.len_node)
                                            .is_none_or(|cl| eff_len >= cl)
                                        {
                                            break;
                                        }
                                        continue;
                                    }
                                    if region_is_writable_exec(c_reg.kind) {
                                        let paired_cv_opt = ptr_callee_nodes
                                            .iter()
                                            .enumerate()
                                            .find_map(|(pi, slot)| {
                                                slot.and_then(|(r, _, _)| {
                                                    (r == cr as u8)
                                                        .then_some(ptr_infos[pi].ptr_caller_node)
                                                })
                                            })
                                            .and_then(|ptr_cn| {
                                                let paired_len_cn = if reg_arg_nodes
                                                    .iter()
                                                    .any(|&(r, n)| r == REG_RCX && n == ptr_cn)
                                                {
                                                    reg_arg_nodes
                                                        .iter()
                                                        .find(|&&(r, _)| r == REG_RDX)
                                                        .map(|&(_, n)| n)
                                                } else if reg_arg_nodes
                                                    .iter()
                                                    .any(|&(r, n)| r == REG_RDX && n == ptr_cn)
                                                {
                                                    reg_arg_nodes
                                                        .iter()
                                                        .find(|&&(r, _)| r == REG_R8)
                                                        .map(|&(_, n)| n)
                                                } else if reg_arg_nodes
                                                    .iter()
                                                    .any(|&(r, n)| r == REG_R8 && n == ptr_cn)
                                                {
                                                    reg_arg_nodes
                                                        .iter()
                                                        .find(|&&(r, _)| r == REG_R9)
                                                        .map(|&(_, n)| n)
                                                } else if reg_arg_nodes
                                                    .iter()
                                                    .any(|&(r, n)| r == REG_R9 && n == ptr_cn)
                                                {
                                                    stack_qword_args
                                                        .iter()
                                                        .find(|&&(off, sz, _)| {
                                                            off == 0x20 && sz == 8
                                                        })
                                                        .map(|&(_, _, ln)| ln)
                                                } else {
                                                    stack_qword_args
                                                        .iter()
                                                        .find(|&&(_, sz, n)| sz == 8 && n == ptr_cn)
                                                        .and_then(|&(off, _, _)| {
                                                            stack_qword_args
                                                                .iter()
                                                                .find(|&&(off2, sz2, _)| {
                                                                    off2 == off + 8 && sz2 == 8
                                                                })
                                                                .map(|&(_, _, ln)| ln)
                                                        })
                                                };
                                                paired_len_cn.and_then(|cn| {
                                                    if caller_dag.const_of(cn).is_some() {
                                                        return None;
                                                    }
                                                    scalar_vars
                                                        .iter()
                                                        .find(|&&(cv, ex)| {
                                                            ex == cn && !dyn_cap_vars.contains(&cv)
                                                        })
                                                        .map(|&(cv, _)| (cv, cn))
                                                })
                                            });
                                        if let Some((cv, cn)) = paired_cv_opt {
                                            let avail_n = caller_dag.const_u64(avail);
                                            let s_u = caller_ctx.steps.len();
                                            let n_u = caller_dag.nodes.len();
                                            let ok = caller_ctx
                                                .prove_ule_depth(caller_dag, cn, avail_n, 3)
                                                .is_some()
                                                && caller_ctx
                                                    .prove_ule_depth(
                                                        caller_dag,
                                                        cn,
                                                        caller_c_len,
                                                        3,
                                                    )
                                                    .is_some()
                                                && caller_ctx
                                                    .prove_no_overflow_add(caller_dag, off_n, cn)
                                                    .is_some();
                                            if ok {
                                                if cv != c_reg.len_node {
                                                    let cnd = Constraint::Ule {
                                                        a: cv,
                                                        b: c_reg.len_node,
                                                    };
                                                    if !c_preconds.contains(&cnd) {
                                                        c_preconds.push(cnd);
                                                    }
                                                }
                                                c_entry_prs.push(PubMemRange {
                                                    region_idx: cr as u8,
                                                    off_node: zero_c,
                                                    len_node: cv,
                                                });
                                                break;
                                            }
                                            caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                        }
                                    }
                                }
                            }
                            if let Some(p_off) = caller_dag.eval_ground_u64(spr.off_node) {
                                let co = c_off as u64;
                                if p_off > co {
                                    let skip_adj_stack_buf = region_is_writable_exec(c_reg.kind)
                                        && !callee_has_writable_strided
                                        && caller_regions[bind.caller_region_idx as usize].kind
                                            == RegionKind::StackFrame
                                        && caller_prs.iter().any(|spr0| {
                                            spr0.region_idx == bind.caller_region_idx
                                                && match (
                                                    caller_dag.const_of(spr0.off_node),
                                                    caller_dag.const_of(spr0.len_node),
                                                ) {
                                                    (Some(p0), Some(l0)) => {
                                                        let e0 = p0.saturating_add(l0);
                                                        p0 <= co && co < e0 && e0 <= p_off
                                                    }
                                                    _ => false,
                                                }
                                        });
                                    if !skip_adj_stack_buf
                                        && c_entry_prs.len()
                                            < uws_x86_ct::symbolic::cert::MAX_PUB_RANGES
                                    {
                                        let rel_off = p_off - co;
                                        let mut mapped_pos: Option<(u16, bool)> = None;
                                        let sub_const_pair = match caller_dag
                                            .nodes
                                            .get(spr.len_node as usize)
                                            .copied()
                                        {
                                            Some(SymNode::AluVal {
                                                bin_op: AluOp::Sub,
                                                w: Width::W64,
                                                a: len_a,
                                                b: len_b,
                                                cf_in: AbsFlagPub::Const(false),
                                            }) => caller_dag
                                                .eval_ground_u64(len_b)
                                                .map(|k| (len_a, k)),
                                            Some(SymNode::AddrVal {
                                                base: Some(len_a),
                                                index: None,
                                                disp,
                                                mask: u64::MAX,
                                                ..
                                            }) => {
                                                let k = 0u64.wrapping_sub(disp);
                                                (k > 0 && k < (1u64 << 32)).then_some((len_a, k))
                                            }
                                            _ => None,
                                        };
                                        if let Some(p_len) =
                                            caller_dag.eval_ground_u64(spr.len_node)
                                        {
                                            if let Some(cl) = c_dag.const_of(c_reg.len_node) {
                                                if rel_off < cl && p_len > 0 {
                                                    let eff_sub_len = p_len.min(cl - rel_off);
                                                    mapped_pos =
                                                        Some((c_dag.const_u64(eff_sub_len), true));
                                                }
                                            } else if let Some(rel_end) = rel_off.checked_add(p_len)
                                            {
                                                let s_u = caller_ctx.steps.len();
                                                let n_u = caller_dag.nodes.len();
                                                let rel_end_n = caller_dag.const_u64(rel_end);
                                                let fits = caller_ctx
                                                    .prove_ule_depth(
                                                        caller_dag,
                                                        rel_end_n,
                                                        caller_c_len,
                                                        3,
                                                    )
                                                    .is_some();
                                                if !fits {
                                                    caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                                }
                                                if fits {
                                                    let u_end = Constraint::Ule {
                                                        a: c_dag.const_u64(rel_end),
                                                        b: c_reg.len_node,
                                                    };
                                                    if !c_preconds.contains(&u_end) {
                                                        c_preconds.push(u_end);
                                                    }
                                                    mapped_pos =
                                                        Some((c_dag.const_u64(p_len), true));
                                                }
                                            }
                                        } else if let Some((len_a, k)) = sub_const_pair {
                                            for &(cv_n, existing_cn) in &scalar_vars {
                                                let s_u = caller_ctx.steps.len();
                                                let n_u = caller_dag.nodes.len();
                                                let a_eq = existing_cn == len_a
                                                    || caller_ctx
                                                        .prove_eq(caller_dag, existing_cn, len_a)
                                                        .is_some();
                                                if !a_eq {
                                                    caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                                    continue;
                                                }
                                                let k_n = caller_dag.const_u64(k);
                                                let k_le_a = k == 0
                                                    || caller_ctx
                                                        .prove_ule_depth(
                                                            caller_dag,
                                                            k_n,
                                                            existing_cn,
                                                            3,
                                                        )
                                                        .is_some();
                                                if !k_le_a {
                                                    caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                                    continue;
                                                }
                                                let in_reg = if k >= rel_off {
                                                    existing_cn == caller_c_len
                                                        || caller_ctx
                                                            .prove_ule_depth(
                                                                caller_dag,
                                                                existing_cn,
                                                                caller_c_len,
                                                                3,
                                                            )
                                                            .is_some()
                                                } else {
                                                    let ro_n = caller_dag.const_u64(rel_off);
                                                    if caller_ctx
                                                        .prove_no_overflow_add(
                                                            caller_dag,
                                                            ro_n,
                                                            spr.len_node,
                                                        )
                                                        .is_some()
                                                    {
                                                        let end_n = caller_dag.alu_val_cf(
                                                            Width::W64,
                                                            AluOp::Add,
                                                            ro_n,
                                                            spr.len_node,
                                                            AbsFlagPub::Const(false),
                                                        );
                                                        caller_ctx
                                                            .prove_ule_depth(
                                                                caller_dag,
                                                                end_n,
                                                                caller_c_len,
                                                                3,
                                                            )
                                                            .is_some()
                                                    } else {
                                                        false
                                                    }
                                                };
                                                if !in_reg {
                                                    caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                                    continue;
                                                }
                                                let c_k = c_dag.const_u64(k);
                                                let sub_len = c_dag.alu_val_cf(
                                                    Width::W64,
                                                    AluOp::Sub,
                                                    cv_n,
                                                    c_k,
                                                    AbsFlagPub::Const(false),
                                                );
                                                if k > 0 {
                                                    let u_k = Constraint::Ule { a: c_k, b: cv_n };
                                                    if !c_preconds.contains(&u_k) {
                                                        c_preconds.push(u_k);
                                                    }
                                                }
                                                if cv_n != c_reg.len_node
                                                    && k >= rel_off
                                                    && (c_dag.const_of(cv_n).is_none()
                                                        || c_dag.const_of(c_reg.len_node).is_none())
                                                {
                                                    let u_lim = Constraint::Ule {
                                                        a: cv_n,
                                                        b: c_reg.len_node,
                                                    };
                                                    if !c_preconds.contains(&u_lim) {
                                                        c_preconds.push(u_lim);
                                                    }
                                                }
                                                mapped_pos = Some((sub_len, k >= rel_off));
                                                break;
                                            }
                                        }
                                        if mapped_pos.is_none() {
                                            let cand_len_opt = mapped_cache
                                                .iter()
                                                .find(|&&(k, _)| k == spr.len_node)
                                                .map(|&(_, v)| v)
                                                .or_else(|| {
                                                    scalar_vars.iter().find_map(
                                                        |&(cv_n, existing_cn)| {
                                                            if existing_cn == spr.len_node
                                                                || caller_ctx
                                                                    .prove_eq(
                                                                        caller_dag,
                                                                        existing_cn,
                                                                        spr.len_node,
                                                                    )
                                                                    .is_some()
                                                            {
                                                                Some(cv_n)
                                                            } else {
                                                                None
                                                            }
                                                        },
                                                    )
                                                });
                                            if let Some(c_pr_len) = cand_len_opt {
                                                let s_u = caller_ctx.steps.len();
                                                let n_u = caller_dag.nodes.len();
                                                let ro_n = caller_dag.const_u64(rel_off);
                                                let fits = caller_ctx
                                                    .prove_no_overflow_add(
                                                        caller_dag,
                                                        ro_n,
                                                        spr.len_node,
                                                    )
                                                    .is_some()
                                                    && {
                                                        let end_n = caller_dag.alu_val_cf(
                                                            Width::W64,
                                                            AluOp::Add,
                                                            ro_n,
                                                            spr.len_node,
                                                            AbsFlagPub::Const(false),
                                                        );
                                                        caller_ctx
                                                            .prove_ule_depth(
                                                                caller_dag,
                                                                end_n,
                                                                caller_c_len,
                                                                3,
                                                            )
                                                            .is_some()
                                                    };
                                                if fits {
                                                    mapped_pos = Some((c_pr_len, false));
                                                } else {
                                                    caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                                }
                                            }
                                        }
                                        if mapped_pos.is_none() {
                                            let max_cl = c_dag
                                                .const_of(c_reg.len_node)
                                                .and_then(|cl| cl.checked_sub(rel_off));
                                            if c_dag.const_of(c_reg.len_node).is_none()
                                                || max_cl.is_some_and(|m| m > 0)
                                            {
                                                for lb in collect_pr_len_const_lbs(
                                                    caller_dag,
                                                    caller_ctx,
                                                    spr.len_node,
                                                    max_cl,
                                                ) {
                                                    let Some(rel_end) = rel_off.checked_add(lb)
                                                    else {
                                                        continue;
                                                    };
                                                    let s_u = caller_ctx.steps.len();
                                                    let n_u = caller_dag.nodes.len();
                                                    let lb_n = caller_dag.const_u64(lb);
                                                    let le_spr = caller_ctx
                                                        .prove_ule_depth(
                                                            caller_dag,
                                                            lb_n,
                                                            spr.len_node,
                                                            3,
                                                        )
                                                        .is_some();
                                                    let le_creg = le_spr
                                                        && (max_cl.is_some_and(|m| lb <= m) || {
                                                            let rel_end_n =
                                                                caller_dag.const_u64(rel_end);
                                                            caller_ctx
                                                                .prove_ule_depth(
                                                                    caller_dag,
                                                                    rel_end_n,
                                                                    caller_c_len,
                                                                    3,
                                                                )
                                                                .is_some()
                                                        });
                                                    if le_creg {
                                                        if c_dag.const_of(c_reg.len_node).is_none()
                                                        {
                                                            let u_end = Constraint::Ule {
                                                                a: c_dag.const_u64(rel_end),
                                                                b: c_reg.len_node,
                                                            };
                                                            if !c_preconds.contains(&u_end) {
                                                                c_preconds.push(u_end);
                                                            }
                                                        }
                                                        mapped_pos =
                                                            Some((c_dag.const_u64(lb), true));
                                                        break;
                                                    }
                                                    caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                                }
                                            }
                                        }
                                        if let Some((c_pr_len, covered_by_sub)) = mapped_pos {
                                            let c_rel_off = c_dag.const_u64(rel_off);
                                            if !covered_by_sub
                                                && (c_dag.const_of(c_pr_len).is_none()
                                                    || c_dag.const_of(c_reg.len_node).is_none())
                                            {
                                                let novf = Constraint::NoOverflowAdd {
                                                    a: c_rel_off,
                                                    b: c_pr_len,
                                                };
                                                if !c_preconds.contains(&novf) {
                                                    c_preconds.push(novf);
                                                }
                                                let c_end = c_dag.alu_val_cf(
                                                    Width::W64,
                                                    AluOp::Add,
                                                    c_rel_off,
                                                    c_pr_len,
                                                    AbsFlagPub::Const(false),
                                                );
                                                if c_end != c_reg.len_node {
                                                    let u_end = Constraint::Ule {
                                                        a: c_end,
                                                        b: c_reg.len_node,
                                                    };
                                                    if !c_preconds.contains(&u_end) {
                                                        c_preconds.push(u_end);
                                                    }
                                                }
                                            }
                                            let new_pr = PubMemRange {
                                                region_idx: cr as u8,
                                                off_node: c_rel_off,
                                                len_node: c_pr_len,
                                            };
                                            if !c_entry_prs.contains(&new_pr) {
                                                c_entry_prs.push(new_pr);
                                            }
                                        }
                                    }
                                    continue;
                                }
                            }
                        } else if let Some(dn) = bind.sub_off_node {
                            if caller_pr_covers_slice(
                                caller_dag,
                                caller_ctx,
                                &[*spr],
                                bind.caller_region_idx,
                                dn,
                                caller_c_len,
                            ) {
                                c_entry_prs.push(PubMemRange {
                                    region_idx: cr as u8,
                                    off_node: zero_c,
                                    len_node: c_reg.len_node,
                                });
                                break;
                            }
                        }
                        let off_matches = match (bind.const_sub_off, bind.sub_off_node) {
                            (Some(c_off), _) => {
                                caller_dag.const_of(spr.off_node) == Some(c_off as u64)
                            }
                            (None, Some(dn)) => spr.off_node == dn,
                            _ => false,
                        };
                        let mapped_len_opt = if !off_matches {
                            None
                        } else if let Some(cl) = caller_dag.eval_ground_u64(spr.len_node) {
                            Some(c_dag.const_u64(cl))
                        } else {
                            mapped_cache
                                .iter()
                                .find(|&&(k, _)| k == spr.len_node)
                                .map(|&(_, v)| v)
                                .or_else(|| {
                                    scalar_vars.iter().find_map(|&(cv_n, existing_cn)| {
                                        if existing_cn == spr.len_node
                                            || caller_ctx
                                                .prove_eq(caller_dag, existing_cn, spr.len_node)
                                                .is_some()
                                        {
                                            Some(cv_n)
                                        } else {
                                            None
                                        }
                                    })
                                })
                        };
                        let (c_pr_len, pr_len_caller) = if let Some(cn) = mapped_len_opt {
                            (cn, spr.len_node)
                        } else {
                            let eff_off_opt = bind
                                .const_sub_off
                                .map(|co| caller_dag.const_u64(co as u64))
                                .or(bind.sub_off_node);
                            if !off_matches && eff_off_opt.is_none() {
                                continue;
                            }
                            let paired_ln =
                                ptr_callee_nodes.iter().enumerate().find_map(|(pi, eo)| {
                                    let &(p_cr, _, _) = eo.as_ref()?;
                                    if p_cr as usize != cr {
                                        return None;
                                    }
                                    let ptr_n = ptr_infos[pi].ptr_caller_node;
                                    let lr = reg_arg_nodes
                                        .iter()
                                        .find_map(|&(r, n)| {
                                            (n == ptr_n).then_some(match r {
                                                REG_RCX => Some(REG_RDX),
                                                REG_RDX => Some(REG_R8),
                                                REG_R8 => Some(REG_R9),
                                                _ => None,
                                            })
                                        })
                                        .flatten()?;
                                    reg_arg_nodes
                                        .iter()
                                        .find(|&&(r, _)| r == lr)
                                        .map(|&(_, ln)| ln)
                                });
                            let mut sub_match: Option<(u16, u16)> = None;
                            let mut cands: Vec<(u16, u16)> = Vec::new();
                            if let Some(pln) = paired_ln {
                                if let Some(c) = caller_dag.const_of(pln).filter(|&c| c > 0) {
                                    cands.push((c_dag.const_u64(c), pln));
                                }
                                for &(cv_n, existing_cn) in &scalar_vars {
                                    if existing_cn == pln {
                                        cands.push((cv_n, existing_cn));
                                    }
                                }
                            }
                            for &(cv_n, existing_cn) in &scalar_vars {
                                if !cands.iter().any(|&(v, _)| v == cv_n) {
                                    cands.push((cv_n, existing_cn));
                                }
                            }
                            for (cv_n, existing_cn) in cands {
                                let s_u = caller_ctx.steps.len();
                                let n_u = caller_dag.nodes.len();
                                let contained = if off_matches {
                                    caller_ctx
                                        .prove_ule_depth(caller_dag, existing_cn, spr.len_node, 3)
                                        .is_some()
                                } else {
                                    let eff_off = eff_off_opt.unwrap();
                                    crate::explorer::secrecy_pub_ranges::prove_subrange_contained(
                                        caller_dag,
                                        caller_ctx,
                                        eff_off,
                                        existing_cn,
                                        spr.off_node,
                                        spr.len_node,
                                    )
                                    .is_some()
                                };
                                if !contained {
                                    caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                    continue;
                                }
                                let len_fits = if let (Some(a), Some(b)) =
                                    (c_dag.const_of(cv_n), c_dag.const_of(c_reg.len_node))
                                {
                                    a <= b
                                } else {
                                    caller_ctx
                                    .prove_ule_depth(
                                        caller_dag,
                                        existing_cn,
                                        caller_c_len,
                                        3,
                                    )
                                    .is_some()
                                    || (!off_matches
                                        && eff_off_opt
                                            .and_then(|eff_off| {
                                                let SymNode::AluVal {
                                                    bin_op: AluOp::Sub,
                                                    w: Width::W64,
                                                    a: lim_a,
                                                    b: lim_off,
                                                    cf_in: AbsFlagPub::Const(false),
                                                } = caller_dag
                                                    .nodes
                                                    .get(caller_c_len as usize)
                                                    .copied()?
                                                else {
                                                    return None;
                                                };
                                                if lim_off != eff_off {
                                                    return None;
                                                }
                                                let novf = caller_ctx
                                                    .prove_no_overflow_add(
                                                        caller_dag,
                                                        existing_cn,
                                                        eff_off,
                                                    )?;
                                                let end_n = caller_dag.alu_val(
                                                    Width::W64,
                                                    AluOp::Add,
                                                    existing_cn,
                                                    eff_off,
                                                );
                                                let u_lim = caller_ctx
                                                    .prove_ule_depth(
                                                        caller_dag, end_n, lim_a, 3,
                                                    )
                                                    .or_else(|| {
                                                        let rev_end = caller_dag
                                                            .alu_val(
                                                                Width::W64,
                                                                AluOp::Add,
                                                                eff_off,
                                                                existing_cn,
                                                            );
                                                        let u_rev = caller_ctx
                                                            .prove_ule_depth(
                                                                caller_dag, rev_end,
                                                                lim_a, 3,
                                                            )
                                                            .or_else(|| {
                                                                let u1 = caller_ctx
                                                                    .prove_ule_depth(
                                                                        caller_dag,
                                                                        rev_end,
                                                                        spr.len_node,
                                                                        3,
                                                                    )?;
                                                                let u2 = caller_ctx
                                                                    .prove_ule_depth(
                                                                        caller_dag,
                                                                        spr.len_node,
                                                                        lim_a,
                                                                        3,
                                                                    )?;
                                                                caller_ctx.try_emit(
                                                            caller_dag,
                                                            Constraint::Ule {
                                                                a: rev_end,
                                                                b: lim_a,
                                                            },
                                                            ProofRule::OrderBasic {
                                                                p1: Some(u1),
                                                                p2: Some(u2),
                                                            },
                                                        )
                                                            })?;
                                                        let eq_comm = caller_ctx
                                                            .try_emit(
                                                                caller_dag,
                                                                Constraint::Eq {
                                                                    a: rev_end,
                                                                    b: end_n,
                                                                },
                                                                ProofRule::RingAddrId {
                                                                    aux_node: None,
                                                                },
                                                            )?;
                                                        crate::explorer::secrecy_pub_ranges::subst_ule(
                                                            caller_dag, caller_ctx,
                                                            rev_end, end_n, u_rev,
                                                            eq_comm, true, lim_a,
                                                        )
                                                    })?;
                                                caller_ctx.try_emit(
                                                    caller_dag,
                                                    Constraint::Ule {
                                                        a: existing_cn,
                                                        b: caller_c_len,
                                                    },
                                                    ProofRule::AddSubOrder {
                                                        p1: novf,
                                                        p2: Some(u_lim),
                                                        p3: None,
                                                    },
                                                )
                                            })
                                            .is_some())
                                };
                                if len_fits {
                                    sub_match = Some((cv_n, existing_cn));
                                    break;
                                }
                                caller_ctx.rollback_to(caller_dag, s_u, n_u);
                            }
                            let Some((cv_n, _existing_cn)) = sub_match else {
                                let mut const_lb_opt: Option<u64> = None;
                                if off_matches {
                                    let max_cl = c_dag.const_of(c_reg.len_node);
                                    for lb in collect_pr_len_const_lbs(
                                        caller_dag,
                                        caller_ctx,
                                        spr.len_node,
                                        max_cl,
                                    ) {
                                        let s_u = caller_ctx.steps.len();
                                        let n_u = caller_dag.nodes.len();
                                        let lb_n = caller_dag.const_u64(lb);
                                        let le_spr = caller_ctx
                                            .prove_ule_depth(caller_dag, lb_n, spr.len_node, 3)
                                            .is_some();
                                        let le_creg = le_spr
                                            && (max_cl.is_some_and(|cl| lb <= cl)
                                                || caller_ctx
                                                    .prove_ule_depth(
                                                        caller_dag,
                                                        lb_n,
                                                        caller_c_len,
                                                        3,
                                                    )
                                                    .is_some());
                                        if le_creg {
                                            const_lb_opt = Some(lb);
                                            break;
                                        }
                                        caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                    }
                                }
                                if let Some(lb) = const_lb_opt {
                                    let lb_c = c_dag.const_u64(lb);
                                    c_entry_prs.push(PubMemRange {
                                        region_idx: cr as u8,
                                        off_node: zero_c,
                                        len_node: lb_c,
                                    });
                                    if c_dag.const_of(c_reg.len_node).is_none() {
                                        let u = Constraint::Ule {
                                            a: lb_c,
                                            b: c_reg.len_node,
                                        };
                                        if !c_preconds.contains(&u) {
                                            c_preconds.push(u);
                                        }
                                    }
                                    break;
                                }
                                continue;
                            };
                            c_entry_prs.push(PubMemRange {
                                region_idx: cr as u8,
                                off_node: zero_c,
                                len_node: cv_n,
                            });
                            if cv_n != c_reg.len_node
                                && (c_dag.const_of(cv_n).is_none()
                                    || c_dag.const_of(c_reg.len_node).is_none())
                            {
                                let u = Constraint::Ule {
                                    a: cv_n,
                                    b: c_reg.len_node,
                                };
                                if !c_preconds.contains(&u) {
                                    c_preconds.push(u);
                                }
                            }
                            break;
                        };
                        let len_ok = if let (Some(a), Some(b)) =
                            (c_dag.const_of(c_pr_len), c_dag.const_of(c_reg.len_node))
                        {
                            a <= b
                        } else {
                            let s_u = caller_ctx.steps.len();
                            let n_u = caller_dag.nodes.len();
                            if caller_ctx
                                .prove_ule_depth(caller_dag, pr_len_caller, caller_c_len, 3)
                                .is_some()
                            {
                                true
                            } else {
                                caller_ctx.rollback_to(caller_dag, s_u, n_u);
                                false
                            }
                        };
                        if !len_ok {
                            continue;
                        }
                        if c_pr_len != c_reg.len_node
                            && (c_dag.const_of(c_pr_len).is_none()
                                || c_dag.const_of(c_reg.len_node).is_none())
                        {
                            let u = Constraint::Ule {
                                a: c_pr_len,
                                b: c_reg.len_node,
                            };
                            if !c_preconds.contains(&u) {
                                c_preconds.push(u);
                            }
                        }
                        c_entry_prs.push(PubMemRange {
                            region_idx: cr as u8,
                            off_node: zero_c,
                            len_node: c_pr_len,
                        });
                        break;
                    }
                }
            }
            let is_mem_op = target_sym == "memcpy"
                || target_sym.ends_with("::memcpy")
                || target_sym == "memset"
                || target_sym.ends_with("::memset");
            if (matches!(c_reg.default_class, RegionDefault::Secret)
                || (target_is_pub_simd
                    && !target_uses_simd
                    && matches!(c_reg.kind, RegionKind::BufferRw)))
                && !c_reg.is_dma
                && (callee_has_writable_strided || !is_mem_op)
            {
                if let (Some(c_off), Some(cl)) =
                    (bind.const_sub_off, c_dag.const_of(c_reg.len_node))
                {
                    for spr in caller_prs {
                        if c_entry_prs.len() >= uws_x86_ct::symbolic::cert::MAX_PUB_RANGES {
                            break;
                        }
                        if spr.region_idx != bind.caller_region_idx {
                            continue;
                        }
                        if let (Some(p_off), Some(p_len)) = (
                            caller_dag.eval_ground_u64(spr.off_node),
                            caller_dag.eval_ground_u64(spr.len_node),
                        ) {
                            if p_len > 0
                                && p_off >= (c_off as u64)
                                && p_off.saturating_add(p_len) <= (c_off as u64).saturating_add(cl)
                            {
                                let new_pr = PubMemRange {
                                    region_idx: cr as u8,
                                    off_node: c_dag.const_u64(p_off - (c_off as u64)),
                                    len_node: c_dag.const_u64(p_len),
                                };
                                if !c_entry_prs.contains(&new_pr) {
                                    c_entry_prs.push(new_pr);
                                }
                            }
                        }
                    }
                }
            }
            let is_mem_op = target_sym == "memcpy"
                || target_sym.ends_with("::memcpy")
                || target_sym == "memset"
                || target_sym.ends_with("::memset");
            if matches!(c_reg.default_class, RegionDefault::Secret)
                && !c_reg.is_dma
                && (callee_has_writable_strided || !is_mem_op)
            {
                if let (Some(c_off), Some(cl)) =
                    (bind.const_sub_off, c_dag.const_of(c_reg.len_node))
                {
                    if cl > 0 && cl <= 65536 {
                        let existing: Vec<(u64, u64)> = c_entry_prs
                            .iter()
                            .filter(|p| p.region_idx == (cr as u8))
                            .filter_map(|p| {
                                let o = c_dag.eval_ground_u64(p.off_node)?;
                                let l = c_dag.eval_ground_u64(p.len_node)?;
                                Some((o, o.saturating_add(l)))
                            })
                            .collect();
                        let mut rel: u64 = 0;
                        while rel < cl {
                            if c_entry_prs.len() >= uws_x86_ct::symbolic::cert::MAX_PUB_RANGES {
                                break;
                            }
                            let is_pub_uncovered =
                                !existing.iter().any(|&(s, e)| s <= rel && rel < e)
                                    && u32::try_from((c_off as u64) + rel).ok().is_some_and(
                                        |abs_off| {
                                            matches!(
                                                post_push_ov_map
                                                    .get(&(bind.caller_region_idx, abs_off)),
                                                Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                            )
                                        },
                                    );
                            if !is_pub_uncovered {
                                rel += 1;
                                continue;
                            }
                            let run_start = rel;
                            rel += 1;
                            while rel < cl {
                                let next_ok = !existing.iter().any(|&(s, e)| s <= rel && rel < e)
                                    && u32::try_from((c_off as u64) + rel).ok().is_some_and(
                                        |abs_off| {
                                            matches!(
                                                post_push_ov_map
                                                    .get(&(bind.caller_region_idx, abs_off)),
                                                Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                            )
                                        },
                                    );
                                if !next_ok {
                                    break;
                                }
                                rel += 1;
                            }
                            let run_len = rel - run_start;
                            if !(callee_has_writable_strided || (!is_mem_op && run_len >= 16)) {
                                continue;
                            }
                            let new_pr = PubMemRange {
                                region_idx: cr as u8,
                                off_node: c_dag.const_u64(run_start),
                                len_node: c_dag.const_u64(run_len),
                            };
                            if !c_entry_prs.contains(&new_pr) {
                                c_entry_prs.push(new_pr);
                            }
                        }
                    }
                }
            }
        }
    }

    // Snapshot the canonical entry node prefix (covering regions, entry_core, entry_ovs, entry_prs)
    // before scalar precondition probing appends path-specific `Const`/`Sub` nodes.
    let entry_prefix_nodes_len = c_dag.nodes.len();

    // Propagate scalar bounds & relational inequalities from `caller_ctx` into `c_preconds`!
    let mut arg_const_lbs: Vec<u64> = Vec::new();
    for &(_, n) in reg_arg_nodes {
        if let Some(c) = caller_dag.eval_ground_u64(n) {
            if c > 0 && c <= 65536 && !arg_const_lbs.contains(&c) {
                arg_const_lbs.push(c);
            }
        }
    }
    for &(_, _, n) in stack_qword_args {
        if let Some(c) = caller_dag.eval_ground_u64(n) {
            if c > 0 && c <= 65536 && !arg_const_lbs.contains(&c) {
                arg_const_lbs.push(c);
            }
        }
    }
    arg_const_lbs.sort_unstable_by(|a, b| b.cmp(a));
    let one_caller = caller_dag.const_u64(1);
    let max_ub_caller = caller_dag.const_u64(65536);
    let c16_caller = caller_dag.const_u64(16);
    // Propagate remaining-capacity upper bounds when a constant pointer inside a
    // `PublicRo`/`ImageRdata` region (e.g. `CONTENT0`) is paired with a variable length
    // exceeding the 64 KiB scalar-const cap (e.g. a >64 KiB `content.bin` blob).
    {
        let mut reg_pairs: Vec<(u64, u16)> = Vec::new();
        let const_u64_at_reg = |reg: u8| -> Option<u64> {
            let base = (reg as usize) * 8;
            if let AbsByte::PubExpr { node, byte_idx: 0 } = c_entry_regs[base] {
                if (1..8).all(|k| {
                    c_entry_regs[base + k]
                        == AbsByte::PubExpr {
                            node,
                            byte_idx: k as u8,
                        }
                }) {
                    return c_dag.const_of(node);
                }
            }
            let mut v = 0u64;
            for k in 0..8 {
                let AbsByte::Const(b) = c_entry_regs[base + k] else {
                    return None;
                };
                v |= (b as u64) << (8 * k);
            }
            Some(v)
        };
        let var_u64_at_reg = |reg: u8| -> Option<u16> {
            let base = (reg as usize) * 8;
            let AbsByte::PubExpr { node, byte_idx: 0 } = c_entry_regs[base] else {
                return None;
            };
            (1..8)
                .all(|k| {
                    c_entry_regs[base + k]
                        == AbsByte::PubExpr {
                            node,
                            byte_idx: k as u8,
                        }
                })
                .then_some(node)
        };
        for (p_reg, l_reg) in [(REG_RCX, REG_RDX), (REG_RDX, REG_R8), (REG_R8, REG_R9)] {
            if let (Some(pv), Some(ln)) = (const_u64_at_reg(p_reg), var_u64_at_reg(l_reg)) {
                reg_pairs.push((pv, ln));
            }
        }
        if let Some(pv) = const_u64_at_reg(REG_R9) {
            if let Some(ov_l) = c_entry_ovs
                .iter()
                .find(|ov| ov.region_idx == 2 && ov.off == 0)
            {
                if let AbsByte::PubExpr {
                    node: ln,
                    byte_idx: 0,
                } = ov_l.val
                {
                    reg_pairs.push((pv, ln));
                }
            }
        }
        for (pv, ln) in reg_pairs {
            let Some(&(_, ca_len)) = scalar_vars.iter().find(|&&(v, _)| v == ln) else {
                continue;
            };
            for cr in &c_regions {
                if !matches!(cr.kind, RegionKind::PublicRo | RegionKind::ImageRdata) {
                    continue;
                }
                let (Some(rb), Some(rl)) =
                    (c_dag.const_of(cr.base_node), c_dag.const_of(cr.len_node))
                else {
                    continue;
                };
                if pv < rb || pv - rb > rl {
                    continue;
                }
                let rem = rl - (pv - rb);
                let (s_pr, n_pr) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                let rem_caller = caller_dag.const_u64(rem);
                if caller_ctx
                    .prove_ule_depth(caller_dag, ca_len, rem_caller, 3)
                    .is_some()
                {
                    let rem_c = c_dag.const_u64(rem);
                    let c_rem = Constraint::Ule { a: ln, b: rem_c };
                    if !c_preconds.contains(&c_rem) {
                        c_preconds.push(c_rem);
                    } else {
                        caller_ctx.rollback_to(caller_dag, s_pr, n_pr);
                    }
                } else {
                    caller_ctx.rollback_to(caller_dag, s_pr, n_pr);
                }
            }
        }
    }
    let scalar_keys: Vec<Option<CalleeScalarKey>> = scalar_vars
        .iter()
        .map(|&(_, cn)| scalar_key_of(caller_dag, base_caller_nodes, cn))
        .collect();
    let need_reemit = {
        let sc = scalar_cache.borrow();
        scalar_keys
            .iter()
            .any(|ko| ko.is_none_or(|k| !sc.tight_max.contains_key(&k)))
            || (0..scalar_keys.len()).any(|i| {
                let Some(ka) = scalar_keys[i] else {
                    return true;
                };
                (0..scalar_keys.len()).any(|j| {
                    i != j && scalar_keys[j].is_none_or(|kb| !sc.pair_ord.contains_key(&(ka, kb)))
                })
            })
    };
    for idx_a in 0..scalar_vars.len() {
        let (va_n, ca_n) = scalar_vars[idx_a];
        let ca_key = scalar_keys[idx_a];
        let ca_tight_max = if let Some(ck) = ca_key {
            let cached = scalar_cache.borrow().tight_max.get(&ck).copied();
            match cached {
                Some(v) => v,
                None => {
                    let v = caller_ctx.tight_const_max_of(caller_dag, ca_n);
                    scalar_cache.borrow_mut().tight_max.insert(ck, v);
                    v
                }
            }
        } else {
            caller_ctx.tight_const_max_of(caller_dag, ca_n)
        };
        let is_dyn_cap = dyn_cap_vars.contains(&va_n);
        let is_gen_const = gen_const_vars.contains(&va_n);
        let cached_lb = if is_gen_const {
            let lb1 = if caller_dag.eval_ground_u64(ca_n).is_some_and(|c| c >= 1)
                && (is_dyn_cap
                    || c_regions.iter().skip(3).any(|r| {
                        c_dag.const_of(r.len_node).is_some_and(|rl| {
                            caller_dag.eval_ground_u64(ca_n).is_some_and(|c| c <= rl)
                        }) || dyn_cap_vars.contains(&r.len_node)
                    }))
                && caller_ctx
                    .prove_ule_depth(caller_dag, one_caller, ca_n, 2)
                    .is_some()
            {
                Some(1u64)
            } else {
                None
            };
            Some(lb1)
        } else {
            ca_key.and_then(|ck| scalar_cache.borrow().lb.get(&(ck, is_dyn_cap)).copied())
        };
        if let Some(lb_opt) = cached_lb {
            if let Some(lb) = lb_opt {
                if need_reemit {
                    let lb_caller = caller_dag.const_u64(lb);
                    let _ = caller_ctx.prove_ule_depth(caller_dag, lb_caller, ca_n, 2);
                }
                let lb_c = c_dag.const_u64(lb);
                c_preconds.push(Constraint::Ule { a: lb_c, b: va_n });
            }
        } else {
            let (s_lb, n_lb) = (caller_ctx.steps.len(), caller_dag.nodes.len());
            let mut found_lb: Option<u64> = None;
            if ca_tight_max != Some(0)
                && caller_ctx
                    .prove_ule_depth(caller_dag, one_caller, ca_n, 2)
                    .is_some()
            {
                let mut lb_cands: Vec<u64> = arg_const_lbs.clone();
                let sub_base_off: Option<(u16, u64)> =
                    match caller_dag.nodes.get(ca_n as usize).copied() {
                        Some(SymNode::AddrVal {
                            base: Some(bx),
                            index: None,
                            disp,
                            mask: u64::MAX,
                            ..
                        }) => {
                            let neg = 0u64.wrapping_sub(disp);
                            if neg > 0 && neg <= 65536 {
                                Some((bx, neg))
                            } else {
                                None
                            }
                        }
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: bx,
                            b: bn,
                            cf_in: AbsFlagPub::Const(false),
                        }) => caller_dag
                            .const_of(bn)
                            .filter(|&c| c > 0 && c <= 65536)
                            .map(|c| (bx, c)),
                        _ => None,
                    };
                for st in &caller_ctx.steps {
                    match st.out {
                        Constraint::Ule { a, b } if b == ca_n => {
                            if let Some(c) = caller_dag.const_of(a) {
                                if c > 0 && c <= 65536 && !lb_cands.contains(&c) {
                                    lb_cands.push(c);
                                }
                            }
                        }
                        Constraint::Ult { a, b } if b == ca_n => {
                            if let Some(c) = caller_dag.const_of(a) {
                                let c1 = c.saturating_add(1);
                                if c1 > 0 && c1 <= 65536 && !lb_cands.contains(&c1) {
                                    lb_cands.push(c1);
                                }
                            }
                        }
                        Constraint::Ule { a, b } if sub_base_off.is_some_and(|(bx, _)| b == bx) => {
                            let (_, sub_c) = sub_base_off.unwrap();
                            if let Some(c) = caller_dag.const_of(a) {
                                if c > sub_c
                                    && c - sub_c <= 65536
                                    && !lb_cands.contains(&(c - sub_c))
                                {
                                    lb_cands.push(c - sub_c);
                                }
                            }
                        }
                        Constraint::Ult { a, b } if sub_base_off.is_some_and(|(bx, _)| b == bx) => {
                            let (_, sub_c) = sub_base_off.unwrap();
                            if let Some(c) = caller_dag.const_of(a) {
                                let c1 = c.saturating_add(1);
                                if c1 > sub_c
                                    && c1 - sub_c <= 65536
                                    && !lb_cands.contains(&(c1 - sub_c))
                                {
                                    lb_cands.push(c1 - sub_c);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                let generic_lbs: &[u64] = if is_dyn_cap {
                    &[64u64, 32, 16, 8, 1]
                } else {
                    &[
                        16384u64, 4096, 2048, 512, 256, 128, 64, 54, 42, 32, 28, 24, 22, 20, 17,
                        16, 14, 8, 1,
                    ]
                };
                for &g in generic_lbs {
                    if !lb_cands.contains(&g) {
                        lb_cands.push(g);
                    }
                }
                lb_cands.sort_unstable_by(|a, b| b.cmp(a));
                for &lb in &lb_cands {
                    if ca_tight_max.is_some_and(|m| lb > m) {
                        continue;
                    }
                    let (s_try, n_try) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                    let lb_caller = caller_dag.const_u64(lb);
                    if caller_ctx
                        .prove_ule_depth(caller_dag, lb_caller, ca_n, 2)
                        .is_some()
                    {
                        let lb_c = c_dag.const_u64(lb);
                        c_preconds.push(Constraint::Ule { a: lb_c, b: va_n });
                        found_lb = Some(lb);
                        break;
                    }
                    caller_ctx.rollback_to(caller_dag, s_try, n_try);
                }
            }
            if found_lb.is_none() {
                caller_ctx.rollback_to(caller_dag, s_lb, n_lb);
            }
            if let Some(ck) = ca_key {
                scalar_cache
                    .borrow_mut()
                    .lb
                    .insert((ck, is_dyn_cap), found_lb);
            }
        }
        if is_gen_const && is_dyn_cap {
            if ca_tight_max.is_some_and(|m| m <= 65536) {
                let ub_caller = caller_dag.const_u64(65536);
                if caller_ctx
                    .prove_ule_depth(caller_dag, ca_n, ub_caller, 2)
                    .is_some()
                {
                    let ub_c = c_dag.const_u64(65536);
                    let c_ub = Constraint::Ule { a: va_n, b: ub_c };
                    if !c_preconds.contains(&c_ub) {
                        c_preconds.push(c_ub);
                    }
                }
            }
        }
        if !is_dyn_cap {
            // Directly check `ca_n <= cr.len_node` for every fixed-size callee region `cr`
            // (e.g. `data.len = frame_len - 14 <= 2048 - 14 = 2034`, where `2034` is not in the
            // generic power-of-two UB table below).
            let mut tightest_reg_ub: Option<u64> = None;
            for cr in c_regions.iter().skip(3) {
                if let Some(rl) = c_dag.const_of(cr.len_node) {
                    if rl <= 65536 {
                        let cached_ru = ca_key
                            .and_then(|ck| scalar_cache.borrow().reg_ub.get(&(ck, rl)).copied());
                        let ok_ru = match cached_ru {
                            Some(ok) => {
                                if ok && need_reemit {
                                    let rl_caller = caller_dag.const_u64(rl);
                                    let _ =
                                        caller_ctx.prove_ule_depth(caller_dag, ca_n, rl_caller, 2);
                                }
                                ok
                            }
                            None => {
                                let (s_r, n_r) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                                let rl_caller = caller_dag.const_u64(rl);
                                let ok = caller_ctx
                                    .prove_ule_depth(caller_dag, ca_n, rl_caller, 2)
                                    .is_some();
                                if !ok {
                                    caller_ctx.rollback_to(caller_dag, s_r, n_r);
                                }
                                if let Some(ck) = ca_key {
                                    scalar_cache.borrow_mut().reg_ub.insert((ck, rl), ok);
                                }
                                ok
                            }
                        };
                        if ok_ru {
                            let c_ub = Constraint::Ule {
                                a: va_n,
                                b: cr.len_node,
                            };
                            if !c_preconds.contains(&c_ub) {
                                c_preconds.push(c_ub);
                            }
                            tightest_reg_ub = Some(tightest_reg_ub.map_or(rl, |prev| prev.min(rl)));
                        }
                    }
                }
            }
            if is_gen_const {
                if ca_tight_max.is_some_and(|m| m <= 65536) {
                    let ub_caller = caller_dag.const_u64(65536);
                    if caller_ctx
                        .prove_ule_depth(caller_dag, ca_n, ub_caller, 2)
                        .is_some()
                    {
                        let ub_c = c_dag.const_u64(65536);
                        let c_ub = Constraint::Ule { a: va_n, b: ub_c };
                        if !c_preconds.contains(&c_ub) {
                            c_preconds.push(c_ub);
                        }
                    }
                }
            } else {
                let cached_ub = ca_key.and_then(|ck| {
                    scalar_cache
                        .borrow()
                        .ub
                        .get(&(ck, tightest_reg_ub))
                        .copied()
                });
                if let Some(ub_opt) = cached_ub {
                    if let Some(ub) = ub_opt {
                        if need_reemit {
                            let ub_caller = caller_dag.const_u64(ub);
                            let _ = caller_ctx.prove_ule_depth(caller_dag, ca_n, ub_caller, 3);
                        }
                        let ub_c = c_dag.const_u64(ub);
                        let c_ub = Constraint::Ule { a: va_n, b: ub_c };
                        if !c_preconds.contains(&c_ub) {
                            c_preconds.push(c_ub);
                        }
                    }
                } else {
                    let (s_ub_guard, n_ub_guard) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                    let mut found_extra_ub: Option<u64> = None;
                    let mut emitted_new_ub = false;
                    if caller_ctx
                        .prove_ule_depth(caller_dag, ca_n, max_ub_caller, 2)
                        .is_some()
                    {
                        let mut emitted_ub = tightest_reg_ub.is_some();
                        let exact_ub_cands = collect_callee_scalar_ub_cands(
                            caller_dag,
                            caller_ctx,
                            ca_n,
                            tightest_reg_ub,
                        );
                        for (cand_ub, ub_depth) in exact_ub_cands {
                            let (s_ex, n_ex) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                            let ub_caller = caller_dag.const_u64(cand_ub);
                            if caller_ctx
                                .prove_ule_depth(caller_dag, ca_n, ub_caller, ub_depth)
                                .is_some()
                            {
                                found_extra_ub = Some(cand_ub);
                                let ub_c = c_dag.const_u64(cand_ub);
                                let c_ub = Constraint::Ule { a: va_n, b: ub_c };
                                if !c_preconds.contains(&c_ub) {
                                    c_preconds.push(c_ub);
                                    emitted_new_ub = true;
                                } else {
                                    caller_ctx.rollback_to(caller_dag, s_ex, n_ex);
                                }
                                emitted_ub = true;
                                break;
                            } else {
                                caller_ctx.rollback_to(caller_dag, s_ex, n_ex);
                            }
                        }
                        if !emitted_ub {
                            for &ub in &[
                                16u64, 31, 32, 35, 37, 48, 56, 63, 64, 72, 96, 127, 128, 192, 256,
                                300, 512, 1024, 1500, 2048, 4096, 6226, 6258, 16384, 16385, 16406,
                                65536,
                            ] {
                                let (s_g, n_g) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                                let ub_caller = caller_dag.const_u64(ub);
                                if caller_ctx
                                    .prove_ule_depth(caller_dag, ca_n, ub_caller, 2)
                                    .is_some()
                                {
                                    found_extra_ub = Some(ub);
                                    let ub_c = c_dag.const_u64(ub);
                                    let c_ub = Constraint::Ule { a: va_n, b: ub_c };
                                    if !c_preconds.contains(&c_ub) {
                                        c_preconds.push(c_ub);
                                        emitted_new_ub = true;
                                    } else {
                                        caller_ctx.rollback_to(caller_dag, s_g, n_g);
                                    }
                                    break;
                                } else {
                                    caller_ctx.rollback_to(caller_dag, s_g, n_g);
                                }
                            }
                        }
                    }
                    if !emitted_new_ub {
                        caller_ctx.rollback_to(caller_dag, s_ub_guard, n_ub_guard);
                    }
                    if let Some(ck) = ca_key {
                        scalar_cache
                            .borrow_mut()
                            .ub
                            .insert((ck, tightest_reg_ub), found_extra_ub);
                    }
                }
            }
        }
        // Propagate `(ptr, len)` slice-in-`PublicRo`/`ImageRdata` preconditions (e.g. `.rdata`
        // slices passed inside a struct like `ResponsePlan`), AND bounded `Ite`/dynamic interior
        // pointers into static constant-base global regions (e.g. `&LIVE_NET.tls_cfg.ticket_key`
        // vs `&LIVE_NET.tls_cfg.prev_ticket_key`).
        for (cr_i, cr) in c_regions.iter().enumerate() {
            let is_pub_ro = matches!(cr.kind, RegionKind::PublicRo | RegionKind::ImageRdata);
            let is_static_ptr = !is_pub_ro
                && cr_i >= 3
                && cr_i < first_dyn_cr
                && region_binds.get(cr_i).is_some_and(|rb| {
                    ptr_infos.iter().any(|pi| {
                        pi.hr == rb.caller_region_idx
                            && pi.dyn_off.is_some()
                            && pi.ptr_caller_node == ca_n
                    })
                });
            if !is_pub_ro && !is_static_ptr {
                continue;
            }
            let (Some(rb), Some(rl)) = (c_dag.const_of(cr.base_node), c_dag.const_of(cr.len_node))
            else {
                continue;
            };
            if ca_tight_max.is_some_and(|m| m < rb) {
                continue;
            }
            let (s_ro, n_ro) = (caller_ctx.steps.len(), caller_dag.nodes.len());
            let rb_caller = caller_dag.const_u64(rb);
            let rl_caller = caller_dag.const_u64(rl);
            let off_caller = caller_dag.alu_val(Width::W64, AluOp::Sub, ca_n, rb_caller);
            let ro_base_ok = if let Some(ck) = ca_key {
                let cached = scalar_cache.borrow().ro_base.get(&(ck, rb, rl)).copied();
                match cached {
                    Some(ok) => ok,
                    None => {
                        let ok = caller_ctx
                            .prove_ule_depth(caller_dag, rb_caller, ca_n, 3)
                            .is_some()
                            && caller_ctx
                                .prove_ule_depth(caller_dag, off_caller, rl_caller, 3)
                                .is_some();
                        scalar_cache.borrow_mut().ro_base.insert((ck, rb, rl), ok);
                        ok
                    }
                }
            } else {
                caller_ctx
                    .prove_ule_depth(caller_dag, rb_caller, ca_n, 3)
                    .is_some()
                    && caller_ctx
                        .prove_ule_depth(caller_dag, off_caller, rl_caller, 3)
                        .is_some()
            };
            if !ro_base_ok {
                caller_ctx.rollback_to(caller_dag, s_ro, n_ro);
                continue;
            }
            let mut kept_ro = false;
            let c_lb = Constraint::Ule {
                a: cr.base_node,
                b: va_n,
            };
            if !c_preconds.contains(&c_lb) {
                c_preconds.push(c_lb);
                kept_ro = true;
            }
            let off_c = c_dag.alu_val(Width::W64, AluOp::Sub, va_n, cr.base_node);
            let c_off_ub = Constraint::Ule {
                a: off_c,
                b: cr.len_node,
            };
            if !c_preconds.contains(&c_off_ub) {
                c_preconds.push(c_off_ub);
                kept_ro = true;
            }
            if is_static_ptr {
                if let Some(off_max) = caller_ctx.tight_const_max_of(caller_dag, off_caller) {
                    if off_max < rl {
                        let (s_om, n_om) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                        let om_caller = caller_dag.const_u64(off_max);
                        if caller_ctx
                            .prove_ule_depth(caller_dag, off_caller, om_caller, 3)
                            .is_some()
                        {
                            let om_c = c_dag.const_u64(off_max);
                            let c_om = Constraint::Ule { a: off_c, b: om_c };
                            if !c_preconds.contains(&c_om) {
                                c_preconds.push(c_om);
                                kept_ro = true;
                            }
                        } else {
                            caller_ctx.rollback_to(caller_dag, s_om, n_om);
                        }
                    }
                }
            }
            // Pair a slice pointer with its adjacent slice length (`idx_a + 1`),
            // its sibling ABI register pair `(RCX, RDX)` / `(RDX, R8)` / `(R8, R9)`,
            // the split Win64 pair `(R9, StackArgRo[0])`, or adjacent `StackArgRo`
            // pairs `(off, off + 8)`.
            let mut len_cands: Vec<(u16, u16)> = Vec::new();
            if idx_a + 1 < scalar_vars.len() {
                len_cands.push(scalar_vars[idx_a + 1]);
            }
            let mut push_len_node = |ln: u16| {
                if let Some(&pair) = scalar_vars.iter().find(|&&(v, _)| v == ln) {
                    if !len_cands.contains(&pair) {
                        len_cands.push(pair);
                    }
                }
            };
            for (p_reg, l_reg) in [(REG_RCX, REG_RDX), (REG_RDX, REG_R8), (REG_R8, REG_R9)] {
                let p_base = (p_reg as usize) * 8;
                let l_base = (l_reg as usize) * 8;
                if let (
                    AbsByte::PubExpr {
                        node: pn,
                        byte_idx: 0,
                    },
                    AbsByte::PubExpr {
                        node: ln,
                        byte_idx: 0,
                    },
                ) = (c_entry_regs[p_base], c_entry_regs[l_base])
                {
                    if pn == va_n {
                        push_len_node(ln);
                    }
                }
            }
            if let AbsByte::PubExpr {
                node: pn,
                byte_idx: 0,
            } = c_entry_regs[(REG_R9 as usize) * 8]
            {
                if pn == va_n {
                    if let Some(ov_l) = c_entry_ovs
                        .iter()
                        .find(|ov| ov.region_idx == 2 && ov.off == 0)
                    {
                        if let AbsByte::PubExpr {
                            node: ln,
                            byte_idx: 0,
                        } = ov_l.val
                        {
                            push_len_node(ln);
                        }
                    }
                }
            }
            for ov in &c_entry_ovs {
                if ov.region_idx == 2 && (ov.off % 8) == 0 {
                    if let AbsByte::PubExpr {
                        node: pn,
                        byte_idx: 0,
                    } = ov.val
                    {
                        if pn == va_n {
                            if let Some(ov_l) = c_entry_ovs
                                .iter()
                                .find(|o2| o2.region_idx == 2 && o2.off == ov.off + 8)
                            {
                                if let AbsByte::PubExpr {
                                    node: ln,
                                    byte_idx: 0,
                                } = ov_l.val
                                {
                                    push_len_node(ln);
                                }
                            }
                        }
                    }
                }
            }
            let mut kept_end = false;
            for (vb_n, cb_n) in len_cands {
                let cb_key = scalar_key_of(caller_dag, base_caller_nodes, cb_n);
                let pair_key = ca_key.zip(cb_key);
                let cached_end = pair_key.and_then(|(ka, kb)| {
                    scalar_cache.borrow().ro_end.get(&(ka, kb, rb, rl)).copied()
                });
                let (s_end, n_end) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                let end_ok = match cached_end {
                    Some(ok) => ok,
                    None => {
                        let ok = caller_ctx
                            .prove_ule_depth(caller_dag, cb_n, rl_caller, 3)
                            .is_some()
                            && caller_ctx
                                .prove_no_overflow_add_depth(caller_dag, off_caller, cb_n, 4)
                                .is_some()
                            && {
                                let end_caller =
                                    caller_dag.alu_val(Width::W64, AluOp::Add, off_caller, cb_n);
                                caller_ctx
                                    .prove_ule_depth(caller_dag, end_caller, rl_caller, 3)
                                    .is_some()
                            };
                        if let Some((ka, kb)) = pair_key {
                            scalar_cache
                                .borrow_mut()
                                .ro_end
                                .insert((ka, kb, rb, rl), ok);
                        }
                        ok
                    }
                };
                let mut pair_kept = false;
                if end_ok {
                    let c_no = Constraint::NoOverflowAdd { a: off_c, b: vb_n };
                    if !c_preconds.contains(&c_no) {
                        c_preconds.push(c_no);
                        kept_ro = true;
                        pair_kept = true;
                    }
                    let end_c = c_dag.alu_val(Width::W64, AluOp::Add, off_c, vb_n);
                    let c_end = Constraint::Ule {
                        a: end_c,
                        b: cr.len_node,
                    };
                    if !c_preconds.contains(&c_end) {
                        c_preconds.push(c_end);
                        kept_ro = true;
                        pair_kept = true;
                    }
                }
                if pair_kept {
                    kept_end = true;
                } else {
                    caller_ctx.rollback_to(caller_dag, s_end, n_end);
                }
            }
            let _ = kept_end;
            if !kept_ro {
                caller_ctx.rollback_to(caller_dag, s_ro, n_ro);
            }
        }
        for idx_b in 0..scalar_vars.len() {
            if idx_a == idx_b {
                continue;
            }
            let (vb_n, cb_n) = scalar_vars[idx_b];
            let vb_is_gen = gen_const_vars.contains(&vb_n);
            let any_gen = is_gen_const || vb_is_gen;
            if any_gen && !c_regions.iter().skip(3).any(|r| r.len_node == vb_n) {
                continue;
            }
            let pair_key = if any_gen {
                None
            } else {
                ca_key.zip(scalar_keys[idx_b])
            };
            let cached_ord =
                pair_key.and_then(|pk| scalar_cache.borrow().pair_ord.get(&pk).copied());
            if let Some(ord_opt) = cached_ord {
                if let Some((is_ult, gap_opt)) = ord_opt {
                    let eff_ult = if is_ult {
                        if caller_ctx
                            .find_step(&Constraint::Ult { a: ca_n, b: cb_n })
                            .is_some()
                            || caller_ctx
                                .prove_ult_depth(caller_dag, ca_n, cb_n, 2)
                                .is_some()
                        {
                            Some(true)
                        } else if caller_ctx
                            .find_step(&Constraint::Ule { a: ca_n, b: cb_n })
                            .is_some()
                            || caller_ctx
                                .prove_ule_depth(caller_dag, ca_n, cb_n, 3)
                                .is_some()
                        {
                            Some(false)
                        } else {
                            None
                        }
                    } else if !need_reemit
                        || caller_ctx
                            .find_step(&Constraint::Ule { a: ca_n, b: cb_n })
                            .is_some()
                        || caller_ctx
                            .prove_ule_depth(caller_dag, ca_n, cb_n, 3)
                            .is_some()
                    {
                        Some(false)
                    } else {
                        None
                    };
                    if let Some(actual_ult) = eff_ult {
                        let c_ord = if actual_ult {
                            Constraint::Ult { a: va_n, b: vb_n }
                        } else {
                            Constraint::Ule { a: va_n, b: vb_n }
                        };
                        if !c_preconds.contains(&c_ord) {
                            c_preconds.push(c_ord);
                        }
                        if let Some(gap) = gap_opt {
                            let gap_ok = if need_reemit {
                                let diff_caller =
                                    caller_dag.alu_val(Width::W64, AluOp::Sub, cb_n, ca_n);
                                let _ = caller_ctx.normalize_node(caller_dag, diff_caller);
                                let cgap_caller = caller_dag.const_u64(gap);
                                caller_ctx
                                    .prove_ule_depth(caller_dag, cgap_caller, diff_caller, 2)
                                    .is_some()
                            } else {
                                true
                            };
                            if gap_ok {
                                let diff_c = c_dag.alu_val(Width::W64, AluOp::Sub, vb_n, va_n);
                                let cgap_c = c_dag.const_u64(gap);
                                c_preconds.push(Constraint::Ule {
                                    a: cgap_c,
                                    b: diff_c,
                                });
                            }
                        }
                    }
                }
                continue;
            }
            let ule_d = if matches!(
                caller_dag.nodes.get(cb_n as usize),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    ..
                })
            ) {
                3
            } else {
                2
            };
            let (s_ord, n_ord) = (caller_ctx.steps.len(), caller_dag.nodes.len());
            let mut proved_kind: Option<bool> = None; // Some(true)=Ult, Some(false)=Ule
            if !any_gen
                && caller_ctx
                    .prove_ult_depth(caller_dag, ca_n, cb_n, 2)
                    .is_some()
            {
                proved_kind = Some(true);
                let c_ult = Constraint::Ult { a: va_n, b: vb_n };
                if !c_preconds.contains(&c_ult) {
                    c_preconds.push(c_ult);
                } else {
                    caller_ctx.rollback_to(caller_dag, s_ord, n_ord);
                }
            } else {
                caller_ctx.rollback_to(caller_dag, s_ord, n_ord);
                let (s_ule, n_ule) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                if caller_ctx
                    .prove_ule_depth(caller_dag, ca_n, cb_n, ule_d)
                    .is_some()
                {
                    proved_kind = Some(false);
                    let c_ule = Constraint::Ule { a: va_n, b: vb_n };
                    if !c_preconds.contains(&c_ule) {
                        c_preconds.push(c_ule);
                    } else {
                        caller_ctx.rollback_to(caller_dag, s_ule, n_ule);
                    }
                } else {
                    caller_ctx.rollback_to(caller_dag, s_ule, n_ule);
                }
            }
            let mut found_gap: Option<u64> = None;
            if let Some(is_ult) = proved_kind {
                let (s_gap, n_gap) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                let diff_caller = caller_dag.alu_val(Width::W64, AluOp::Sub, cb_n, ca_n);
                let mut gap_cands: Vec<u64> = Vec::with_capacity(6);
                let (norm_diff, _) = caller_ctx.normalize_node(caller_dag, diff_caller);
                if !any_gen && !dyn_cap_vars.contains(&vb_n) {
                    if let Some(exact_d) = caller_dag.eval_ground_u64(norm_diff) {
                        if exact_d > 1 && exact_d <= 1024 {
                            gap_cands.push(exact_d);
                        }
                    }
                }
                for &g in &[22u64, 16u64, 8u64, 6u64, 4u64] {
                    if !gap_cands.contains(&g) {
                        gap_cands.push(g);
                    }
                }
                for gap in gap_cands {
                    let (s_g, n_g) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                    let cgap_caller = if gap == 16 {
                        c16_caller
                    } else {
                        caller_dag.const_u64(gap)
                    };
                    if caller_ctx
                        .prove_ule_depth(caller_dag, cgap_caller, diff_caller, 2)
                        .is_some()
                    {
                        let diff_c = c_dag.alu_val(Width::W64, AluOp::Sub, vb_n, va_n);
                        let cgap_c = c_dag.const_u64(gap);
                        c_preconds.push(Constraint::Ule {
                            a: cgap_c,
                            b: diff_c,
                        });
                        found_gap = Some(gap);
                        break;
                    }
                    caller_ctx.rollback_to(caller_dag, s_g, n_g);
                }
                if found_gap.is_none() {
                    caller_ctx.rollback_to(caller_dag, s_gap, n_gap);
                }
                if let Some(pk) = pair_key {
                    scalar_cache
                        .borrow_mut()
                        .pair_ord
                        .insert(pk, Some((is_ult, found_gap)));
                }
            } else if let Some(pk) = pair_key {
                scalar_cache.borrow_mut().pair_ord.insert(pk, None);
            }
        }
    }

    let mut c_entry_core = SymCoreState {
        regs: c_entry_regs,
        flags: SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: match post_push_core.flags.df {
                AbsFlag::Const(b) => AbsFlag::Const(b),
                _ => AbsFlag::Const(false),
            },
            if_flag: if m2_stack_top.is_some() {
                match post_push_core.flags.if_flag {
                    AbsFlag::Const(b) => AbsFlag::Const(b),
                    _ => AbsFlag::Secret,
                }
            } else {
                AbsFlag::Secret
            },
        },
        rip: target,
    };

    // Promote zero-extended argument registers `[PubExpr(cn, 0..wb), Const(0)*(8-wb)]` to full
    // 64-bit `PubExpr(cn, 0..8)` when `c_preconds` already bounds `cn <= wb_max`, so callees like
    // `memcpy` (`cmp r8, rcx`) preserve the precondition bounds on `r8` instead of allocating a
    // fresh unbounded variable.
    for r in 0usize..16usize {
        if r == (REG_RSP as usize) {
            continue;
        }
        let rbase = r * 8;
        let AbsByte::PubExpr {
            node: cn,
            byte_idx: 0,
        } = c_entry_core.regs[rbase]
        else {
            continue;
        };
        for wb in [4usize, 2, 1] {
            let matches_zext = (1..wb).all(|k| {
                c_entry_core.regs[rbase + k]
                    == AbsByte::PubExpr {
                        node: cn,
                        byte_idx: k as u8,
                    }
            }) && (wb..8)
                .all(|k| c_entry_core.regs[rbase + k] == AbsByte::Const(0));
            if matches_zext {
                let wb_max = if wb == 4 {
                    u32::MAX as u64
                } else if wb == 2 {
                    u16::MAX as u64
                } else {
                    u8::MAX as u64
                };
                let bounded = c_preconds.iter().any(|c| match *c {
                    Constraint::Ule { a, b } => {
                        a == cn && c_dag.const_of(b).is_some_and(|v| v <= wb_max)
                    }
                    _ => false,
                });
                if bounded {
                    for k in wb..8 {
                        c_entry_core.regs[rbase + k] = AbsByte::PubExpr {
                            node: cn,
                            byte_idx: k as u8,
                        };
                    }
                }
                break;
            }
        }
    }

    if target_uses_simd {
        c_entry_prs.clear();
    }

    let m3_shape_suffix = if is_m3 {
        format!(";m3_prs={c_entry_prs:?}")
    } else {
        String::new()
    };
    let shape_suffix = &m3_shape_suffix;
    let shape_key = format!(
        "vars={};enodes={:?};regs={:?};invs={:?};ec={:?};eo={:?}{shape_suffix}",
        c_dag.num_vars,
        &c_dag.nodes[..entry_prefix_nodes_len],
        c_regions,
        c_region_invs,
        c_entry_core,
        c_entry_ovs
    );

    let sig_key = format!(
        "vars={};nodes={:?};regs={:?};invs={:?};pre={:?};ec={:?};eo={:?}{shape_suffix}",
        c_dag.num_vars,
        c_dag.nodes,
        c_regions,
        c_region_invs,
        c_preconds,
        c_entry_core,
        c_entry_ovs
    );

    Ok((
        c_dag,
        var_subst,
        c_ret_node,
        c_preconds,
        c_regions,
        c_region_invs,
        c_entry_core,
        c_entry_ovs,
        region_binds,
        c_entry_prs,
        sig_key,
        shape_key,
    ))
}
