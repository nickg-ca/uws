//! Release-point (`RP-1..RP-10`) witness synthesis at instruction and terminator RIPs.

use super::SecrecyExplorerConfig;
use super::calls_analysis::classify_caller_ptr;
use super::join::prove_constraint_in_ctx;
use uws_ct_dag::dag::{
    ProofCtx, REG_RSP, SymDag, build_pack_for_width, node_fits_width,
    prove_sum_no_overflow_and_ule, read_reg_local,
};
use uws_x86_ct::isa::model::{AluOp, MemAddr, ReleaseValSource, ReleaseWhat, Width};
use uws_x86_ct::symbolic::cert::{MAX_PUB_RANGES, PubMemRange, ReleaseWitness};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlagPub, Constraint, FreshVarDecl, MemRegionSpec, SymNode, TrackedMemByte,
    lookup_override_abs_exec, region_uses_overrides_exec, sym_node_eq,
};
use uws_x86_ct::symbolic::release::check_release_val_source_exec;
use uws_x86_ct::symbolic::step::{MemAccessCert, PubOpHint, SymCoreState};

#[allow(clippy::too_many_arguments)]
fn resolve_release_val_source(
    fn_name: &str,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    src: ReleaseValSource,
    cached_rsp_hint: &mut Option<PubOpHint>,
) -> Result<(u16, Option<u16>, Option<MemAccessCert>), String> {
    let ensure_rsp_hint = |dag: &mut SymDag,
                           ctx: &mut ProofCtx,
                           cached: &mut Option<PubOpHint>|
     -> Result<PubOpHint, String> {
        if let Some(h) = *cached {
            return Ok(h);
        }
        let aw_rsp = read_reg_local(&core.regs, REG_RSP, Width::W64, true);
        let h = ctx
            .prove_word_pub_masked(dag, &aw_rsp, Width::W64)
            .ok_or_else(|| format!("{fn_name}: release @ 0x{:x} has non-public RSP", core.rip))?;
        *cached = Some(h);
        Ok(h)
    };

    let res = match src {
        ReleaseValSource::Const(c) => (dag.const_u64(c), None, None),
        ReleaseValSource::Reg { reg, width } => {
            if reg >= 16 {
                return Err(format!("{fn_name}: invalid release reg {reg}"));
            }
            let aw = read_reg_local(&core.regs, reg, width, true);
            let mut h = ctx.prove_word_pub_masked(dag, &aw, width).ok_or_else(|| {
                format!(
                    "{fn_name}: release Reg(r{reg}, {width:?}) @ 0x{:x} is not public",
                    core.rip
                )
            })?;
            if !node_fits_width(&dag.nodes, width, h.node) {
                let pb = build_pack_for_width(aw, width);
                let pn = dag.pack_bytes(pb);
                h = PubOpHint {
                    node: pn,
                    eq_step: None,
                };
            }
            (h.node, h.eq_step, None)
        }
        ReleaseValSource::StackAddr { disp } => {
            let h_rsp = ensure_rsp_hint(dag, ctx, cached_rsp_hint)?;
            if disp == 0 {
                (h_rsp.node, None, None)
            } else {
                let addr = MemAddr {
                    base: Some(REG_RSP),
                    index: None,
                    disp: disp as i64,
                    rip_rel: false,
                };
                let mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        core.rip,
                        Width::W8,
                        false,
                    )
                    .ok_or_else(|| {
                        format!(
                            "{fn_name}: release StackAddr({disp}) @ 0x{:x} OOB",
                            core.rip
                        )
                    })?;
                let eq_step = if mc.addr_node == mc.raw_addr_node {
                    None
                } else {
                    Some(
                        ctx.prove_eq(dag, mc.raw_addr_node, mc.addr_node)
                            .ok_or_else(|| {
                                format!(
                                    "{fn_name}: release StackAddr({disp}) @ 0x{:x} eq failed",
                                    core.rip
                                )
                            })?,
                    )
                };
                (mc.addr_node, eq_step, Some(mc))
            }
        }
        ReleaseValSource::StackSlot { disp, width } => {
            let _ = ensure_rsp_hint(dag, ctx, cached_rsp_hint)?;
            let addr = MemAddr {
                base: Some(REG_RSP),
                index: None,
                disp: disp as i64,
                rip_rel: false,
            };
            let mc = ctx
                .prove_mem_access(
                    dag, regions, rdata_base, rdata, &core.regs, addr, core.rip, width, true,
                )
                .ok_or_else(|| {
                    format!(
                        "{fn_name}: release StackSlot({disp}, {width:?}) @ 0x{:x} OOB",
                        core.rip
                    )
                })?;
            let c_off = mc.const_off.ok_or_else(|| {
                format!(
                    "{fn_name}: release StackSlot({disp}) @ 0x{:x} non-constant offset",
                    core.rip
                )
            })?;
            let r_idx = mc.region_idx;
            let wb = width.byte_len();
            let mut bytes = [AbsByte::Secret; 8];
            for k in 0..wb {
                bytes[k] =
                    lookup_override_abs_exec(overrides, overrides.len(), r_idx, c_off + k as u32);
            }
            let aw_mem = uws_x86_ct::symbolic::domain::AbsWord { bytes };
            let mut h = ctx
                .prove_word_pub_masked(dag, &aw_mem, width)
                .ok_or_else(|| {
                    format!(
                        "{fn_name}: release StackSlot({disp}, {width:?}) @ 0x{:x} holds non-public value",
                        core.rip
                    )
                })?;
            if !node_fits_width(&dag.nodes, width, h.node) {
                let pb = build_pack_for_width(aw_mem, width);
                let pn = dag.pack_bytes(pb);
                h = PubOpHint {
                    node: pn,
                    eq_step: None,
                };
            }
            (h.node, h.eq_step, Some(mc))
        }
    };

    if !check_release_val_source_exec(
        &dag.nodes,
        dag.num_vars,
        regions,
        &ctx.steps,
        rdata_base,
        rdata,
        &core.regs,
        overrides,
        overrides.len(),
        src,
        res.0,
        res.1,
        *cached_rsp_hint,
        res.2,
    ) {
        return Err(format!(
            "{fn_name}: check_release_val_source_exec failed for {src:?} @ 0x{:x}",
            core.rip
        ));
    }
    Ok(res)
}

/// Apply every `ReleasePointSpec` configured at `core.rip` in ascending `rp_idx` order.
#[allow(clippy::too_many_arguments)]
pub(super) fn apply_releases_at_rip(
    fn_name: &str,
    m3: &SecrecyExplorerConfig,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    fresh_vars: &mut Vec<FreshVarDecl>,
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &[TrackedMemByte],
    cur_prs: &mut Vec<PubMemRange>,
) -> Result<Vec<ReleaseWitness>, String> {
    let Some(rp_indices) = m3.rps_by_rip.get(&core.rip) else {
        return Ok(Vec::new());
    };
    let mut witnesses = Vec::with_capacity(rp_indices.len());
    for &ri in rp_indices {
        let rp = m3.rps[ri];
        debug_assert_eq!(rp.rip, core.rip);
        match rp.what {
            ReleaseWhat::Reg { reg, width } => {
                if reg >= 16 {
                    return Err(format!("{fn_name}: invalid release reg {reg}"));
                }
                let fv = dag.alloc_var();
                if fv != *cur_var {
                    return Err(format!(
                        "{fn_name}: M3 reg release fresh var out of sync ({fv} != {})",
                        *cur_var
                    ));
                }
                *cur_var += 1;
                fresh_vars.push(FreshVarDecl::Unconstrained);
                let var_node = dag.var(fv);
                let base_idx = (reg as usize) * 8;
                let nb = width.byte_len();
                for k in 0..nb {
                    core.regs[base_idx + k] = AbsByte::PubExpr {
                        node: var_node,
                        byte_idx: k as u8,
                    };
                }
                witnesses.push(ReleaseWitness::Reg {
                    rp_idx: ri as u16,
                    var_node,
                });
            }
            ReleaseWhat::MemSlice {
                ptr_src,
                len_src,
                max_len,
            } => {
                if cur_prs.len() >= MAX_PUB_RANGES {
                    return Err(format!(
                        "{fn_name}: exceeded MAX_PUB_RANGES ({MAX_PUB_RANGES}) at 0x{:x}",
                        core.rip
                    ));
                }
                let mut cached_rsp_hint = None;
                let (ptr_node, ptr_eq_step, ptr_slot_mem) = resolve_release_val_source(
                    fn_name,
                    regions,
                    rdata_base,
                    rdata,
                    dag,
                    ctx,
                    core,
                    overrides,
                    ptr_src,
                    &mut cached_rsp_hint,
                )?;
                let (len_node, len_eq_step, len_slot_mem) = resolve_release_val_source(
                    fn_name,
                    regions,
                    rdata_base,
                    rdata,
                    dag,
                    ctx,
                    core,
                    overrides,
                    len_src,
                    &mut cached_rsp_hint,
                )?;
                let len_bound_step = match dag.nodes[len_node as usize] {
                    SymNode::Const(c) => {
                        if c > max_len {
                            return Err(format!(
                                "{fn_name}: MemSlice const len {c} exceeds max_len {max_len} at 0x{:x}",
                                core.rip
                            ));
                        }
                        None
                    }
                    _ => {
                        let max_node = dag.const_u64(max_len);
                        let step = prove_constraint_in_ctx(
                            dag,
                            ctx,
                            Constraint::Ule {
                                a: len_node,
                                b: max_node,
                            },
                        )
                        .ok_or_else(|| {
                            format!(
                                "{fn_name}: MemSlice len={len_node} ({:?}) could not be proven <= max_len {max_len} at 0x{:x}",
                                dag.nodes.get(len_node as usize),
                                core.rip
                            )
                        })?;
                        Some(step)
                    }
                };
                let (region_idx, const_off_opt, dyn_off_opt) =
                    classify_caller_ptr(dag, ctx, regions, ptr_node).ok_or_else(|| {
                        format!(
                            "{fn_name}: MemSlice pointer node {ptr_node} ({:?}) @ 0x{:x} does not point into any region",
                            dag.nodes.get(ptr_node as usize),
                            core.rip
                        )
                    })?;
                let reg = regions[region_idx as usize];
                if !region_uses_overrides_exec(reg.kind) || reg.is_dma {
                    return Err(format!(
                        "{fn_name}: MemSlice release @ 0x{:x} targets non-promotable region {region_idx} ({:?}, dma={})",
                        core.rip, reg.kind, reg.is_dma
                    ));
                }
                let off_node = if let Some(co) = const_off_opt {
                    dag.const_u64(co as u64)
                } else {
                    dyn_off_opt.ok_or_else(|| {
                        format!(
                            "{fn_name}: MemSlice release missing offset at 0x{:x}",
                            core.rip
                        )
                    })?
                };
                let (off_add_node, off_eq_step) =
                    if sym_node_eq(dag.nodes[off_node as usize], SymNode::Const(0)) {
                        let eq = if reg.base_node == ptr_node {
                            None
                        } else {
                            Some(ctx.prove_eq(dag, reg.base_node, ptr_node).ok_or_else(|| {
                                format!("{fn_name}: MemSlice base != ptr at 0x{:x}", core.rip)
                            })?)
                        };
                        (ptr_node, eq)
                    } else {
                        let sum_n = dag.alu_val_cf(
                            Width::W64,
                            AluOp::Add,
                            reg.base_node,
                            off_node,
                            AbsFlagPub::Const(false),
                        );
                        let eq = if sum_n == ptr_node {
                            None
                        } else {
                            Some(ctx.prove_eq(dag, sum_n, ptr_node).ok_or_else(|| {
                                format!(
                                    "{fn_name}: MemSlice base+off != ptr at 0x{:x} ({:?} vs {:?})",
                                    core.rip,
                                    dag.nodes[sum_n as usize],
                                    dag.nodes[ptr_node as usize]
                                )
                            })?)
                        };
                        (sum_n, eq)
                    };
                let (end_add_node, end_no_ovf_step, end_bound_step) =
                    prove_sum_no_overflow_and_ule(dag, ctx, off_node, len_node, reg.len_node)
                        .ok_or_else(|| {
                            format!(
                                "{fn_name}: MemSlice [off={off_node}, len={len_node}] exceeds region {region_idx} bound {} at 0x{:x}",
                                reg.len_node, core.rip
                            )
                        })?;
                cur_prs.push(PubMemRange {
                    region_idx,
                    off_node,
                    len_node,
                });
                witnesses.push(ReleaseWitness::MemSlice {
                    rp_idx: ri as u16,
                    region_idx,
                    rsp_hint: cached_rsp_hint,
                    ptr_node,
                    ptr_eq_step,
                    ptr_slot_mem,
                    off_node,
                    off_add_node,
                    off_eq_step,
                    len_node,
                    len_eq_step,
                    len_slot_mem,
                    len_bound_step,
                    end_add_node,
                    end_no_ovf_step,
                    end_bound_step,
                });
            }
        }
    }
    Ok(witnesses)
}
