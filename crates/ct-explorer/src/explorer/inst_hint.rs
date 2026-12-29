//! Per-instruction certificate hint (`InstCertHint`) and memory-invariant attachment.

use super::join::prove_constraint_in_ctx;
use uws_ct_dag::dag::{
    ProofCtx, REG_RAX, REG_RBP, REG_RCX, REG_RDX, REG_RSP, SymDag, abs_word_const,
    lookup_override_local, raw_word_node_w64, read_reg_local,
};
use uws_x86_ct::isa::model::{
    AluOp, MemAddr, MulForm, Operand, PortOperand, RegOrMem, ShiftCount, UnaryOp, Width, X86Inst,
    cpuid_leaf_uses_ecx,
};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, AbsFlagPub, AbsWord, Constraint, FlagId, FreshVarDecl, MemRegionSpec,
    ProofRule, RegionDefault, RegionKind, RegionValInv, RegionValInvKind, SecRangeTable, SymNode,
    TrackedMemByte, region_is_pub_ro_exec, region_uses_overrides_exec,
};
use uws_x86_ct::symbolic::step::{
    InstCertHint, MAX_OVERRIDES, MemAccessCert, MemSubRangeCert, PubOpHint, StoreInvValCert,
    SymCoreState, check_mem_addr_is_node,
};

pub(super) fn empty_hint() -> InstCertHint {
    InstCertHint {
        mem_dst: None,
        mem_src: None,
        op1_pub: None,
        op2_pub: None,
        op3_pub: None,
        res_node: None,
        res_hi_node: None,
        aux_node: None,
        aux_step: None,
        flag_nodes: [None; 6],
        st_promote: None,
    }
}

fn try_reg_pub(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regs: &[AbsByte; 128],
    reg: u8,
    w: Width,
    has_rex: bool,
) -> Option<PubOpHint> {
    let aw = read_reg_local(regs, reg, w, has_rex);
    ctx.prove_word_pub_masked(dag, &aw, w)
}

pub(super) fn alloc_override_buf() -> Vec<TrackedMemByte> {
    vec![
        TrackedMemByte {
            region_idx: 0,
            off: 0,
            val: AbsByte::Secret,
        };
        MAX_OVERRIDES
    ]
}

pub(super) fn read_mem_local(
    dag: &SymDag,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    overrides: &[TrackedMemByte],
    w: Width,
    mc: &MemAccessCert,
) -> AbsWord {
    let wb = w.byte_len();
    let r = regions[mc.region_idx as usize];
    if let (RegionKind::ImageRdata, Some(c_off)) = (r.kind, mc.const_off) {
        if let Some(cb) = dag.const_of(r.base_node) {
            if cb >= rdata_base {
                let base_rel = (cb - rdata_base) as usize;
                let off = c_off as usize;
                if base_rel <= rdata.len()
                    && off <= rdata.len() - base_rel
                    && rdata.len() - base_rel - off >= wb
                {
                    let r_off = base_rel + off;
                    let mut val = 0u64;
                    for k in 0..wb {
                        val |= (rdata[r_off + k] as u64) << (8 * k);
                    }
                    return abs_word_const(val);
                }
            }
        }
    }
    if region_is_pub_ro_exec(r.kind) {
        if let Some(lpn) = mc.load_pub_node {
            return uws_ct_dag::dag::abs_word_from_node_width(lpn, w);
        }
    }
    if region_uses_overrides_exec(r.kind) {
        if let Some(lpn) = mc.load_pub_node {
            return uws_ct_dag::dag::abs_word_from_node_width(lpn, w);
        }
        if let Some(c_off) = mc.const_off {
            let mut bytes = [AbsByte::Secret; 8];
            for k in 0..wb {
                bytes[k] = lookup_override_local(overrides, mc.region_idx, c_off + (k as u32))
                    .unwrap_or(AbsByte::Secret);
            }
            return AbsWord { bytes };
        }
    }
    uws_ct_dag::dag::abs_word_secret()
}

#[allow(clippy::too_many_arguments)]
fn read_rm_pub_after_cert(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    regs: &[AbsByte; 128],
    overrides: &[TrackedMemByte],
    rm: RegOrMem,
    w: Width,
    has_rex: bool,
    mc_opt: Option<&MemAccessCert>,
) -> Option<PubOpHint> {
    let aw = match rm {
        RegOrMem::Reg(r) => read_reg_local(regs, r, w, has_rex),
        RegOrMem::Mem(_) => read_mem_local(dag, regions, rdata_base, rdata, overrides, w, mc_opt?),
    };
    ctx.prove_word_pub_masked(dag, &aw, w)
}

#[allow(clippy::too_many_arguments)]
fn read_op_pub_after_cert(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    regs: &[AbsByte; 128],
    overrides: &[TrackedMemByte],
    op: Operand,
    w: Width,
    has_rex: bool,
    mc_opt: Option<&MemAccessCert>,
) -> Option<PubOpHint> {
    let aw = match op {
        Operand::Imm(imm) => abs_word_const((imm as u64) & uws_ct_dag::dag::width_mask(w)),
        Operand::Reg(r) => read_reg_local(regs, r, w, has_rex),
        Operand::Mem(_) => read_mem_local(dag, regions, rdata_base, rdata, overrides, w, mc_opt?),
    };
    ctx.prove_word_pub_masked(dag, &aw, w)
}

/// Returns `true` when byte `(region_idx, off)` lies within an active `RegionValInv` slot
/// (optionally restricting to `PtrInRegion` invariants), so cached `PubExpr` overrides do not
/// shadow the invariant at callee entry.
pub fn byte_covered_by_region_inv(
    invs: &[RegionValInv],
    region_idx: u8,
    off: u32,
    ptr_only: bool,
) -> bool {
    invs.iter().any(|inv| {
        if inv.region_idx != region_idx
            || inv.stride == 0
            || off < inv.start_off
            || off >= inv.end_off
        {
            return false;
        }
        if ptr_only && !matches!(inv.kind, RegionValInvKind::PtrInRegion { .. }) {
            return false;
        }
        let rem = (off - inv.start_off) % inv.stride;
        let wb = inv.width_exec().byte_len() as u32;
        rem >= inv.field_off && rem < inv.field_off.saturating_add(wb)
    })
}

#[allow(clippy::too_many_arguments)]
fn tighten_load_sub_range_for_strided(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    wb: u64,
    stride: u32,
    num_ranges: u8,
    ranges: SecRangeTable,
    mc: &mut MemAccessCert,
) -> bool {
    if stride == 0 {
        return false;
    }
    let lo = mc.sub_range.map_or(0u32, |s| s.lo);
    let lo_const_node = mc.sub_range.map_or(0u16, |s| s.lo_const_node);
    let lo_step = mc.sub_range.and_then(|s| s.lo_step);
    let stride64 = stride as u64;
    let slot_base = ((lo as u64) / stride64) * stride64;
    let lo_in = (lo as u64) % stride64;
    let tbl = [
        ranges.r0, ranges.r1, ranges.r2, ranges.r3, ranges.r4, ranges.r5, ranges.r6, ranges.r7,
    ];
    let n_ranges = (num_ranges as usize).min(tbl.len());
    if tbl[..n_ranges]
        .iter()
        .any(|r| r.start < r.end && lo_in >= (r.start as u64) && lo_in < (r.end as u64))
    {
        return false;
    }
    let cand_hi_in = tbl[..n_ranges]
        .iter()
        .filter_map(|r| ((r.start as u64) > lo_in).then_some(r.start as u64))
        .min()
        .unwrap_or(stride64);
    let Some(cand_hi) = slot_base.checked_add(cand_hi_in) else {
        return false;
    };
    if cand_hi <= (lo as u64)
        || cand_hi > (u32::MAX as u64)
        || mc.sub_range.is_some_and(|sr| cand_hi >= (sr.hi as u64))
    {
        return false;
    }

    let (s0, n0) = (ctx.steps.len(), dag.nodes.len());
    let hcn = dag.const_u64(cand_hi);
    let off_plus_wb = if wb > 1 {
        match dag.nodes.get(mc.off_node as usize).copied() {
            Some(SymNode::AddrVal {
                base: Some(b),
                index: None,
                scale: 1,
                disp,
                mask: u64::MAX,
            }) if disp < (1u64 << 32) => Some(dag.addr_offset(b, disp + wb)),
            _ => Some(dag.addr_offset(mc.off_node, wb)),
        }
    } else {
        None
    };
    let direct = if wb == 1 {
        ctx.prove_ult(dag, mc.off_node, hcn)
    } else {
        ctx.prove_ule(dag, mc.wb_add_node, hcn).or_else(|| {
            ctx.rollback_to(dag, s0, n0);
            let ow = off_plus_wb?;
            if ow == mc.wb_add_node {
                return None;
            }
            let u_off = ctx.prove_ule(dag, ow, hcn)?;
            let eq_w = ctx.prove_eq(dag, ow, mc.wb_add_node)?;
            super::secrecy_pub_ranges::subst_ule(
                dag,
                ctx,
                ow,
                mc.wb_add_node,
                u_off,
                eq_w,
                true,
                hcn,
            )
        })
    };
    let hs_opt = direct.or_else(|| {
        ctx.rollback_to(dag, s0, n0);
        if wb <= 1 {
            return None;
        }
        let n_steps = ctx.steps.len();
        for si in (0..n_steps).rev() {
            let Constraint::Ule { a: sup, b: sup_b } = ctx.steps[si].out else {
                continue;
            };
            if dag.const_of(sup_b).is_some_and(|v| v > cand_hi) {
                continue;
            }
            let k_opt = match dag.nodes.get(sup as usize).copied() {
                Some(SymNode::AddrVal {
                    base: Some(b),
                    index: None,
                    disp: k,
                    mask: u64::MAX,
                    ..
                }) if b == mc.off_node && k < (1u64 << 32) => Some(k),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                }) => [(a, b), (b, a)].into_iter().find_map(|(left, right)| {
                    let c2 = dag.const_of(right)?;
                    if c2 >= (1u64 << 32) {
                        return None;
                    }
                    if left == mc.off_node {
                        Some(c2)
                    } else if let Some(SymNode::AddrVal {
                        base: Some(b0),
                        index: None,
                        disp: d1,
                        mask: u64::MAX,
                        ..
                    }) = dag.nodes.get(left as usize).copied()
                    {
                        (b0 == mc.off_node && d1 < (1u64 << 32)).then_some(d1 + c2)
                    } else {
                        None
                    }
                }),
                _ => None,
            };
            let direct_wb_sup = k_opt.is_none() && off_plus_wb.is_some_and(|ow| sup == ow);
            let k = if direct_wb_sup {
                wb
            } else if let Some(k) = k_opt.filter(|&k| k >= wb && k < (1u64 << 32)) {
                k
            } else {
                continue;
            };
            let (s1, n1) = (ctx.steps.len(), dag.nodes.len());
            let cwb = dag.const_u64(wb);
            let ck = dag.const_u64(k);
            let add_wb = dag.alu_val(Width::W64, AluOp::Add, mc.off_node, cwb);
            let add_k = dag.alu_val(Width::W64, AluOp::Add, mc.off_node, ck);
            let proved = (|| -> Option<u16> {
                let u_step = if direct_wb_sup {
                    let eq_w = ctx.prove_eq(dag, sup, mc.wb_add_node)?;
                    super::secrecy_pub_ranges::subst_ule(
                        dag,
                        ctx,
                        sup,
                        mc.wb_add_node,
                        si as u16,
                        eq_w,
                        true,
                        sup_b,
                    )?
                } else {
                    let u_refl = ctx.prove_ule(dag, mc.off_node, mc.off_node)?;
                    let u_wk = ctx.try_emit(
                        dag,
                        Constraint::Ule { a: cwb, b: ck },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    )?;
                    let novf_k = ctx.prove_no_overflow_add(dag, mc.off_node, ck)?;
                    let mut u = ctx.try_emit(
                        dag,
                        Constraint::Ule {
                            a: add_wb,
                            b: add_k,
                        },
                        ProofRule::AddSubOrder {
                            p1: u_refl,
                            p2: Some(u_wk),
                            p3: Some(novf_k),
                        },
                    )?;
                    if mc.wb_add_node != add_wb {
                        let eq_l = ctx.prove_eq(dag, add_wb, mc.wb_add_node)?;
                        u = super::secrecy_pub_ranges::subst_ule(
                            dag,
                            ctx,
                            add_wb,
                            mc.wb_add_node,
                            u,
                            eq_l,
                            true,
                            add_k,
                        )?;
                    }
                    if add_k != sup {
                        let eq_r = ctx.prove_eq(dag, add_k, sup)?;
                        u = super::secrecy_pub_ranges::subst_ule(
                            dag,
                            ctx,
                            add_k,
                            sup,
                            u,
                            eq_r,
                            false,
                            mc.wb_add_node,
                        )?;
                    }
                    ctx.try_emit(
                        dag,
                        Constraint::Ule {
                            a: mc.wb_add_node,
                            b: sup_b,
                        },
                        ProofRule::OrderBasic {
                            p1: Some(u),
                            p2: Some(si as u16),
                        },
                    )?
                };
                if sup_b == hcn {
                    Some(u_step)
                } else {
                    let u_bh = if dag.const_of(sup_b).is_some() {
                        ctx.try_emit(
                            dag,
                            Constraint::Ule { a: sup_b, b: hcn },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        )?
                    } else {
                        ctx.prove_ule(dag, sup_b, hcn)?
                    };
                    ctx.try_emit(
                        dag,
                        Constraint::Ule {
                            a: mc.wb_add_node,
                            b: hcn,
                        },
                        ProofRule::OrderBasic {
                            p1: Some(u_step),
                            p2: Some(u_bh),
                        },
                    )
                }
            })();
            if let Some(hs) = proved {
                return Some(hs);
            }
            ctx.rollback_to(dag, s1, n1);
        }
        let cwb = dag.const_u64(wb);
        for k in [4u64, 8u64] {
            if k <= wb {
                continue;
            }
            let ck = dag.const_u64(k);
            let shifted = dag.addr_offset(mc.off_node, k - wb);
            let sup1 = dag.alu_val(Width::W64, AluOp::Add, shifted, cwb);
            let sup2 = dag.alu_val(Width::W64, AluOp::Add, mc.off_node, ck);
            for cand_sup in [sup1, sup2] {
                let (s1, n1) = (ctx.steps.len(), dag.nodes.len());
                let proved = (|| -> Option<u16> {
                    let p_sup = ctx.prove_ule(dag, cand_sup, hcn)?;
                    let u_refl = ctx.prove_ule(dag, mc.off_node, mc.off_node)?;
                    let u_wk = ctx.try_emit(
                        dag,
                        Constraint::Ule { a: cwb, b: ck },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    )?;
                    let novf_k = ctx.prove_no_overflow_add(dag, mc.off_node, ck)?;
                    let add_wb = dag.alu_val(Width::W64, AluOp::Add, mc.off_node, cwb);
                    let add_k = dag.alu_val(Width::W64, AluOp::Add, mc.off_node, ck);
                    let mut u_step = ctx.try_emit(
                        dag,
                        Constraint::Ule {
                            a: add_wb,
                            b: add_k,
                        },
                        ProofRule::AddSubOrder {
                            p1: u_refl,
                            p2: Some(u_wk),
                            p3: Some(novf_k),
                        },
                    )?;
                    if mc.wb_add_node != add_wb {
                        let eq_l = ctx.prove_eq(dag, add_wb, mc.wb_add_node)?;
                        u_step = super::secrecy_pub_ranges::subst_ule(
                            dag,
                            ctx,
                            add_wb,
                            mc.wb_add_node,
                            u_step,
                            eq_l,
                            true,
                            add_k,
                        )?;
                    }
                    if add_k != cand_sup {
                        let eq_r = ctx.prove_eq(dag, add_k, cand_sup)?;
                        u_step = super::secrecy_pub_ranges::subst_ule(
                            dag,
                            ctx,
                            add_k,
                            cand_sup,
                            u_step,
                            eq_r,
                            false,
                            mc.wb_add_node,
                        )?;
                    }
                    ctx.try_emit(
                        dag,
                        Constraint::Ule {
                            a: mc.wb_add_node,
                            b: hcn,
                        },
                        ProofRule::OrderBasic {
                            p1: Some(u_step),
                            p2: Some(p_sup),
                        },
                    )
                })();
                if let Some(hs) = proved {
                    return Some(hs);
                }
                ctx.rollback_to(dag, s1, n1);
            }
        }
        None
    });
    let Some(hi_step) = hs_opt else {
        ctx.rollback_to(dag, s0, n0);
        return false;
    };
    mc.sub_range = Some(MemSubRangeCert {
        lo,
        hi: cand_hi as u32,
        lo_const_node,
        hi_const_node: hcn,
        lo_step,
        hi_step,
    });
    true
}

fn attach_mem_load_pub_and_inv(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    fresh_vars: &mut Vec<FreshVarDecl>,
    block_assumptions: &mut Vec<Constraint>,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    overrides: &[TrackedMemByte],
    w: Width,
    allow_const_off_fresh_var: bool,
    skip_large_global_cap: bool,
    allow_pub_fresh: bool,
    force_rmw: bool,
    mc: &mut MemAccessCert,
) {
    if !allow_pub_fresh || mc.load_pub_node.is_some() {
        return;
    }
    let r = regions[mc.region_idx as usize];
    if !region_uses_overrides_exec(r.kind) {
        return;
    }
    let wb = w.byte_len();
    // If all bytes at a constant offset already have non-Secret overrides, use those directly.
    if let Some(c_off) = mc.const_off {
        let mut all_pub_ov = true;
        for k in 0..wb {
            match lookup_override_local(overrides, mc.region_idx, c_off + (k as u32)) {
                Some(b) if !matches!(b, AbsByte::Secret) => {}
                _ => {
                    all_pub_ov = false;
                    break;
                }
            }
        }
        if all_pub_ov {
            return;
        }
    }
    let mut pub_ok = match mc.const_off {
        Some(c_off) => {
            c_off <= u32::MAX - 8
                && (0..wb).all(|k| {
                    uws_x86_ct::symbolic::domain::check_region_default_is_pub(
                        r.default_class,
                        c_off + (k as u32),
                    )
                })
        }
        None => match r.default_class {
            RegionDefault::PubUnknown => true,
            RegionDefault::StridedPubPrefix {
                stride,
                pub_prefix_len,
            } => mc.stride_slot.is_some_and(|ss| {
                ss.stride == stride
                    && stride > 0
                    && (ss.start_off % stride) == 0
                    && (ss.field_off as u64) + (wb as u64) <= (pub_prefix_len as u64)
            }),
            RegionDefault::StridedSecretRanges {
                stride,
                num_ranges,
                ranges,
            } => match mc.stride_slot {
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
                None => mc.sub_range.is_some_and(|sr| {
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
    if !pub_ok && mc.const_off.is_none() && mc.stride_slot.is_none() {
        if let RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            ranges,
        } = r.default_class
        {
            if (wb == 1 || mc.no_ovf_step.is_some())
                && tighten_load_sub_range_for_strided(
                    dag, ctx, wb as u64, stride, num_ranges, ranges, mc,
                )
            {
                pub_ok = true;
            }
        }
    }
    if !pub_ok {
        return;
    }

    // Check if any `RegionValInv` matches `(mc.region_idx, w, mc.const_off / mc.stride_slot)`.
    let matching_inv = region_invs.iter().enumerate().find(|(_, inv)| {
        if inv.region_idx != mc.region_idx || inv.width_exec() != w {
            return false;
        }
        match mc.const_off {
            Some(c_off) => {
                inv.start_off <= c_off
                    && (c_off as u64) + (wb as u64) <= (inv.end_off as u64)
                    && ((c_off - inv.start_off) % inv.stride) == inv.field_off
            }
            None => mc.stride_slot.is_some_and(|ss| {
                let end_span =
                    (ss.start_off as u128) + (ss.max_count as u128) * (ss.stride as u128);
                ss.start_off == inv.start_off
                    && ss.stride == inv.stride
                    && ss.field_off == inv.field_off
                    && end_span <= (inv.end_off as u128)
            }),
        }
    });

    let is_large_global = !skip_large_global_cap
        && r.kind != RegionKind::StackFrame
        && dag.const_of(r.len_node).is_some_and(|l| l > 65536);
    if !force_rmw
        && matching_inv.is_none()
        && mc.const_off.is_some()
        && (!allow_const_off_fresh_var || is_large_global)
    {
        return;
    }

    let fv = dag.alloc_var();
    let vn = dag.var(fv);
    if let Some((inv_i, inv)) = matching_inv {
        match inv.kind {
            RegionValInvKind::WordRange { lo, hi, .. } => {
                let lo_c = dag.const_u64(lo);
                let hi_c = dag.const_u64(hi);
                fresh_vars.push(FreshVarDecl::RegionInv {
                    inv_idx: inv_i as u8,
                    var_node: vn,
                    lo_const_node: lo_c,
                    hi_const_node: hi_c,
                    ptr_off_node: 0,
                    ptr_end_node: 0,
                });
                let sat_start = ctx.steps.len();
                let c_lo = Constraint::Ule { a: lo_c, b: vn };
                let c_hi = Constraint::Ule { a: vn, b: hi_c };
                block_assumptions.push(c_lo);
                block_assumptions.push(c_hi);
                ctx.assumptions.push(c_lo);
                ctx.assumptions.push(c_hi);
                ctx.import_premises_and_saturate_from(dag, sat_start);
            }
            RegionValInvKind::PtrInRegion {
                target_region,
                min_rem_const_node,
                ..
            } => {
                let treg = regions[target_region as usize];
                let ptr_off = dag.alu_val(Width::W64, AluOp::Sub, vn, treg.base_node);
                let ptr_end = dag.alu_val(Width::W64, AluOp::Add, ptr_off, min_rem_const_node);
                fresh_vars.push(FreshVarDecl::RegionInv {
                    inv_idx: inv_i as u8,
                    var_node: vn,
                    lo_const_node: 0,
                    hi_const_node: 0,
                    ptr_off_node: ptr_off,
                    ptr_end_node: ptr_end,
                });
                let sat_start = ctx.steps.len();
                let c0 = Constraint::Ule {
                    a: treg.base_node,
                    b: vn,
                };
                let c1 = Constraint::NoOverflowAdd {
                    a: ptr_off,
                    b: min_rem_const_node,
                };
                let c2 = Constraint::Ule {
                    a: ptr_end,
                    b: treg.len_node,
                };
                block_assumptions.push(c0);
                block_assumptions.push(c1);
                block_assumptions.push(c2);
                ctx.assumptions.push(c0);
                ctx.assumptions.push(c1);
                ctx.assumptions.push(c2);
                ctx.import_premises_and_saturate_from(dag, sat_start);
            }
        }
    } else {
        fresh_vars.push(FreshVarDecl::Unconstrained);
    }
    mc.load_pub_node = Some(vn);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn attach_store_inv_val_cert(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    w: Width,
    aw: AbsWord,
    mc: &mut MemAccessCert,
) {
    if mc.inv_val_cert.is_some() || region_invs.is_empty() {
        return;
    }
    let wb = w.byte_len();
    let Some(val_node) = (match aw.bytes[0] {
        AbsByte::PubExpr { node, byte_idx: 0 } => {
            if (1..wb).all(|k| {
                aw.bytes[k]
                    == AbsByte::PubExpr {
                        node,
                        byte_idx: k as u8,
                    }
            }) {
                Some(node)
            } else {
                None
            }
        }
        _ => None,
    }) else {
        return;
    };
    for inv in region_invs {
        if inv.region_idx != mc.region_idx || inv.width_exec() != w {
            continue;
        }
        let aligned = match mc.const_off {
            Some(c_off) => {
                c_off >= inv.start_off
                    && (c_off as u64) + (wb as u64) <= (inv.end_off as u64)
                    && ((c_off - inv.start_off) % inv.stride) == inv.field_off
            }
            None => mc.stride_slot.is_some_and(|ss| {
                ss.start_off == inv.start_off
                    && ss.stride == inv.stride
                    && ss.field_off == inv.field_off
            }),
        };
        if !aligned {
            continue;
        }
        match inv.kind {
            RegionValInvKind::WordRange { lo, hi, .. } => {
                let (lo_const_node, lo_step) = if lo == 0 {
                    (0u16, None)
                } else {
                    let lc = dag.const_u64(lo);
                    let Some(ls) = ctx.prove_ule(dag, lc, val_node) else {
                        continue;
                    };
                    (lc, Some(ls))
                };
                let hc = dag.const_u64(hi);
                let hi_pair = if let Some(hs) = ctx.prove_ule(dag, val_node, hc) {
                    Some((hc, hs))
                } else if hi < u64::MAX {
                    let hc1 = dag.const_u64(hi + 1);
                    ctx.prove_ult(dag, val_node, hc1).map(|hs| (hc1, hs))
                } else {
                    None
                };
                if let Some((hi_const_node, hs)) = hi_pair {
                    mc.inv_val_cert = Some(StoreInvValCert {
                        val_node,
                        lo_const_node,
                        hi_const_node,
                        lo_step,
                        hi_step: Some(hs),
                        ptr_off_node: 0,
                        ptr_end_node: 0,
                        no_ovf_step: None,
                    });
                    return;
                }
            }
            RegionValInvKind::PtrInRegion {
                target_region,
                min_rem_len,
                ..
            } => {
                let treg = regions[target_region as usize];
                let lo_step = if val_node == treg.base_node {
                    None
                } else {
                    match ctx.prove_ule(dag, treg.base_node, val_node) {
                        Some(ls) => Some(ls),
                        None => continue,
                    }
                };
                let ptr_off_node = dag.alu_val(Width::W64, AluOp::Sub, val_node, treg.base_node);
                let min_c = dag.const_u64(min_rem_len);
                let ptr_end_node = dag.alu_val(Width::W64, AluOp::Add, ptr_off_node, min_c);
                if let (Some(nos), Some(hs)) = (
                    ctx.prove_no_overflow_add(dag, ptr_off_node, min_c),
                    ctx.prove_ule(dag, ptr_end_node, treg.len_node),
                ) {
                    mc.inv_val_cert = Some(StoreInvValCert {
                        val_node,
                        lo_const_node: 0,
                        hi_const_node: 0,
                        lo_step,
                        hi_step: Some(hs),
                        ptr_off_node,
                        ptr_end_node,
                        no_ovf_step: Some(nos),
                    });
                    return;
                }
            }
        }
    }
}

/// Tightens a symbolic store's `MemSubRangeCert` (`[lo, hi)`) against `region_invs` boundaries
/// so stores just below `inv.start_off + inv.field_off` or at/above `inv.end_off` satisfy
/// `check_store_preserves_single_inv` without broadening the hot `tight_const_max_of` path.
pub fn tighten_store_sub_range_for_invs(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    w: Width,
    mc: &mut MemAccessCert,
) {
    if region_invs.is_empty() || mc.const_off.is_some() || mc.stride_slot.is_some() {
        return;
    }
    if !region_invs
        .iter()
        .any(|inv| inv.region_idx == mc.region_idx)
    {
        return;
    }
    let wb = w.byte_len() as u64;
    if wb > 1 && mc.no_ovf_step.is_none() {
        return;
    }

    let mut lo = mc.sub_range.map_or(0u32, |s| s.lo);
    let mut lo_const_node = mc.sub_range.map_or(0u16, |s| s.lo_const_node);
    let mut lo_step = mc.sub_range.and_then(|s| s.lo_step);
    let mut hi_opt: Option<(u32, u16, u16)> =
        mc.sub_range.map(|s| (s.hi, s.hi_const_node, s.hi_step));
    let mut changed = false;

    for inv in region_invs {
        if inv.region_idx != mc.region_idx {
            continue;
        }
        let inv_hi_u64 = (inv.start_off as u64) + (inv.field_off as u64);
        if hi_opt.is_some_and(|(h, _, _)| (h as u64) <= inv_hi_u64)
            || (inv.end_off as u64) <= (lo as u64)
        {
            continue;
        }

        if let Ok(cand_hi) = u32::try_from(inv_hi_u64) {
            if cand_hi >= lo && hi_opt.is_none_or(|(h, _, _)| cand_hi < h) {
                let hcn = dag.const_u64(cand_hi as u64);
                let hs_opt = if wb == 1 {
                    ctx.prove_ult(dag, mc.off_node, hcn).or_else(|| {
                        let u_wb = ctx.prove_ule(dag, mc.wb_add_node, hcn)?;
                        let c1 = dag.const_u64(1);
                        let _novf = ctx.prove_no_overflow_add(dag, mc.off_node, c1)?;
                        ctx.try_emit(
                            dag,
                            Constraint::Ult {
                                a: mc.off_node,
                                b: hcn,
                            },
                            ProofRule::SuccPredOrder {
                                p_idx: u_wb,
                                const_node: c1,
                            },
                        )
                    })
                } else {
                    ctx.prove_ule(dag, mc.wb_add_node, hcn)
                };
                if let Some(hs) = hs_opt {
                    hi_opt = Some((cand_hi, hcn, hs));
                    changed = true;
                    continue;
                }
            }
        }

        let cand_lo = inv.end_off;
        if cand_lo > lo && hi_opt.is_none_or(|(h, _, _)| cand_lo <= h) {
            let lcn = dag.const_u64(cand_lo as u64);
            if let Some(ls) = ctx.prove_ule(dag, lcn, mc.off_node) {
                if hi_opt.is_none() {
                    if let Some(reg) = regions.get(mc.region_idx as usize) {
                        if let Some(rl) = dag.const_of(reg.len_node) {
                            if let Ok(rl32) = u32::try_from(rl) {
                                if cand_lo <= rl32 {
                                    let hcn = dag.const_u64(rl32 as u64);
                                    let hs_opt = if wb == 1 {
                                        ctx.prove_ult(dag, mc.off_node, hcn)
                                    } else {
                                        ctx.prove_ule(dag, mc.wb_add_node, hcn)
                                    };
                                    if let Some(hs) = hs_opt {
                                        hi_opt = Some((rl32, hcn, hs));
                                    }
                                }
                            }
                        }
                    }
                }
                if hi_opt.is_some_and(|(h, _, _)| cand_lo <= h) {
                    lo = cand_lo;
                    lo_const_node = lcn;
                    lo_step = Some(ls);
                    changed = true;
                }
            }
        }
    }

    if changed {
        if let Some((hi, hi_const_node, hi_step)) = hi_opt {
            if lo <= hi {
                mc.sub_range = Some(MemSubRangeCert {
                    lo,
                    hi,
                    lo_const_node,
                    hi_const_node,
                    lo_step,
                    hi_step,
                });
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub fn build_inst_hint(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    fresh_vars: &mut Vec<FreshVarDecl>,
    block_assumptions: &mut Vec<Constraint>,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    rdata_base: u64,
    rdata: &[u8],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    inst: X86Inst,
    inst_len: usize,
    single_trace_pub_rng: bool,
    allow_const_off_fresh_var: bool,
    skip_large_global_cap: bool,
) -> Result<InstCertHint, String> {
    build_inst_hint_internal(
        dag,
        ctx,
        fresh_vars,
        block_assumptions,
        regions,
        region_invs,
        rdata_base,
        rdata,
        core,
        overrides,
        inst,
        inst_len,
        single_trace_pub_rng,
        allow_const_off_fresh_var,
        skip_large_global_cap,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_inst_hint_in_simd(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    fresh_vars: &mut Vec<FreshVarDecl>,
    block_assumptions: &mut Vec<Constraint>,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    rdata_base: u64,
    rdata: &[u8],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    inst: X86Inst,
    inst_len: usize,
    single_trace_pub_rng: bool,
    allow_const_off_fresh_var: bool,
    skip_large_global_cap: bool,
) -> Result<InstCertHint, String> {
    build_inst_hint_internal(
        dag,
        ctx,
        fresh_vars,
        block_assumptions,
        regions,
        region_invs,
        rdata_base,
        rdata,
        core,
        overrides,
        inst,
        inst_len,
        single_trace_pub_rng,
        allow_const_off_fresh_var,
        skip_large_global_cap,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_inst_hint_secrecy_branch_b(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    fresh_vars: &mut Vec<FreshVarDecl>,
    block_assumptions: &mut Vec<Constraint>,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    rdata_base: u64,
    rdata: &[u8],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    inst: X86Inst,
    inst_len: usize,
) -> Result<InstCertHint, String> {
    build_inst_hint_internal(
        dag,
        ctx,
        fresh_vars,
        block_assumptions,
        regions,
        region_invs,
        rdata_base,
        rdata,
        core,
        overrides,
        inst,
        inst_len,
        false,
        true,
        true,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
fn build_inst_hint_internal(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    fresh_vars: &mut Vec<FreshVarDecl>,
    block_assumptions: &mut Vec<Constraint>,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    rdata_base: u64,
    rdata: &[u8],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    inst: X86Inst,
    inst_len: usize,
    single_trace_pub_rng: bool,
    allow_const_off_fresh_var: bool,
    skip_large_global_cap: bool,
    allow_pub_fresh: bool,
) -> Result<InstCertHint, String> {
    let mut hint = empty_hint();
    let fallthrough = core.rip.wrapping_add(inst_len as u64);

    match inst {
        X86Inst::Nop
        | X86Inst::Lfence
        | X86Inst::Cld
        | X86Inst::Std
        | X86Inst::Cli
        | X86Inst::Sti
        | X86Inst::Bswap { .. } => {}

        X86Inst::Mov {
            width,
            has_rex,
            dst,
            src_op,
        } => {
            if let RegOrMem::Mem(addr) = dst {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        false,
                    )
                    .ok_or_else(|| {
                        let base_info = addr.base.map(|b| {
                            let w = read_reg_local(&core.regs, b, Width::W64, true);
                            let n = raw_word_node_w64(dag, &core.regs, b).map(|ni| {
                                let nd = dag.nodes[ni as usize];
                                let extra = match nd {
                                    SymNode::AluVal { a, b, .. } => format!(
                                        " [a={:?}, b={:?}]",
                                        dag.nodes[a as usize], dag.nodes[b as usize]
                                    ),
                                    _ => String::new(),
                                };
                                format!("({ni}, {nd:?}{extra})")
                            });
                            format!("base=r{b}:{n:?} ({:?})", w.bytes[0])
                        });
                        let idx_info = addr.index.map(|(ix, sc)| {
                            let w = read_reg_local(&core.regs, ix, Width::W64, true);
                            let n = raw_word_node_w64(dag, &core.regs, ix).map(|ni| {
                                let nd = dag.nodes[ni as usize];
                                let extra = match nd {
                                    SymNode::AluVal { a, b, .. } => format!(
                                        " [a={:?}, b={:?}]",
                                        dag.nodes[a as usize], dag.nodes[b as usize]
                                    ),
                                    _ => String::new(),
                                };
                                format!("({ni}, {nd:?}{extra})")
                            });
                            format!("idx=r{ix}*{sc}:{n:?} ({:?})", w.bytes[0])
                        });
                        let reg_info: Vec<_> = regions
                            .iter()
                            .enumerate()
                            .map(|(i, r)| {
                                format!(
                                    "r{i}({:?},b={:?},l={:?})",
                                    r.kind,
                                    dag.nodes[r.base_node as usize],
                                    dag.nodes[r.len_node as usize]
                                )
                            })
                            .collect();
                        let extra_nodes = if std::env::var("M2_TRACE_OOB_NODES").is_ok() {
                            let hi = dag.nodes.len().min(480);
                            let st: Vec<_> = ctx
                                .steps
                                .iter()
                                .filter(|s| matches!(s.out, Constraint::Ule { .. } | Constraint::Ult { .. }))
                                .map(|s| s.out)
                                .collect();
                            format!(" steps={st:?} nodes[0..{hi}]={:?}", (0..hi).map(|i| (i, dag.nodes[i])).collect::<Vec<_>>())
                        } else {
                            format!(
                                " nodes[45..80]={:?}",
                                &dag.nodes[45.min(dag.nodes.len())..80.min(dag.nodes.len())]
                            )
                        };
                        format!(
                            "Mov store OOB/secret addr at 0x{:x}: {inst:?} [{base_info:?}, {idx_info:?}] regions={reg_info:?} assumps={:?}{extra_nodes}",
                            core.rip, ctx.assumptions
                        )
                    })?;
                if let Operand::Reg(sr) = src_op {
                    let aw_src = read_reg_local(&core.regs, sr, width, has_rex);
                    attach_store_inv_val_cert(
                        dag,
                        ctx,
                        regions,
                        region_invs,
                        width,
                        aw_src,
                        &mut mc,
                    );
                }
                hint.mem_dst = Some(mc);
            }
            if let Operand::Mem(addr) = src_op {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        true,
                    )
                    .ok_or_else(|| {
                        let base_info = addr.base.map(|b| {
                            let w = read_reg_local(&core.regs, b, Width::W64, true);
                            let n = raw_word_node_w64(dag, &core.regs, b).map(|ni| (ni, dag.nodes[ni as usize]));
                            format!("base=r{b}:{n:?} ({:?})", w.bytes[0])
                        });
                        let idx_info = addr.index.map(|(ix, sc)| {
                            let w = read_reg_local(&core.regs, ix, Width::W64, true);
                            let n = raw_word_node_w64(dag, &core.regs, ix).map(|ni| (ni, dag.nodes[ni as usize]));
                            format!("idx=r{ix}*{sc}:{n:?} ({:?})", w.bytes[0])
                        });
                        format!(
                            "Mov load OOB/secret addr at 0x{:x}: {inst:?} [{base_info:?}, {idx_info:?}] assumps={:?} tail_nodes(from {})={:?}",
                            core.rip, ctx.assumptions, dag.nodes.len().saturating_sub(45), &dag.nodes[dag.nodes.len().saturating_sub(45)..]
                        )
                    })?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    false,
                    &mut mc,
                );
                hint.mem_src = Some(mc);
            }
        }

        X86Inst::Movzx { src_width, src, .. } => {
            if let RegOrMem::Mem(addr) = src {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        src_width,
                        true,
                    )
                    .ok_or_else(|| {
                        let base_info = addr.base.map(|b| {
                            let w = read_reg_local(&core.regs, b, Width::W64, true);
                            let n = raw_word_node_w64(dag, &core.regs, b)
                                .map(|ni| (ni, dag.nodes[ni as usize]));
                            format!("base=r{b}:{n:?} ({:?})", w.bytes[0])
                        });
                        let idx_info = addr.index.map(|(ix, sc)| {
                            let w = read_reg_local(&core.regs, ix, Width::W64, true);
                            let n = raw_word_node_w64(dag, &core.regs, ix)
                                .map(|ni| (ni, dag.nodes[ni as usize]));
                            format!("idx=r{ix}*{sc}:{n:?} ({:?})", w.bytes[0])
                        });
                        let full_dump = std::env::var("M2_TRACE_OOB_NODES").is_ok();
                        let lo_n = if full_dump { 0 } else { dag.nodes.len().saturating_sub(140) };
                        let hi_n = if full_dump { dag.nodes.len().min(480) } else { dag.nodes.len() };
                        let slice_nodes: Vec<(usize, _)> = (lo_n..hi_n).map(|i| (i, dag.nodes[i])).collect();
                        let ult_steps: Vec<_> = ctx.steps.iter().filter(|s| matches!(s.out, Constraint::Ult { .. }) || (full_dump && matches!(s.out, Constraint::Ule { .. }))).map(|s| s.out).collect();
                        let reg_info: Vec<_> = regions.iter().enumerate().map(|(i, r)| {
                            (i, r.kind, r.base_node, dag.nodes[r.base_node as usize], r.len_node, dag.nodes[r.len_node as usize])
                        }).collect();
                        format!(
                            "Movzx load OOB/secret addr at 0x{:x}: {inst:?} [{base_info:?}, {idx_info:?}] regs={reg_info:?} assumps={:?} ults={ult_steps:?} nodes[{lo_n}..{hi_n}]={slice_nodes:?}",
                            core.rip, ctx.assumptions
                        )
                    })?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    src_width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    false,
                    &mut mc,
                );
                hint.mem_src = Some(mc);
            }
        }

        X86Inst::Movsx {
            src_width,
            dst_width,
            src_has_rex,
            src,
            ..
        } => {
            if let RegOrMem::Mem(addr) = src {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        src_width,
                        true,
                    )
                    .ok_or_else(|| format!("Movsx load OOB/secret addr at 0x{:x}", core.rip))?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    src_width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    false,
                    &mut mc,
                );
                hint.mem_src = Some(mc);
            }
            if let Some(h1) = read_rm_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                src,
                src_width,
                src_has_rex,
                hint.mem_src.as_ref(),
            ) {
                hint.op1_pub = Some(h1);
                hint.res_node = Some(dag.sign_ext(src_width, dst_width, h1.node));
            }
        }

        X86Inst::Cdqe { width } => {
            let src_w = match width {
                Width::W64 => Width::W32,
                Width::W32 => Width::W16,
                Width::W16 => Width::W8,
                Width::W8 => Width::W8,
            };
            if let Some(h1) = try_reg_pub(dag, ctx, &core.regs, REG_RAX, src_w, true) {
                hint.op1_pub = Some(h1);
                hint.res_node = Some(dag.sign_ext(src_w, width, h1.node));
            }
        }

        X86Inst::Cqo { width } => {
            if let Some(h1) = try_reg_pub(dag, ctx, &core.regs, REG_RAX, width, true) {
                hint.op1_pub = Some(h1);
                hint.res_node = Some(dag.cqo_val(width, h1.node));
            }
        }

        X86Inst::Lea { addr, .. } => {
            let disp_u64 = addr.disp as u64;
            if addr.rip_rel {
                let ea = fallthrough.wrapping_add(disp_u64);
                let raw = dag.const_u64(ea);
                let (canon, eq) = ctx.normalize_node(dag, raw);
                hint.mem_src = Some(MemAccessCert {
                    base_node: None,
                    index_node: None,
                    raw_addr_node: raw,
                    addr_node: canon,
                    addr_eq_step: eq,
                    region_idx: 0,
                    const_off: None,
                    off_node: 0,
                    off_add_node: 0,
                    off_eq_step: None,
                    wb_add_node: 0,
                    no_ovf_step: None,
                    bound_step: None,
                    load_pub_node: None,
                    sub_range: None,
                    stride_slot: None,
                    inv_val_cert: None,
                });
            } else {
                let b_ok = match addr.base {
                    None => Some(None),
                    Some(r) => raw_word_node_w64(dag, &core.regs, r).map(Some),
                };
                let i_ok = match addr.index {
                    None => Some((None, 1u8)),
                    Some((r, sc)) => raw_word_node_w64(dag, &core.regs, r).map(|n| (Some(n), sc)),
                };
                if let (Some(bn), Some((ixn, sc))) = (b_ok, i_ok) {
                    let raw = dag.addr_val(bn, ixn, sc, disp_u64, u64::MAX);
                    let (canon, eq) = ctx.normalize_node(dag, raw);
                    let mc = MemAccessCert {
                        base_node: bn,
                        index_node: ixn,
                        raw_addr_node: raw,
                        addr_node: canon,
                        addr_eq_step: eq,
                        region_idx: 0,
                        const_off: None,
                        off_node: 0,
                        off_add_node: 0,
                        off_eq_step: None,
                        wb_add_node: 0,
                        no_ovf_step: None,
                        bound_step: None,
                        load_pub_node: None,
                        sub_range: None,
                        stride_slot: None,
                        inv_val_cert: None,
                    };
                    if check_mem_addr_is_node(
                        &dag.nodes,
                        dag.num_vars,
                        &ctx.steps,
                        &core.regs,
                        addr,
                        fallthrough,
                        &mc,
                    ) {
                        hint.mem_src = Some(mc);
                    }
                }
            }
        }

        X86Inst::AluBin {
            bin_op,
            width,
            has_rex,
            dst,
            src_op,
        } => {
            let dst_is_load = matches!(bin_op, AluOp::Cmp | AluOp::Test);
            if let RegOrMem::Mem(addr) = dst {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        dst_is_load,
                    )
                    .ok_or_else(|| {
                        let base_info = addr.base.map(|b| {
                            raw_word_node_w64(dag, &core.regs, b).map(|ni| (ni, dag.nodes[ni as usize]))
                        });
                        let idx_info = addr.index.map(|(ix, sc)| {
                            (sc, raw_word_node_w64(dag, &core.regs, ix).map(|ni| (ni, dag.nodes[ni as usize])))
                        });
                        let lo_n = 378.min(dag.nodes.len());
                        let hi_n = 395.min(dag.nodes.len());
                        let tail_a = ctx.assumptions.len().saturating_sub(15);
                        format!(
                            "AluBin dst mem OOB/secret at 0x{:x}: {inst:?} base={base_info:?} idx={idx_info:?} steps={} nodes[{lo_n}..{hi_n}]={:?} tail_assumps={:?}",
                            core.rip, ctx.steps.len(), &dag.nodes[lo_n..hi_n], &ctx.assumptions[tail_a..]
                        )
                    })?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    !dst_is_load,
                    &mut mc,
                );
                hint.mem_dst = Some(mc);
            }
            if let Operand::Mem(addr) = src_op {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        true,
                    )
                    .ok_or_else(|| {
                        let base_info = addr.base.map(|b| {
                            raw_word_node_w64(dag, &core.regs, b).map(|ni| (ni, dag.nodes[ni as usize]))
                        });
                        let idx_info = addr.index.map(|(ix, sc)| {
                            (sc, raw_word_node_w64(dag, &core.regs, ix).map(|ni| (ni, dag.nodes[ni as usize])))
                        });
                        format!(
                            "AluBin src mem OOB/secret at 0x{:x}: {inst:?} base={base_info:?} idx={idx_info:?} assumps={:?}",
                            core.rip, ctx.assumptions
                        )
                    })?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    false,
                    &mut mc,
                );
                hint.mem_src = Some(mc);
            }
            let cf_in_opt = if matches!(bin_op, AluOp::Adc | AluOp::Sbb) {
                match core.flags.cf {
                    AbsFlag::Const(b) => Some(AbsFlagPub::Const(b)),
                    AbsFlag::Sym(n) => Some(AbsFlagPub::Sym(n)),
                    AbsFlag::Secret => None,
                }
            } else {
                Some(AbsFlagPub::Const(false))
            };
            let h1_opt = read_rm_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                dst,
                width,
                has_rex,
                hint.mem_dst.as_ref(),
            );
            let h2_opt = read_op_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                src_op,
                width,
                has_rex,
                hint.mem_src.as_ref(),
            );
            if let (Some(h1), Some(h2), Some(cf_in)) = (h1_opt, h2_opt, cf_in_opt) {
                hint.op1_pub = Some(h1);
                hint.op2_pub = Some(h2);
                if !dst_is_load {
                    hint.res_node = Some(dag.alu_val_cf(width, bin_op, h1.node, h2.node, cf_in));
                }
                let is_logic = matches!(bin_op, AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Test);
                hint.flag_nodes = [
                    if is_logic {
                        None
                    } else {
                        Some(dag.alu_flag(width, bin_op, FlagId::Cf, h1.node, h2.node, cf_in))
                    },
                    Some(dag.alu_flag(width, bin_op, FlagId::Pf, h1.node, h2.node, cf_in)),
                    if is_logic {
                        None
                    } else {
                        Some(dag.alu_flag(width, bin_op, FlagId::Af, h1.node, h2.node, cf_in))
                    },
                    Some(dag.alu_flag(width, bin_op, FlagId::Zf, h1.node, h2.node, cf_in)),
                    Some(dag.alu_flag(width, bin_op, FlagId::Sf, h1.node, h2.node, cf_in)),
                    if is_logic {
                        None
                    } else {
                        Some(dag.alu_flag(width, bin_op, FlagId::Of, h1.node, h2.node, cf_in))
                    },
                ];
            }
        }

        X86Inst::AluUnary {
            un_op,
            width,
            has_rex,
            dst,
        } => {
            if let RegOrMem::Mem(addr) = dst {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        false,
                    )
                    .ok_or_else(|| format!("AluUnary mem OOB/secret at 0x{:x}", core.rip))?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    true,
                    &mut mc,
                );
                hint.mem_dst = Some(mc);
            }
            if let Some(h1) = read_rm_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                dst,
                width,
                has_rex,
                hint.mem_dst.as_ref(),
            ) {
                hint.op1_pub = Some(h1);
                hint.res_node = Some(dag.unary_val(width, un_op, h1.node));
                if !matches!(un_op, UnaryOp::Not) {
                    hint.flag_nodes = [
                        if matches!(un_op, UnaryOp::Neg) {
                            Some(dag.unary_flag(width, un_op, FlagId::Cf, h1.node))
                        } else {
                            None
                        },
                        Some(dag.unary_flag(width, un_op, FlagId::Pf, h1.node)),
                        Some(dag.unary_flag(width, un_op, FlagId::Af, h1.node)),
                        Some(dag.unary_flag(width, un_op, FlagId::Zf, h1.node)),
                        Some(dag.unary_flag(width, un_op, FlagId::Sf, h1.node)),
                        Some(dag.unary_flag(width, un_op, FlagId::Of, h1.node)),
                    ];
                }
            }
        }

        X86Inst::Shift {
            sh_op,
            width,
            has_rex,
            dst,
            count,
        } => {
            if let RegOrMem::Mem(addr) = dst {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        false,
                    )
                    .ok_or_else(|| format!("Shift mem OOB/secret at 0x{:x}", core.rip))?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    true,
                    &mut mc,
                );
                hint.mem_dst = Some(mc);
            }
            let hc = match count {
                ShiftCount::Imm(c) => PubOpHint {
                    node: dag.const_u64(c as u64),
                    eq_step: None,
                },
                ShiftCount::Cl => try_reg_pub(dag, ctx, &core.regs, REG_RCX, Width::W8, false)
                    .ok_or_else(|| format!("secret CL shift count at 0x{:x}", core.rip))?,
            };
            hint.op2_pub = Some(hc);
            if let Some(h1) = read_rm_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                dst,
                width,
                has_rex,
                hint.mem_dst.as_ref(),
            ) {
                hint.op1_pub = Some(h1);
                hint.res_node = Some(dag.shift_val(width, sh_op, h1.node, hc.node));
                hint.flag_nodes = [
                    Some(dag.shift_flag(width, sh_op, FlagId::Cf, h1.node, hc.node)),
                    Some(dag.shift_flag(width, sh_op, FlagId::Pf, h1.node, hc.node)),
                    Some(dag.shift_flag(width, sh_op, FlagId::Af, h1.node, hc.node)),
                    Some(dag.shift_flag(width, sh_op, FlagId::Zf, h1.node, hc.node)),
                    Some(dag.shift_flag(width, sh_op, FlagId::Sf, h1.node, hc.node)),
                    Some(dag.shift_flag(width, sh_op, FlagId::Of, h1.node, hc.node)),
                ];
            }
        }

        X86Inst::DoubleShift {
            left,
            width,
            dst,
            src_reg,
            count,
        } => {
            if let RegOrMem::Mem(addr) = dst {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        false,
                    )
                    .ok_or_else(|| format!("DoubleShift mem OOB/secret at 0x{:x}", core.rip))?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    true,
                    &mut mc,
                );
                hint.mem_dst = Some(mc);
            }
            let hc = match count {
                ShiftCount::Imm(c) => PubOpHint {
                    node: dag.const_u64(c as u64),
                    eq_step: None,
                },
                ShiftCount::Cl => try_reg_pub(dag, ctx, &core.regs, REG_RCX, Width::W8, false)
                    .ok_or_else(|| format!("secret CL dshift count at 0x{:x}", core.rip))?,
            };
            hint.op3_pub = Some(hc);
            let hd_opt = read_rm_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                dst,
                width,
                true,
                hint.mem_dst.as_ref(),
            );
            let hs_opt = try_reg_pub(dag, ctx, &core.regs, src_reg, width, true);
            if let (Some(hd), Some(hs)) = (hd_opt, hs_opt) {
                hint.op1_pub = Some(hd);
                hint.op2_pub = Some(hs);
                hint.res_node = Some(dag.dshift_val(left, width, hd.node, hs.node, hc.node));
                hint.flag_nodes = [
                    Some(dag.dshift_flag(left, width, FlagId::Cf, hd.node, hs.node, hc.node)),
                    Some(dag.dshift_flag(left, width, FlagId::Pf, hd.node, hs.node, hc.node)),
                    Some(dag.dshift_flag(left, width, FlagId::Af, hd.node, hs.node, hc.node)),
                    Some(dag.dshift_flag(left, width, FlagId::Zf, hd.node, hs.node, hc.node)),
                    Some(dag.dshift_flag(left, width, FlagId::Sf, hd.node, hs.node, hc.node)),
                    Some(dag.dshift_flag(left, width, FlagId::Of, hd.node, hs.node, hc.node)),
                ];
            }
        }

        X86Inst::BitTest {
            set_bit,
            width,
            base,
            bit_off,
        } => {
            let is_load = !set_bit;
            if let RegOrMem::Mem(addr) = base {
                let mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        is_load,
                    )
                    .ok_or_else(|| format!("BitTest mem OOB/secret at 0x{:x}", core.rip))?;
                hint.mem_dst = Some(mc);
            }
            let h1_opt = read_rm_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                base,
                width,
                true,
                hint.mem_dst.as_ref(),
            );
            let h2_opt = read_op_pub_after_cert(
                dag, ctx, regions, rdata_base, rdata, &core.regs, overrides, bit_off, width, true,
                None,
            );
            if let (Some(h1), Some(h2)) = (h1_opt, h2_opt) {
                hint.op1_pub = Some(h1);
                hint.op2_pub = Some(h2);
                hint.flag_nodes[0] = Some(dag.bt_cf(width, h1.node, h2.node));
                if set_bit {
                    hint.res_node = Some(dag.bit_set_val(width, h1.node, h2.node));
                }
            }
        }

        X86Inst::Mul {
            signed,
            width,
            form,
        } => match form {
            MulForm::OneOp { src } => {
                if let RegOrMem::Mem(addr) = src {
                    let mc = ctx
                        .prove_mem_access(
                            dag,
                            regions,
                            rdata_base,
                            rdata,
                            &core.regs,
                            addr,
                            fallthrough,
                            width,
                            true,
                        )
                        .ok_or_else(|| format!("Mul mem OOB/secret at 0x{:x}", core.rip))?;
                    hint.mem_src = Some(mc);
                }
                let ha_opt = try_reg_pub(dag, ctx, &core.regs, REG_RAX, width, true);
                let hb_opt = read_rm_pub_after_cert(
                    dag,
                    ctx,
                    regions,
                    rdata_base,
                    rdata,
                    &core.regs,
                    overrides,
                    src,
                    width,
                    true,
                    hint.mem_src.as_ref(),
                );
                if let (Some(ha), Some(hb)) = (ha_opt, hb_opt) {
                    hint.op1_pub = Some(ha);
                    hint.op2_pub = Some(hb);
                    hint.res_node = Some(dag.mul_lo(width, signed, ha.node, hb.node));
                    hint.res_hi_node = Some(dag.mul_hi(width, signed, ha.node, hb.node));
                    hint.flag_nodes[0] = Some(dag.mul_ovf(signed, width, ha.node, hb.node));
                }
            }
            MulForm::TwoOp { dst_reg, src } => {
                if let RegOrMem::Mem(addr) = src {
                    let mc = ctx
                        .prove_mem_access(
                            dag,
                            regions,
                            rdata_base,
                            rdata,
                            &core.regs,
                            addr,
                            fallthrough,
                            width,
                            true,
                        )
                        .ok_or_else(|| format!("Imul2 mem OOB/secret at 0x{:x}", core.rip))?;
                    hint.mem_src = Some(mc);
                }
                let ha_opt = try_reg_pub(dag, ctx, &core.regs, dst_reg, width, true);
                let hb_opt = read_rm_pub_after_cert(
                    dag,
                    ctx,
                    regions,
                    rdata_base,
                    rdata,
                    &core.regs,
                    overrides,
                    src,
                    width,
                    true,
                    hint.mem_src.as_ref(),
                );
                if let (Some(ha), Some(hb)) = (ha_opt, hb_opt) {
                    hint.op1_pub = Some(ha);
                    hint.op2_pub = Some(hb);
                    hint.res_node = Some(dag.mul_lo(width, true, ha.node, hb.node));
                    hint.flag_nodes[0] = Some(dag.mul_ovf(true, width, ha.node, hb.node));
                }
            }
            MulForm::ThreeOp { src, imm, .. } => {
                if let RegOrMem::Mem(addr) = src {
                    let mc = ctx
                        .prove_mem_access(
                            dag,
                            regions,
                            rdata_base,
                            rdata,
                            &core.regs,
                            addr,
                            fallthrough,
                            width,
                            true,
                        )
                        .ok_or_else(|| format!("Imul3 mem OOB/secret at 0x{:x}", core.rip))?;
                    hint.mem_src = Some(mc);
                }
                let ha_opt = read_rm_pub_after_cert(
                    dag,
                    ctx,
                    regions,
                    rdata_base,
                    rdata,
                    &core.regs,
                    overrides,
                    src,
                    width,
                    true,
                    hint.mem_src.as_ref(),
                );
                let hb = PubOpHint {
                    node: dag.const_u64(imm),
                    eq_step: None,
                };
                if let Some(ha) = ha_opt {
                    hint.op1_pub = Some(ha);
                    hint.op2_pub = Some(hb);
                    hint.res_node = Some(dag.mul_lo(width, true, ha.node, hb.node));
                    hint.flag_nodes[0] = Some(dag.mul_ovf(true, width, ha.node, hb.node));
                }
            }
        },

        X86Inst::Mulx { width, src, .. }
        | X86Inst::Adcx { width, src, .. }
        | X86Inst::Adox { width, src, .. } => {
            if let RegOrMem::Mem(addr) = src {
                let mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        true,
                    )
                    .ok_or_else(|| {
                        format!("BMI2/ADX mem OOB/secret at 0x{:x}: {inst:?}", core.rip)
                    })?;
                hint.mem_src = Some(mc);
            }
        }

        X86Inst::Div { signed, width, src } => {
            if let RegOrMem::Mem(addr) = src {
                let mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        true,
                    )
                    .ok_or_else(|| format!("Div mem OOB/secret at 0x{:x}", core.rip))?;
                hint.mem_src = Some(mc);
            }
            let h_lo = if matches!(width, Width::W8) {
                try_reg_pub(dag, ctx, &core.regs, REG_RAX, Width::W16, true)
                    .ok_or_else(|| format!("secret Div AX at 0x{:x}", core.rip))?
            } else {
                try_reg_pub(dag, ctx, &core.regs, REG_RAX, width, true)
                    .ok_or_else(|| format!("secret Div RAX at 0x{:x}", core.rip))?
            };
            let h_hi = if matches!(width, Width::W8) {
                h_lo
            } else {
                try_reg_pub(dag, ctx, &core.regs, REG_RDX, width, true)
                    .ok_or_else(|| format!("secret Div RDX at 0x{:x}", core.rip))?
            };
            let h_div = read_rm_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                src,
                width,
                true,
                hint.mem_src.as_ref(),
            )
            .ok_or_else(|| format!("secret Div divisor at 0x{:x}", core.rip))?;
            let div_c = Constraint::DivValid {
                signed,
                w: width,
                lo: h_lo.node,
                hi: h_hi.node,
                div: h_div.node,
            };
            let nz_step = prove_constraint_in_ctx(dag, ctx, div_c).ok_or_else(|| {
                format!(
                    "failed to prove DivValid at 0x{:x}: {div_c:?} div={:?} hi={:?} assumps={:?}",
                    core.rip,
                    dag.nodes[h_div.node as usize],
                    dag.nodes[h_hi.node as usize],
                    ctx.assumptions
                )
            })?;
            hint.op1_pub = Some(h_lo);
            hint.op2_pub = Some(h_hi);
            hint.op3_pub = Some(h_div);
            hint.aux_step = Some(nz_step);
            hint.res_node = Some(dag.div_quot(signed, width, h_lo.node, h_hi.node, h_div.node));
            hint.res_hi_node = Some(dag.div_rem(signed, width, h_lo.node, h_hi.node, h_div.node));
        }

        X86Inst::Setcc { cc, dst, .. } => {
            if let RegOrMem::Mem(addr) = dst {
                let mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        Width::W8,
                        false,
                    )
                    .ok_or_else(|| format!("Setcc mem OOB/secret at 0x{:x}", core.rip))?;
                hint.mem_dst = Some(mc);
            }
            if let Some((cp, cn, feq)) = ctx.prove_cond_pub(dag, core.flags, cc) {
                hint.aux_node = cn;
                hint.aux_step = feq;
                hint.res_node = Some(dag.setcc_val(cp));
            }
        }

        X86Inst::Cmovcc {
            cc,
            width,
            dst_reg,
            src,
        } => {
            if let RegOrMem::Mem(addr) = src {
                let mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        true,
                    )
                    .ok_or_else(|| format!("Cmovcc mem OOB/secret at 0x{:x}", core.rip))?;
                hint.mem_src = Some(mc);
            }
            if let Some((cp, cn, feq)) = ctx.prove_cond_pub(dag, core.flags, cc) {
                hint.aux_node = cn;
                hint.aux_step = feq;
                if matches!(cp, AbsFlagPub::Sym(_)) {
                    let hd_opt = try_reg_pub(dag, ctx, &core.regs, dst_reg, width, true);
                    let hs_opt = read_rm_pub_after_cert(
                        dag,
                        ctx,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        overrides,
                        src,
                        width,
                        true,
                        hint.mem_src.as_ref(),
                    );
                    if let (Some(hd), Some(hs)) = (hd_opt, hs_opt) {
                        hint.op1_pub = Some(hd);
                        hint.op2_pub = Some(hs);
                        hint.res_node = Some(dag.ite(cp, hs.node, hd.node));
                    }
                }
            }
        }

        X86Inst::Push { src_op } => {
            let rsp_raw = raw_word_node_w64(dag, &core.regs, REG_RSP)
                .ok_or_else(|| format!("Push with non-public RSP at 0x{:x}", core.rip))?;
            hint.op1_pub = Some(PubOpHint {
                node: rsp_raw,
                eq_step: None,
            });
            if let Operand::Mem(addr) = src_op {
                let mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        Width::W64,
                        true,
                    )
                    .ok_or_else(|| format!("Push src mem OOB/secret at 0x{:x}", core.rip))?;
                hint.mem_src = Some(mc);
            }
            let push_addr = MemAddr {
                base: Some(REG_RSP),
                index: None,
                disp: -8,
                rip_rel: false,
            };
            let mc_push = ctx
                .prove_mem_access(
                    dag,
                    regions,
                    rdata_base,
                    rdata,
                    &core.regs,
                    push_addr,
                    fallthrough,
                    Width::W64,
                    false,
                )
                .ok_or_else(|| format!("Push stack overflow/OOB at 0x{:x}", core.rip))?;
            hint.mem_dst = Some(mc_push);
        }

        X86Inst::Pop { .. } => {
            let rsp_raw = raw_word_node_w64(dag, &core.regs, REG_RSP)
                .ok_or_else(|| format!("Pop with non-public RSP at 0x{:x}", core.rip))?;
            hint.op1_pub = Some(PubOpHint {
                node: rsp_raw,
                eq_step: None,
            });
            let pop_addr = MemAddr {
                base: Some(REG_RSP),
                index: None,
                disp: 0,
                rip_rel: false,
            };
            let mc_pop = ctx
                .prove_mem_access(
                    dag,
                    regions,
                    rdata_base,
                    rdata,
                    &core.regs,
                    pop_addr,
                    fallthrough,
                    Width::W64,
                    true,
                )
                .ok_or_else(|| format!("Pop stack OOB at 0x{:x}", core.rip))?;
            hint.mem_src = Some(mc_pop);
            let raw_add = dag.addr_offset(rsp_raw, 8);
            let (canon_rsp, eq_step) = ctx.normalize_node(dag, raw_add);
            hint.aux_node = Some(raw_add);
            hint.res_node = Some(canon_rsp);
            hint.aux_step = eq_step;
        }

        X86Inst::Leave => {
            let rbp_raw = raw_word_node_w64(dag, &core.regs, REG_RBP)
                .ok_or_else(|| format!("Leave with non-public RBP at 0x{:x}", core.rip))?;
            hint.op1_pub = Some(PubOpHint {
                node: rbp_raw,
                eq_step: None,
            });
            let lv_addr = MemAddr {
                base: Some(REG_RBP),
                index: None,
                disp: 0,
                rip_rel: false,
            };
            let mc_lv = ctx
                .prove_mem_access(
                    dag,
                    regions,
                    rdata_base,
                    rdata,
                    &core.regs,
                    lv_addr,
                    fallthrough,
                    Width::W64,
                    true,
                )
                .ok_or_else(|| format!("Leave [rbp] OOB at 0x{:x}", core.rip))?;
            hint.mem_src = Some(mc_lv);
            let raw_add = dag.addr_offset(rbp_raw, 8);
            let (canon_rsp, eq_step) = ctx.normalize_node(dag, raw_add);
            hint.aux_node = Some(raw_add);
            hint.res_node = Some(canon_rsp);
            hint.aux_step = eq_step;
        }

        X86Inst::PortOut { width, port } => {
            if let PortOperand::Dx = port {
                let aw_dx = read_reg_local(&core.regs, REG_RDX, Width::W16, true);
                hint.op1_pub = Some(
                    ctx.prove_word_pub_masked(dag, &aw_dx, Width::W16)
                        .ok_or_else(|| format!("PortOut DX not public at 0x{:x}", core.rip))?,
                );
            }
            let aw_val = read_reg_local(&core.regs, REG_RAX, width, true);
            hint.op2_pub = Some(
                ctx.prove_word_pub_masked(dag, &aw_val, width)
                    .ok_or_else(|| format!("PortOut RAX not public at 0x{:x}", core.rip))?,
            );
        }

        X86Inst::PortIn { port, .. } => {
            if let PortOperand::Dx = port {
                let aw_dx = read_reg_local(&core.regs, REG_RDX, Width::W16, true);
                hint.op1_pub = Some(
                    ctx.prove_word_pub_masked(dag, &aw_dx, Width::W16)
                        .ok_or_else(|| format!("PortIn DX not public at 0x{:x}", core.rip))?,
                );
            }
            let fv = dag.alloc_var();
            fresh_vars.push(FreshVarDecl::Unconstrained);
            hint.res_node = Some(dag.var(fv));
        }

        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } => {
            let fv = dag.alloc_var();
            fresh_vars.push(FreshVarDecl::Unconstrained);
            hint.res_node = Some(dag.var(fv));
            if single_trace_pub_rng {
                let fv_val = dag.alloc_var();
                fresh_vars.push(FreshVarDecl::Unconstrained);
                hint.res_hi_node = Some(dag.var(fv_val));
            }
        }

        X86Inst::Cpuid => {
            let aw_eax = read_reg_local(&core.regs, REG_RAX, Width::W32, true);
            let h_eax = ctx
                .prove_word_pub_masked(dag, &aw_eax, Width::W32)
                .ok_or_else(|| format!("Cpuid EAX not public at 0x{:x}", core.rip))?;
            hint.op1_pub = Some(h_eax);
            let ignores_ecx = match dag.nodes[h_eax.node as usize] {
                SymNode::Const(c) => !cpuid_leaf_uses_ecx((c & 0xffff_ffff) as u32),
                _ => false,
            };
            if !ignores_ecx {
                let aw_ecx = read_reg_local(&core.regs, REG_RCX, Width::W32, true);
                let h_ecx = ctx
                    .prove_word_pub_masked(dag, &aw_ecx, Width::W32)
                    .ok_or_else(|| format!("Cpuid ECX not public at 0x{:x}", core.rip))?;
                hint.op2_pub = Some(h_ecx);
            }
            for slot in &mut hint.flag_nodes[0..4] {
                let fv = dag.alloc_var();
                fresh_vars.push(FreshVarDecl::Unconstrained);
                *slot = Some(dag.var(fv));
            }
        }

        X86Inst::Rdtsc => {
            let fv_lo = dag.alloc_var();
            fresh_vars.push(FreshVarDecl::Unconstrained);
            let fv_hi = dag.alloc_var();
            fresh_vars.push(FreshVarDecl::Unconstrained);
            hint.res_node = Some(dag.var(fv_lo));
            hint.res_hi_node = Some(dag.var(fv_hi));
        }

        X86Inst::Xchg { width, rm, .. } => {
            if let RegOrMem::Mem(addr) = rm {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        true,
                    )
                    .ok_or_else(|| format!("Xchg mem OOB at 0x{:x}: {inst:?}", core.rip))?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    true,
                    &mut mc,
                );
                hint.mem_dst = Some(mc);
            }
        }

        X86Inst::Xadd {
            width,
            has_rex,
            dst,
            src_reg,
        } => {
            if let RegOrMem::Mem(addr) = dst {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        true,
                    )
                    .ok_or_else(|| format!("Xadd mem OOB at 0x{:x}: {inst:?}", core.rip))?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    true,
                    &mut mc,
                );
                hint.mem_dst = Some(mc);
            }
            let hd_opt = read_rm_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                dst,
                width,
                has_rex,
                hint.mem_dst.as_ref(),
            );
            let aw_s = read_reg_local(&core.regs, src_reg, width, has_rex);
            let hs_opt = ctx.prove_word_pub_masked(dag, &aw_s, width);
            if let (Some(hd), Some(hs)) = (hd_opt, hs_opt) {
                let cf_in = AbsFlagPub::Const(false);
                hint.op1_pub = Some(hd);
                hint.op2_pub = Some(hs);
                hint.res_node = Some(dag.alu_val_cf(width, AluOp::Add, hd.node, hs.node, cf_in));
                hint.flag_nodes = [
                    Some(dag.alu_flag(width, AluOp::Add, FlagId::Cf, hd.node, hs.node, cf_in)),
                    Some(dag.alu_flag(width, AluOp::Add, FlagId::Pf, hd.node, hs.node, cf_in)),
                    Some(dag.alu_flag(width, AluOp::Add, FlagId::Af, hd.node, hs.node, cf_in)),
                    Some(dag.alu_flag(width, AluOp::Add, FlagId::Zf, hd.node, hs.node, cf_in)),
                    Some(dag.alu_flag(width, AluOp::Add, FlagId::Sf, hd.node, hs.node, cf_in)),
                    Some(dag.alu_flag(width, AluOp::Add, FlagId::Of, hd.node, hs.node, cf_in)),
                ];
            }
        }

        X86Inst::Cmpxchg {
            width,
            has_rex,
            dst,
            src_reg,
        } => {
            if let RegOrMem::Mem(addr) = dst {
                let mut mc = ctx
                    .prove_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        width,
                        true,
                    )
                    .ok_or_else(|| format!("Cmpxchg mem OOB at 0x{:x}: {inst:?}", core.rip))?;
                attach_mem_load_pub_and_inv(
                    dag,
                    ctx,
                    fresh_vars,
                    block_assumptions,
                    regions,
                    region_invs,
                    overrides,
                    width,
                    allow_const_off_fresh_var,
                    skip_large_global_cap,
                    allow_pub_fresh,
                    true,
                    &mut mc,
                );
                hint.mem_dst = Some(mc);
            }
            let aw_acc = read_reg_local(&core.regs, REG_RAX, width, true);
            let h_acc = ctx
                .prove_word_pub_masked(dag, &aw_acc, width)
                .ok_or_else(|| format!("Cmpxchg RAX not public at 0x{:x}", core.rip))?;
            let hd = read_rm_pub_after_cert(
                dag,
                ctx,
                regions,
                rdata_base,
                rdata,
                &core.regs,
                overrides,
                dst,
                width,
                has_rex,
                hint.mem_dst.as_ref(),
            )
            .ok_or_else(|| format!("Cmpxchg dst not public at 0x{:x}", core.rip))?;
            let cf_in = AbsFlagPub::Const(false);
            let zfn = dag.alu_flag(width, AluOp::Cmp, FlagId::Zf, h_acc.node, hd.node, cf_in);
            hint.op1_pub = Some(h_acc);
            hint.op2_pub = Some(hd);
            hint.flag_nodes = [
                Some(dag.alu_flag(width, AluOp::Cmp, FlagId::Cf, h_acc.node, hd.node, cf_in)),
                Some(dag.alu_flag(width, AluOp::Cmp, FlagId::Pf, h_acc.node, hd.node, cf_in)),
                Some(dag.alu_flag(width, AluOp::Cmp, FlagId::Af, h_acc.node, hd.node, cf_in)),
                Some(zfn),
                Some(dag.alu_flag(width, AluOp::Cmp, FlagId::Sf, h_acc.node, hd.node, cf_in)),
                Some(dag.alu_flag(width, AluOp::Cmp, FlagId::Of, h_acc.node, hd.node, cf_in)),
            ];
            if matches!(dst, RegOrMem::Mem(_)) {
                let aw_s = read_reg_local(&core.regs, src_reg, width, has_rex);
                if let Some(hs) = ctx.prove_word_pub_masked(dag, &aw_s, width) {
                    hint.op3_pub = Some(hs);
                    hint.res_node = Some(dag.intern(SymNode::Ite {
                        cond: AbsFlagPub::Sym(zfn),
                        t_val: hs.node,
                        f_val: hd.node,
                    }));
                }
            }
        }

        X86Inst::Simd(si) => {
            use uws_x86_ct::isa::simd::{SimdBinImmOp, SimdElemWidth, SimdInst};
            let (mem_src_req, mem_dst_req): (Option<(MemAddr, u64)>, Option<(MemAddr, u64)>) =
                match si {
                    SimdInst::VmovdquLoad { is_256, src, .. }
                    | SimdInst::VmovdqaLoad { is_256, src, .. } => {
                        (Some((src, if is_256 { 32 } else { 16 })), None)
                    }
                    SimdInst::VmovdquStore { is_256, dst, .. }
                    | SimdInst::VmovdqaStore { is_256, dst, .. } => {
                        (None, Some((dst, if is_256 { 32 } else { 16 })))
                    }
                    SimdInst::VmovdToXmm {
                        src: RegOrMem::Mem(a),
                        ..
                    } => (Some((a, 4)), None),
                    SimdInst::VmovqToXmm {
                        src: RegOrMem::Mem(a),
                        ..
                    } => (Some((a, 8)), None),
                    SimdInst::VmovdFromXmm {
                        dst: RegOrMem::Mem(a),
                        ..
                    } => (None, Some((a, 4))),
                    SimdInst::VmovqFromXmm {
                        dst: RegOrMem::Mem(a),
                        ..
                    } => (None, Some((a, 8))),
                    SimdInst::Vpbroadcast {
                        elem,
                        src_is_mem: true,
                        src_mem,
                        ..
                    } => {
                        let eb = match elem {
                            SimdElemWidth::B8 => 1,
                            SimdElemWidth::W16 => 2,
                            SimdElemWidth::D32 => 4,
                            SimdElemWidth::Q64 => 8,
                        };
                        (Some((src_mem, eb)), None)
                    }
                    SimdInst::Vbroadcasti128 { src, .. } => (Some((src, 16)), None),
                    SimdInst::Vextracti128 {
                        dst_is_mem: true,
                        dst_mem,
                        ..
                    } => (None, Some((dst_mem, 16))),
                    SimdInst::SimdBin {
                        is_256,
                        src2_is_mem: true,
                        src2_mem,
                        ..
                    }
                    | SimdInst::SimdShuffleImm {
                        is_256,
                        src_is_mem: true,
                        src_mem: src2_mem,
                        ..
                    } => (Some((src2_mem, if is_256 { 32 } else { 16 })), None),
                    SimdInst::SimdBinImm {
                        op,
                        is_256,
                        src2_is_mem: true,
                        src2_mem,
                        ..
                    } => {
                        let nb = if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 {
                            16
                        } else {
                            32
                        };
                        (Some((src2_mem, nb)), None)
                    }
                    _ => (None, None),
                };
            if let Some((addr, n)) = mem_src_req {
                hint.mem_src = Some(
                    ctx.prove_vec_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        n,
                        true,
                    )
                    .ok_or_else(|| {
                        format!("SIMD load OOB/secret addr at 0x{:x}: {si:?}", core.rip)
                    })?,
                );
            }
            if let Some((addr, n)) = mem_dst_req {
                hint.mem_dst = Some(
                    ctx.prove_vec_mem_access(
                        dag,
                        regions,
                        rdata_base,
                        rdata,
                        &core.regs,
                        addr,
                        fallthrough,
                        n,
                        false,
                    )
                    .ok_or_else(|| {
                        format!("SIMD store OOB/secret addr at 0x{:x}: {si:?}", core.rip)
                    })?,
                );
            }
        }

        _ => {
            return Err(format!(
                "unexpected control-flow instruction in straight-line step at 0x{:x}: {inst:?}",
                core.rip
            ));
        }
    }

    if !region_invs.is_empty() {
        if let Some(ref mut mc) = hint.mem_dst {
            let store_w = match inst {
                X86Inst::Mov { width, .. }
                | X86Inst::AluBin { width, .. }
                | X86Inst::AluUnary { width, .. }
                | X86Inst::Shift { width, .. }
                | X86Inst::DoubleShift { width, .. }
                | X86Inst::BitTest {
                    set_bit: true,
                    width,
                    ..
                }
                | X86Inst::Xchg { width, .. }
                | X86Inst::Xadd { width, .. }
                | X86Inst::Cmpxchg { width, .. } => Some(width),
                X86Inst::Setcc { .. } => Some(Width::W8),
                X86Inst::Push { .. } => Some(Width::W64),
                _ => None,
            };
            if let Some(w) = store_w {
                tighten_store_sub_range_for_invs(dag, ctx, regions, region_invs, w, mc);
            }
        }
    }

    Ok(hint)
}
