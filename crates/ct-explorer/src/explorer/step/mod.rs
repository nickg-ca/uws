//! Symbolic block DFS exploration, edge resolution, and `REP` terminator builders.

use super::calls_analysis::{
    classify_caller_ptr, single_trace_sub_jcc_cand_reg, single_trace_zext_cand_reg,
};
use super::cert_emit::decode_at_rip;
use super::inst_hint::{
    alloc_override_buf, attach_store_inv_val_cert, build_inst_hint, empty_hint, read_mem_local,
};
use super::join::{
    WidenPlanOutcome, WidenSlotPlan, apply_widen_secrecy_prs_patch, apply_widen_slot_plan,
    build_edge_cert_to_slot, build_edge_deduction_ctx, build_edge_deduction_ctx_ext,
    edge_can_subsume_fast, embed_nodes_into_dag, infer_header_var_subst,
    infer_slot_var_subst_for_join, plan_widen_slot_for_join_with_prune,
    prove_abs_byte_embed_subsumes, prove_abs_flag_embed_subsumes, prove_constraint_in_ctx,
    synthesize_loop_latch_slot, widen_header_slot,
};
use super::state::{
    collect_loop_body_cmp_guards, compact_block_entry, compact_block_entry_vars_with_pub_ranges,
    compact_block_entry_with_pub_ranges, compute_entry_killed_reg_bytes_flags,
    compute_entry_must_pub_bytes_ext, core_ptr_reg_mask, ground_gpr_signature,
    prune_dead_assumptions, single_trace_cmov_ptr_secret_flag, slot_bounded_call_arg_mask,
    slot_ground_gpr_signature, slot_ptr_reg_mask, stack_cmp_discriminant_mismatch,
    sym_nodes_struct_eq,
};
use super::{
    BlockSlot, BundleBuilder, DiamondPatch, FailedWidenSig, HeaderBackEdgeFailure, OwnedBlockCert,
    OwnedBlockReleaseCert, OwnedCallReleaseCert, OwnedEdgeCert, OwnedHltCert, OwnedHltIrqCert,
    OwnedInstReleaseCert, OwnedRepCert, OwnedRetCert, OwnedTermCert, RetSite, apply_diamond_patch,
    apply_diamond_patch_secrecy_edges, find_contradiction_cert, sanitize_ymm_for_entry,
    widen_ymm_state,
};
use super::{secrecy_pub_ranges, secrecy_releases, secrecy_rep_strided};
use std::collections::{HashMap, HashSet};
use uws_ct_dag::dag::{
    ProofCtx, REG_R10, REG_R11, REG_RAX, REG_RCX, REG_RDI, REG_RSI, REG_RSP, SymDag,
    abs_word_from_node, lookup_override_local, raw_word_node_w64, read_reg_local, write_reg_local,
};
use uws_ct_dag::loops::{
    BlockEntrySnap, HeaderVarKind, RepStrategy, synthesize_loop_header_with_guards,
};
use uws_x86_ct::isa::model::{
    AluOp, MemAddr, Operand, RegOrMem, ShiftCount, ShiftOp, UnaryOp, Width, X86Inst, shift_mask,
    width_mask,
};
use uws_x86_ct::symbolic::cert::{
    M3EdgeRangeMap, M3RepStridedCopyCert, MAX_PUB_RANGES, PubMemRange, PubRangeAccessCert,
    PubRangeOp, PubRangeWriteCert, ReleaseWitness,
};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlag, AbsFlagPub, AbsWord, Constraint, FlagId, FreshLoadBind,
    FreshVarDecl, MemRegionSpec, ProofRule, RegionDefault, RegionKind, SymFlags, SymNode,
    TrackedMemByte, VerifiedStep, check_region_default_is_pub, constraint_eq_exec,
    lookup_override_abs_exec, region_is_pub_ro_exec, region_uses_overrides_exec,
};
use uws_x86_ct::symbolic::step::{
    InstCertHint, MAX_OVERRIDES, MemAccessCert, PubOpHint, SingleTracePromote, StepBlockCtx,
    SymCoreState, check_abs_word_is_pub, is_ext_nonterm_inst, step_sym_ext_inst,
    step_sym_hw_rng_single_trace, step_sym_inst, write_mem_abs_exec,
};

mod block_body;
mod edge;
mod rep;

fn is_straight_line_epilogue(code_base: u64, code: &[u8], start_rip: u64) -> bool {
    let mut scan_rip = start_rip;
    for _ in 0..24 {
        let Ok((si, slen)) = decode_at_rip(code_base, code, scan_rip) else {
            return false;
        };
        match si {
            X86Inst::Ret => return true,
            X86Inst::Jmp { .. }
            | X86Inst::Jcc { .. }
            | X86Inst::Call { .. }
            | X86Inst::Hlt
            | X86Inst::Ud2 => return false,
            _ => {}
        }
        scan_rip = scan_rip.saturating_add(slen as u64);
    }
    false
}

fn collect_dyn_stack_store_upcoming_disps(code_base: u64, code: &[u8], start_rip: u64) -> Vec<i64> {
    let Ok((first, _)) = decode_at_rip(code_base, code, start_rip) else {
        return Vec::new();
    };
    let first_ma = match first {
        X86Inst::Mov {
            dst: RegOrMem::Mem(ma),
            ..
        }
        | X86Inst::Mov {
            src_op: Operand::Mem(ma),
            ..
        }
        | X86Inst::Movzx {
            src: RegOrMem::Mem(ma),
            ..
        }
        | X86Inst::Movsx {
            src: RegOrMem::Mem(ma),
            ..
        } => ma,
        _ => return Vec::new(),
    };
    if first_ma.rip_rel || first_ma.base != Some(REG_RSP) || first_ma.index.is_none() {
        return Vec::new();
    }
    let mut disps = vec![first_ma.disp];
    let push_ma = |disps: &mut Vec<i64>, ma: MemAddr| {
        if !ma.rip_rel && ma.base == Some(REG_RSP) && !disps.contains(&ma.disp) && disps.len() < 8 {
            disps.push(ma.disp);
        }
    };
    let mut scan_rip = start_rip;
    for _ in 0..24 {
        let Ok((si, slen)) = decode_at_rip(code_base, code, scan_rip) else {
            break;
        };
        match si {
            X86Inst::Mov { dst, src_op, .. } => {
                if let RegOrMem::Mem(ma) = dst {
                    if ma.index.is_some() {
                        push_ma(&mut disps, ma);
                    }
                }
                if let Operand::Mem(ma) = src_op {
                    push_ma(&mut disps, ma);
                }
            }
            X86Inst::Movzx {
                src: RegOrMem::Mem(ma),
                ..
            }
            | X86Inst::Movsx {
                src: RegOrMem::Mem(ma),
                ..
            } => push_ma(&mut disps, ma),
            X86Inst::AluBin {
                dst: RegOrMem::Reg(_),
                src_op: Operand::Mem(ma),
                ..
            } => push_ma(&mut disps, ma),
            _ => {}
        }
        if disps.len() >= 8
            || matches!(
                si,
                X86Inst::Ret
                    | X86Inst::Ud2
                    | X86Inst::Hlt
                    | X86Inst::Iretq
                    | X86Inst::Call { .. }
                    | X86Inst::Jmp { .. }
            )
        {
            break;
        }
        scan_rip = scan_rip.wrapping_add(slen as u64);
    }
    disps
}

fn collect_jmp_target_dyn_stack_disps(code_base: u64, code: &[u8], target: u64) -> Vec<i64> {
    let disps = collect_dyn_stack_store_upcoming_disps(code_base, code, target);
    if !disps.is_empty() {
        return disps;
    }
    let mut out = Vec::new();
    let mut scan_rip = target;
    for _ in 0..16 {
        let Ok((si, slen)) = decode_at_rip(code_base, code, scan_rip) else {
            break;
        };
        if let X86Inst::Lea { addr: src, .. } = si
            && !src.rip_rel
            && src.base == Some(REG_RSP)
            && src.index.is_none()
            && !out.contains(&src.disp)
            && out.len() < 8
        {
            out.push(src.disp);
        }
        if let X86Inst::Jcc { target: jt, .. } = si
            && jt.abs_diff(target) <= 256
        {
            for d in collect_dyn_stack_store_upcoming_disps(code_base, code, jt) {
                if !out.contains(&d) && out.len() < 8 {
                    out.push(d);
                }
            }
        }
        if out.len() >= 8
            || matches!(
                si,
                X86Inst::Ret
                    | X86Inst::Ud2
                    | X86Inst::Hlt
                    | X86Inst::Iretq
                    | X86Inst::Call { .. }
                    | X86Inst::Jmp { .. }
            )
        {
            break;
        }
        scan_rip = scan_rip.wrapping_add(slen as u64);
    }
    out
}

fn copy_src_node_into(
    src_nodes: &[SymNode],
    root: u16,
    dst_dag: &mut SymDag,
    map: &mut HashMap<u16, u16>,
) -> u16 {
    if let Some(&mapped) = map.get(&root) {
        return mapped;
    }
    let map_fpub = |fp: AbsFlagPub, m: &HashMap<u16, u16>| -> AbsFlagPub {
        match fp {
            AbsFlagPub::Const(b) => AbsFlagPub::Const(b),
            AbsFlagPub::Sym(n) => AbsFlagPub::Sym(m[&n]),
        }
    };
    let map_fexec = |f: AbsFlag, m: &HashMap<u16, u16>| -> AbsFlag {
        match f {
            AbsFlag::Sym(n) => AbsFlag::Sym(m[&n]),
            other => other,
        }
    };
    let map_bpub = |bp: AbsBytePub, m: &HashMap<u16, u16>| -> AbsBytePub {
        match bp {
            AbsBytePub::Const(c) => AbsBytePub::Const(c),
            AbsBytePub::SymByte { node, byte_idx } => AbsBytePub::SymByte {
                node: m[&node],
                byte_idx,
            },
        }
    };
    let mut stack: Vec<(u16, bool)> = vec![(root, false)];
    while let Some((idx, visited)) = stack.pop() {
        if map.contains_key(&idx) {
            continue;
        }
        let nd = src_nodes[idx as usize];
        if !visited {
            stack.push((idx, true));
            super::state::for_each_sym_node_child(nd, |c| {
                if !map.contains_key(&c) {
                    stack.push((c, false));
                }
            });
            continue;
        }
        let mapped = match nd {
            SymNode::Var(v) => dst_dag.var(v),
            SymNode::Const(c) => dst_dag.const_u64(c),
            SymNode::AluVal {
                bin_op,
                w,
                a,
                b,
                cf_in,
            } => dst_dag.alu_val_cf(w, bin_op, map[&a], map[&b], map_fpub(cf_in, map)),
            SymNode::UnaryVal { un_op, w, a } => dst_dag.unary_val(w, un_op, map[&a]),
            SymNode::ShiftVal { sh_op, w, a, cnt } => {
                dst_dag.shift_val(w, sh_op, map[&a], map[&cnt])
            }
            SymNode::DoubleShiftVal {
                left,
                w,
                dst,
                src,
                cnt,
            } => dst_dag.dshift_val(left, w, map[&dst], map[&src], map[&cnt]),
            SymNode::SignExt { src_w, dst_w, a } => dst_dag.sign_ext(src_w, dst_w, map[&a]),
            SymNode::CqoVal { w, a } => dst_dag.cqo_val(w, map[&a]),
            SymNode::MulLo { signed, w, a, b } => dst_dag.mul_lo(w, signed, map[&a], map[&b]),
            SymNode::MulHi { signed, w, a, b } => dst_dag.mul_hi(w, signed, map[&a], map[&b]),
            SymNode::DivQuot {
                signed,
                w,
                lo,
                hi,
                div,
            } => dst_dag.div_quot(signed, w, map[&lo], map[&hi], map[&div]),
            SymNode::DivRem {
                signed,
                w,
                lo,
                hi,
                div,
            } => dst_dag.div_rem(signed, w, map[&lo], map[&hi], map[&div]),
            SymNode::BitSetVal { w, a, bit_off } => dst_dag.bit_set_val(w, map[&a], map[&bit_off]),
            SymNode::SetccVal { cond } => dst_dag.setcc_val(map_fpub(cond, map)),
            SymNode::LoadPub { addr, w } => dst_dag.load_pub(map[&addr], w),
            SymNode::AddrVal {
                base,
                index,
                scale,
                disp,
                mask,
            } => dst_dag.addr_val(
                base.map(|b| map[&b]),
                index.map(|ix| map[&ix]),
                scale,
                disp,
                mask,
            ),
            SymNode::PackBytes {
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
            } => dst_dag.pack_bytes([
                map_bpub(b0, map),
                map_bpub(b1, map),
                map_bpub(b2, map),
                map_bpub(b3, map),
                map_bpub(b4, map),
                map_bpub(b5, map),
                map_bpub(b6, map),
                map_bpub(b7, map),
            ]),
            SymNode::Ite { cond, t_val, f_val } => {
                dst_dag.ite(map_fpub(cond, map), map[&t_val], map[&f_val])
            }
            SymNode::AluFlag {
                bin_op,
                w,
                which,
                a,
                b,
                cf_in,
            } => dst_dag.alu_flag(w, bin_op, which, map[&a], map[&b], map_fpub(cf_in, map)),
            SymNode::UnaryFlag { un_op, w, which, a } => {
                dst_dag.unary_flag(w, un_op, which, map[&a])
            }
            SymNode::ShiftFlag {
                sh_op,
                w,
                which,
                a,
                cnt,
            } => dst_dag.shift_flag(w, sh_op, which, map[&a], map[&cnt]),
            SymNode::DoubleShiftFlag {
                left,
                w,
                which,
                dst,
                src,
                cnt,
            } => dst_dag.dshift_flag(left, w, which, map[&dst], map[&src], map[&cnt]),
            SymNode::MulOvf { signed, w, a, b } => dst_dag.mul_ovf(signed, w, map[&a], map[&b]),
            SymNode::BtCf { w, a, bit_off } => dst_dag.bt_cf(w, map[&a], map[&bit_off]),
            SymNode::CondCode {
                cc,
                cf,
                pf,
                zf,
                sf,
                of,
            } => dst_dag.intern(SymNode::CondCode {
                cc,
                cf: map_fexec(cf, map),
                pf: map_fexec(pf, map),
                zf: map_fexec(zf, map),
                sf: map_fexec(sf, map),
                of: map_fexec(of, map),
            }),
        };
        map.insert(idx, mapped);
    }
    map[&root]
}

fn try_step_b3_shift_imm_byte_zero(
    core: &mut SymCoreState,
    inst: X86Inst,
    inst_len: u64,
) -> Option<InstCertHint> {
    let X86Inst::Shift {
        sh_op,
        width,
        has_rex,
        dst: RegOrMem::Reg(r),
        count: ShiftCount::Imm(raw_c),
    } = inst
    else {
        return None;
    };
    if !matches!(sh_op, ShiftOp::Shl | ShiftOp::Shr)
        || !matches!(width, Width::W16 | Width::W32 | Width::W64)
        || r >= 16
    {
        return None;
    }
    let masked = raw_c & shift_mask(width);
    let wb = width.byte_len();
    if masked == 0 || !masked.is_multiple_of(8) || (masked as usize) >= wb * 8 {
        return None;
    }
    let old_w = read_reg_local(&core.regs, r, width, has_rex);
    if check_abs_word_is_pub(old_w, width) {
        return None;
    }
    let k = (masked / 8) as usize;
    let mut bytes = [AbsByte::Const(0u8); 8];
    for j in 0..wb {
        bytes[j] = match sh_op {
            ShiftOp::Shl => {
                if j >= k {
                    old_w.bytes[j - k]
                } else {
                    AbsByte::Const(0u8)
                }
            }
            ShiftOp::Shr => {
                if j < wb - k {
                    old_w.bytes[j + k]
                } else {
                    AbsByte::Const(0u8)
                }
            }
            _ => unreachable!(),
        };
    }
    write_reg_local(&mut core.regs, r, width, has_rex, AbsWord { bytes });
    core.flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    core.rip = core.rip.wrapping_add(inst_len);
    Some(empty_hint())
}

fn try_step_b7b_alu_zero(
    core: &mut SymCoreState,
    inst: X86Inst,
    inst_len: u64,
) -> Option<InstCertHint> {
    let X86Inst::AluBin {
        bin_op,
        width,
        has_rex,
        dst: RegOrMem::Reg(r1),
        src_op,
    } = inst
    else {
        return None;
    };
    if !matches!(bin_op, AluOp::Test | AluOp::And) || r1 >= 16 {
        return None;
    }
    let wb = width.byte_len();
    let is_zero =
        |aw: AbsWord| -> bool { (0..wb).all(|k| matches!(aw.bytes[k], AbsByte::Const(0u8))) };
    let aw_dst = read_reg_local(&core.regs, r1, width, has_rex);
    let dst_is_zero = is_zero(aw_dst);
    let (src_is_zero, src_is_pub) = match src_op {
        Operand::Reg(r2) if r2 < 16 => {
            let aw_src = read_reg_local(&core.regs, r2, width, has_rex);
            (is_zero(aw_src), check_abs_word_is_pub(aw_src, width))
        }
        Operand::Imm(imm) => ((imm & width_mask(width)) == 0, true),
        _ => return None,
    };
    if !(dst_is_zero || src_is_zero) || (check_abs_word_is_pub(aw_dst, width) && src_is_pub) {
        return None;
    }
    if matches!(bin_op, AluOp::And) {
        write_reg_local(
            &mut core.regs,
            r1,
            width,
            has_rex,
            AbsWord {
                bytes: [AbsByte::Const(0u8); 8],
            },
        );
    }
    core.flags = SymFlags {
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Const(true),
        af: AbsFlag::Secret,
        zf: AbsFlag::Const(true),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    core.rip = core.rip.wrapping_add(inst_len);
    Some(empty_hint())
}

#[allow(clippy::too_many_arguments)]
fn try_step_b7a_mixed_pub_prefix_load(
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    block_fresh_vars: &mut Vec<FreshVarDecl>,
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &[TrackedMemByte],
    inst: X86Inst,
    inst_len: u64,
) -> Option<InstCertHint> {
    let X86Inst::Mov {
        width,
        has_rex,
        dst: RegOrMem::Reg(dr),
        src_op: Operand::Mem(ma),
    } = inst
    else {
        return None;
    };
    if dr >= 16 || !matches!(width, Width::W16 | Width::W32 | Width::W64) {
        return None;
    }
    let fallthrough = core.rip.wrapping_add(inst_len);
    let (s0, n0) = (ctx.steps.len(), dag.nodes.len());
    let Some(mut mc) = ctx.prove_mem_access(
        dag,
        regions,
        rdata_base,
        rdata,
        &core.regs,
        ma,
        fallthrough,
        width,
        true,
    ) else {
        ctx.rollback_to(dag, s0, n0);
        return None;
    };
    let Some(c_off) = mc.const_off else {
        ctx.rollback_to(dag, s0, n0);
        return None;
    };
    if c_off > u32::MAX - 8
        || mc.inv_val_cert.is_some()
        || mc.sub_range.is_some()
        || mc.stride_slot.is_some()
        || (mc.region_idx as usize) >= regions.len()
    {
        ctx.rollback_to(dag, s0, n0);
        return None;
    }
    let reg = regions[mc.region_idx as usize];
    if reg.is_dma
        || !region_uses_overrides_exec(reg.kind)
        || !matches!(
            reg.default_class,
            RegionDefault::StridedPubPrefix { .. } | RegionDefault::StridedSecretRanges { .. }
        )
    {
        ctx.rollback_to(dag, s0, n0);
        return None;
    }
    let wb = width.byte_len();
    let p0 = check_region_default_is_pub(reg.default_class, c_off);
    let p1 = wb >= 2 && check_region_default_is_pub(reg.default_class, c_off + 1);
    let p2 = wb >= 4 && check_region_default_is_pub(reg.default_class, c_off + 2);
    let p3 = wb >= 4 && check_region_default_is_pub(reg.default_class, c_off + 3);
    let p4_7 = wb >= 8
        && check_region_default_is_pub(reg.default_class, c_off + 4)
        && check_region_default_is_pub(reg.default_class, c_off + 5)
        && check_region_default_is_pub(reg.default_class, c_off + 6)
        && check_region_default_is_pub(reg.default_class, c_off + 7);
    let all_default_pub = p0 && (wb < 2 || p1) && (wb < 4 || (p2 && p3)) && (wb < 8 || p4_7);
    let all_bytes_pub = (0..wb as u32).all(|k| {
        check_region_default_is_pub(reg.default_class, c_off + k)
            || matches!(
                lookup_override_local(overrides, mc.region_idx, c_off + k),
                Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
            )
    });
    if !p0 || all_default_pub || all_bytes_pub || *cur_var == u16::MAX || *cur_var != dag.num_vars {
        ctx.rollback_to(dag, s0, n0);
        return None;
    }
    let pub_w = if matches!(width, Width::W64) && p0 && p1 && p2 && p3 {
        Width::W32
    } else if matches!(width, Width::W32 | Width::W64) && p0 && p1 {
        Width::W16
    } else {
        Width::W8
    };
    let pub_wb = pub_w.byte_len();
    let fv = dag.alloc_var();
    block_fresh_vars.push(FreshVarDecl::Unconstrained);
    let vn = dag.var(fv);
    *cur_var += 1;
    mc.load_pub_node = Some(vn);
    let aw = AbsWord {
        bytes: [
            AbsByte::PubExpr {
                node: vn,
                byte_idx: 0,
            },
            if pub_wb >= 2 {
                AbsByte::PubExpr {
                    node: vn,
                    byte_idx: 1,
                }
            } else {
                AbsByte::Secret
            },
            if pub_wb >= 4 {
                AbsByte::PubExpr {
                    node: vn,
                    byte_idx: 2,
                }
            } else {
                AbsByte::Secret
            },
            if pub_wb >= 4 {
                AbsByte::PubExpr {
                    node: vn,
                    byte_idx: 3,
                }
            } else {
                AbsByte::Secret
            },
            AbsByte::Secret,
            AbsByte::Secret,
            AbsByte::Secret,
            AbsByte::Secret,
        ],
    };
    write_reg_local(&mut core.regs, dr, width, has_rex, aw);
    core.rip = fallthrough;
    let mut hint = empty_hint();
    hint.mem_src = Some(mc);
    Some(hint)
}

fn reintern_probe_node(src: &SymDag, dst: &mut SymDag, node: u16) -> Option<u16> {
    use uws_x86_ct::symbolic::domain::{AbsBytePub, AbsFlag};
    let reintern_flag_pub = |dst: &mut SymDag, f: AbsFlagPub| -> Option<AbsFlagPub> {
        Some(match f {
            AbsFlagPub::Const(c) => AbsFlagPub::Const(c),
            AbsFlagPub::Sym(n) => AbsFlagPub::Sym(reintern_probe_node(src, dst, n)?),
        })
    };
    let reintern_flag = |dst: &mut SymDag, f: AbsFlag| -> Option<AbsFlag> {
        Some(match f {
            AbsFlag::Const(c) => AbsFlag::Const(c),
            AbsFlag::Sym(n) => AbsFlag::Sym(reintern_probe_node(src, dst, n)?),
            AbsFlag::Secret => AbsFlag::Secret,
        })
    };
    let reintern_byte_pub = |dst: &mut SymDag, b: AbsBytePub| -> Option<AbsBytePub> {
        Some(match b {
            AbsBytePub::Const(c) => AbsBytePub::Const(c),
            AbsBytePub::SymByte { node: n, byte_idx } => AbsBytePub::SymByte {
                node: reintern_probe_node(src, dst, n)?,
                byte_idx,
            },
        })
    };
    let nd = *src.nodes.get(node as usize)?;
    Some(match nd {
        SymNode::Const(v) => dst.const_u64(v),
        SymNode::Var(v) => dst.var(v),
        SymNode::AluVal {
            bin_op,
            w,
            a,
            b,
            cf_in,
        } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            let b2 = reintern_probe_node(src, dst, b)?;
            let c2 = reintern_flag_pub(dst, cf_in)?;
            dst.alu_val_cf(w, bin_op, a2, b2, c2)
        }
        SymNode::UnaryVal { un_op, w, a } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            dst.intern(SymNode::UnaryVal { un_op, w, a: a2 })
        }
        SymNode::ShiftVal { sh_op, w, a, cnt } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            let cnt2 = reintern_probe_node(src, dst, cnt)?;
            dst.intern(SymNode::ShiftVal {
                sh_op,
                w,
                a: a2,
                cnt: cnt2,
            })
        }
        SymNode::DoubleShiftVal {
            left,
            w,
            dst: d,
            src: s,
            cnt,
        } => {
            let d2 = reintern_probe_node(src, dst, d)?;
            let s2 = reintern_probe_node(src, dst, s)?;
            let cnt2 = reintern_probe_node(src, dst, cnt)?;
            dst.intern(SymNode::DoubleShiftVal {
                left,
                w,
                dst: d2,
                src: s2,
                cnt: cnt2,
            })
        }
        SymNode::SignExt { src_w, dst_w, a } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            dst.intern(SymNode::SignExt {
                src_w,
                dst_w,
                a: a2,
            })
        }
        SymNode::CqoVal { w, a } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            dst.intern(SymNode::CqoVal { w, a: a2 })
        }
        SymNode::AddrVal {
            base,
            index,
            scale,
            disp,
            mask,
        } => {
            let b2 = match base {
                Some(bn) => Some(reintern_probe_node(src, dst, bn)?),
                None => None,
            };
            let i2 = match index {
                Some(idx) => Some(reintern_probe_node(src, dst, idx)?),
                None => None,
            };
            dst.intern(SymNode::AddrVal {
                base: b2,
                index: i2,
                scale,
                disp,
                mask,
            })
        }
        SymNode::MulLo { signed, w, a, b } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            let b2 = reintern_probe_node(src, dst, b)?;
            dst.intern(SymNode::MulLo {
                signed,
                w,
                a: a2,
                b: b2,
            })
        }
        SymNode::MulHi { signed, w, a, b } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            let b2 = reintern_probe_node(src, dst, b)?;
            dst.intern(SymNode::MulHi {
                signed,
                w,
                a: a2,
                b: b2,
            })
        }
        SymNode::DivQuot {
            signed,
            w,
            lo,
            hi,
            div,
        } => {
            let lo2 = reintern_probe_node(src, dst, lo)?;
            let hi2 = reintern_probe_node(src, dst, hi)?;
            let div2 = reintern_probe_node(src, dst, div)?;
            dst.intern(SymNode::DivQuot {
                signed,
                w,
                lo: lo2,
                hi: hi2,
                div: div2,
            })
        }
        SymNode::DivRem {
            signed,
            w,
            lo,
            hi,
            div,
        } => {
            let lo2 = reintern_probe_node(src, dst, lo)?;
            let hi2 = reintern_probe_node(src, dst, hi)?;
            let div2 = reintern_probe_node(src, dst, div)?;
            dst.intern(SymNode::DivRem {
                signed,
                w,
                lo: lo2,
                hi: hi2,
                div: div2,
            })
        }
        SymNode::BitSetVal { w, a, bit_off } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            let b2 = reintern_probe_node(src, dst, bit_off)?;
            dst.intern(SymNode::BitSetVal {
                w,
                a: a2,
                bit_off: b2,
            })
        }
        SymNode::Ite { cond, t_val, f_val } => {
            let c2 = reintern_flag_pub(dst, cond)?;
            let t2 = reintern_probe_node(src, dst, t_val)?;
            let f2 = reintern_probe_node(src, dst, f_val)?;
            dst.intern(SymNode::Ite {
                cond: c2,
                t_val: t2,
                f_val: f2,
            })
        }
        SymNode::SetccVal { cond } => {
            let c2 = reintern_flag_pub(dst, cond)?;
            dst.intern(SymNode::SetccVal { cond: c2 })
        }
        SymNode::LoadPub { addr, w } => {
            let a2 = reintern_probe_node(src, dst, addr)?;
            dst.intern(SymNode::LoadPub { addr: a2, w })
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
        } => {
            let nb0 = reintern_byte_pub(dst, b0)?;
            let nb1 = reintern_byte_pub(dst, b1)?;
            let nb2 = reintern_byte_pub(dst, b2)?;
            let nb3 = reintern_byte_pub(dst, b3)?;
            let nb4 = reintern_byte_pub(dst, b4)?;
            let nb5 = reintern_byte_pub(dst, b5)?;
            let nb6 = reintern_byte_pub(dst, b6)?;
            let nb7 = reintern_byte_pub(dst, b7)?;
            dst.intern(SymNode::PackBytes {
                b0: nb0,
                b1: nb1,
                b2: nb2,
                b3: nb3,
                b4: nb4,
                b5: nb5,
                b6: nb6,
                b7: nb7,
            })
        }
        SymNode::AluFlag {
            bin_op,
            w,
            a,
            b,
            cf_in,
            which,
        } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            let b2 = reintern_probe_node(src, dst, b)?;
            let c2 = reintern_flag_pub(dst, cf_in)?;
            dst.intern(SymNode::AluFlag {
                bin_op,
                w,
                a: a2,
                b: b2,
                cf_in: c2,
                which,
            })
        }
        SymNode::UnaryFlag { un_op, w, a, which } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            dst.intern(SymNode::UnaryFlag {
                un_op,
                w,
                a: a2,
                which,
            })
        }
        SymNode::ShiftFlag {
            sh_op,
            w,
            a,
            cnt,
            which,
        } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            let cnt2 = reintern_probe_node(src, dst, cnt)?;
            dst.intern(SymNode::ShiftFlag {
                sh_op,
                w,
                a: a2,
                cnt: cnt2,
                which,
            })
        }
        SymNode::DoubleShiftFlag {
            left,
            w,
            dst: d,
            src: s,
            cnt,
            which,
        } => {
            let d2 = reintern_probe_node(src, dst, d)?;
            let s2 = reintern_probe_node(src, dst, s)?;
            let cnt2 = reintern_probe_node(src, dst, cnt)?;
            dst.intern(SymNode::DoubleShiftFlag {
                left,
                w,
                dst: d2,
                src: s2,
                cnt: cnt2,
                which,
            })
        }
        SymNode::MulOvf { signed, w, a, b } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            let b2 = reintern_probe_node(src, dst, b)?;
            dst.intern(SymNode::MulOvf {
                signed,
                w,
                a: a2,
                b: b2,
            })
        }
        SymNode::BtCf { w, a, bit_off } => {
            let a2 = reintern_probe_node(src, dst, a)?;
            let b2 = reintern_probe_node(src, dst, bit_off)?;
            dst.intern(SymNode::BtCf {
                w,
                a: a2,
                bit_off: b2,
            })
        }
        SymNode::CondCode {
            cc,
            cf,
            pf,
            zf,
            sf,
            of,
        } => {
            let ncf = reintern_flag(dst, cf)?;
            let npf = reintern_flag(dst, pf)?;
            let nzf = reintern_flag(dst, zf)?;
            let nsf = reintern_flag(dst, sf)?;
            let nof = reintern_flag(dst, of)?;
            dst.intern(SymNode::CondCode {
                cc,
                cf: ncf,
                pf: npf,
                zf: nzf,
                sf: nsf,
                of: nof,
            })
        }
    })
}

fn filter_rep_pub_ranges(
    dag: &SymDag,
    width: Width,
    dst_mc: &MemAccessCert,
    cur_prs: &[PubMemRange],
) -> Vec<PubMemRange> {
    let wb_u64 = width.byte_len() as u64;
    cur_prs
        .iter()
        .copied()
        .filter(|pr| {
            if pr.region_idx != dst_mc.region_idx {
                return true;
            }
            if let (Some(w_c_off), Some(p_off), Some(p_len)) = (
                dst_mc.const_off,
                dag.const_of(pr.off_node),
                dag.const_of(pr.len_node),
            ) {
                let w_off = w_c_off as u64;
                return (w_off <= u64::MAX - wb_u64 && w_off + wb_u64 <= p_off)
                    || (p_off <= u64::MAX - p_len && p_off + p_len <= w_off);
            }
            false
        })
        .collect()
}

fn finish_edge_with_secrecy_maps(
    m3_enabled: bool,
    src_dag: &mut SymDag,
    edge_ctx: &mut ProofCtx,
    mut edge: OwnedEdgeCert,
    src_prs: &[PubMemRange],
    dst_prs: &[PubMemRange],
) -> Result<(OwnedEdgeCert, Vec<M3EdgeRangeMap>), String> {
    if !m3_enabled {
        return Ok((edge, Vec::new()));
    }
    let maps = secrecy_pub_ranges::build_secrecy_edge_range_maps(
        src_dag,
        edge_ctx,
        &edge.node_map,
        src_prs,
        dst_prs,
    )?;
    if edge.edge_steps.len() != edge_ctx.steps.len() {
        edge.edge_steps = edge_ctx.steps.clone();
    }
    Ok((edge, maps))
}

#[allow(clippy::too_many_arguments)]
fn finish_edge_with_secrecy_maps_or_promote(
    m3_enabled: bool,
    src_dag: &mut SymDag,
    src_ctx: &mut ProofCtx,
    edge_ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    dest_ovs: &[TrackedMemByte],
    mut edge: OwnedEdgeCert,
    dest_prs: &mut Vec<PubMemRange>,
    dst_prs: &[PubMemRange],
    post_edge_ops_out: &mut Option<(&mut Vec<PubRangeOp>, bool)>,
) -> Result<(OwnedEdgeCert, Vec<M3EdgeRangeMap>), String> {
    if !m3_enabled {
        return Ok((edge, Vec::new()));
    }
    match secrecy_pub_ranges::build_secrecy_edge_range_maps(
        src_dag,
        edge_ctx,
        &edge.node_map,
        dest_prs,
        dst_prs,
    ) {
        Ok(maps) => {
            if edge.edge_steps.len() != edge_ctx.steps.len() {
                edge.edge_steps = edge_ctx.steps.clone();
            }
            Ok((edge, maps))
        }
        Err(err) => {
            if !dst_prs.is_empty() {
                if let Some((ops_out, in_block_steps)) = post_edge_ops_out.as_mut() {
                    let saved_ops_len = ops_out.len();
                    let saved_prs_len = dest_prs.len();
                    let saved_src_ctx = if *in_block_steps {
                        Some(src_ctx.clone())
                    } else {
                        None
                    };
                    for dpr in dst_prs {
                        let m_off = edge.node_map[dpr.off_node as usize];
                        let m_len = edge.node_map[dpr.len_node as usize];
                        if let (Some(po), Some(pl)) = (
                            src_dag.eval_ground_u64(m_off),
                            src_dag.eval_ground_u64(m_len),
                        ) {
                            if pl > 0 && pl <= 1024 {
                                let p_ctx = if *in_block_steps {
                                    &mut *src_ctx
                                } else {
                                    &mut *edge_ctx
                                };
                                secrecy_pub_ranges::try_synthesize_b4b_promote_ovs(
                                    src_dag,
                                    p_ctx,
                                    regions,
                                    dest_ovs,
                                    dest_prs,
                                    ops_out,
                                    dpr.region_idx,
                                    Some(po),
                                    Some(pl),
                                );
                            }
                        }
                    }
                    if dest_prs.len() > saved_prs_len {
                        if let Ok(maps) = secrecy_pub_ranges::build_secrecy_edge_range_maps(
                            src_dag,
                            edge_ctx,
                            &edge.node_map,
                            dest_prs,
                            dst_prs,
                        ) {
                            if edge.edge_steps.len() != edge_ctx.steps.len() {
                                edge.edge_steps = edge_ctx.steps.clone();
                            }
                            return Ok((edge, maps));
                        }
                    }
                    ops_out.truncate(saved_ops_len);
                    dest_prs.truncate(saved_prs_len);
                    if let Some(sc) = saved_src_ctx {
                        *src_ctx = sc;
                    }
                }
            }
            Err(err)
        }
    }
}

impl<'a> BundleBuilder<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn explore_block_dfs(
        &mut self,
        fn_name: &str,
        num_func_vars: u16,
        ret_addr_node: u16,
        func_nodes: &[SymNode],
        regions: &[MemRegionSpec],
        b_idx: usize,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
    ) -> Result<(), String> {
        if !self.trace_hot {
            return self.explore_block_dfs_inner(
                fn_name,
                num_func_vars,
                ret_addr_node,
                func_nodes,
                regions,
                b_idx,
                ancestors,
                slots,
                ret_sites,
            );
        }
        let entry_rip = slots[b_idx].entry_core.rip;
        let blk_t0 = std::time::Instant::now();
        self.hot_child_us.push(0);
        let res = self.explore_block_dfs_inner(
            fn_name,
            num_func_vars,
            ret_addr_node,
            func_nodes,
            regions,
            b_idx,
            ancestors,
            slots,
            ret_sites,
        );
        let total_us = blk_t0.elapsed().as_micros();
        let child_us = self.hot_child_us.pop().unwrap_or(0);
        let self_us = total_us.saturating_sub(child_us);
        if let Some(parent_child) = self.hot_child_us.last_mut() {
            *parent_child = parent_child.saturating_add(total_us);
        }
        if let Some(map) = self.hot_stack.last_mut() {
            let e = map.entry(entry_rip).or_default();
            e.visits += 1;
            e.self_us = e.self_us.saturating_add(self_us);
        }
        res
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) fn explore_block_dfs_inner(
        &mut self,
        fn_name: &str,
        num_func_vars: u16,
        ret_addr_node: u16,
        func_nodes: &[SymNode],
        regions: &[MemRegionSpec],
        b_idx: usize,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
    ) -> Result<(), String> {
        if slots.len() > 32768 {
            return Err(format!(
                "{fn_name}: exceeded 32768 basic blocks (possible non-terminating unroll)"
            ));
        }
        self.record_goal_and_check_budget(
            fn_name,
            slots[b_idx].entry_core.rip,
            slots.len(),
            format!(
                "explore block {b_idx} @ 0x{:x} (ovs={}, assumps={})",
                slots[b_idx].entry_core.rip,
                slots[b_idx].entry_overrides.len(),
                slots[b_idx].assumptions.len()
            ),
        )?;
        if ancestors.len() > 4096 {
            return Err(format!(
                "{fn_name}: exceeded DFS depth 4096 at 0x{:x} (slots={})",
                slots[b_idx].entry_core.rip,
                slots.len()
            ));
        }

        let mut dag =
            SymDag::from_nodes(slots[b_idx].num_vars, (*slots[b_idx].entry_nodes).clone());
        let assumptions = slots[b_idx].assumptions.clone();
        // NOTE: Do NOT call `ctx.set_rdata(...)` in M2 mode — frozen
        // `crates/x86-ct/src/m2.rs::check_m2_block_exec` invokes `check_proof_steps` (without
        // `.rdata`), which rejects `ProofRule::RdataFiniteCheck`.
        let mut ctx = ProofCtx::new(assumptions.clone());
        ctx.import_premises_and_saturate(&mut dag);

        let entry_core = slots[b_idx].entry_core;
        let entry_overrides = slots[b_idx].entry_overrides.clone();
        let loop_scope = slots[b_idx].loop_scope;

        // Record visit at `entry_core.rip` in `loop_scope`, capturing a `BlockEntrySnap`
        // on the first visit (`prev_visits == 0`) for general loop header widening.
        let prev_visits = ancestors
            .iter()
            .filter(|(sc, rip, _)| *sc == loop_scope && *rip == entry_core.rip)
            .count();
        let snap_opt = if prev_visits == 0 {
            Some(BlockEntrySnap {
                rip: entry_core.rip,
                dag: dag.clone(),
                assumptions: assumptions.clone(),
                steps: ctx.steps.clone(),
                core: entry_core,
                ovs: entry_overrides.clone(),
                prs: slots[b_idx].entry_pub_ranges.clone(),
            })
        } else {
            None
        };
        ancestors.push((loop_scope, entry_core.rip, snap_opt));

        let res = self.explore_block_body(
            fn_name,
            num_func_vars,
            ret_addr_node,
            func_nodes,
            regions,
            b_idx,
            dag,
            assumptions,
            ctx,
            entry_core,
            entry_overrides,
            loop_scope,
            ancestors,
            slots,
            ret_sites,
        );

        ancestors.pop();
        res
    }

    /// Collect the set of `StackFrame` (`region_idx == 0`) byte offsets read (or needed by callees)
    /// in the already-explored subgraph reachable from `root_idx`, minus bytes purely overwritten
    /// in `root_idx` itself before any read. Returns `None` if any reachable block performs an
    /// unbounded dynamic stack read.
    pub fn collect_slot_needed_stack_offs(
        &self,
        slots: &[BlockSlot],
        root_idx: usize,
    ) -> Option<HashSet<u32>> {
        let mut visited: HashSet<usize> = HashSet::new();
        let mut work: Vec<usize> = vec![root_idx];
        let mut needed: HashSet<u32> = HashSet::new();
        let mut killed_in_root: HashSet<u32> = HashSet::new();

        let record_hint = |inst: X86Inst,
                           hint: &InstCertHint,
                           is_root: bool,
                           needed: &mut HashSet<u32>,
                           killed_in_root: &mut HashSet<u32>|
         -> bool {
            let record_read = |mc: uws_x86_ct::symbolic::step::MemAccessCert,
                               acc_len: u32,
                               needed: &mut HashSet<u32>,
                               killed_in_root: &HashSet<u32>|
             -> bool {
                if mc.region_idx != 0 {
                    return true;
                }
                if let Some(off) = mc.const_off {
                    for k in 0..acc_len {
                        let b = off.saturating_add(k);
                        if !killed_in_root.contains(&b) {
                            needed.insert(b);
                        }
                    }
                }
                // Dynamic-offset reads (`const_off == None`) never consult `overrides`
                // in `x86-ct::cert_step::read_mem_abs_exec` (they either bind a fresh
                // `PubUnknown`/`StridedPubPrefix` var or read `Secret`), so they do not
                // require preserving any `StackFrame` entry overrides.
                true
            };
            let acc_len = match inst {
                X86Inst::Mov { width, .. }
                | X86Inst::AluBin { width, .. }
                | X86Inst::AluUnary { width, .. }
                | X86Inst::Shift { width, .. }
                | X86Inst::DoubleShift { width, .. }
                | X86Inst::Cmovcc { width, .. } => width.byte_len() as u32,
                X86Inst::Movzx { src_width, .. } | X86Inst::Movsx { src_width, .. } => {
                    src_width.byte_len() as u32
                }
                X86Inst::Setcc { .. } => 1u32,
                _ => 8u32,
            };
            if let Some(mc) = hint.mem_src {
                if !record_read(mc, acc_len, needed, killed_in_root) {
                    return false;
                }
            }
            if let Some(mc) = hint.mem_dst {
                let is_pure_write = matches!(
                    inst,
                    X86Inst::Mov {
                        dst: RegOrMem::Mem(_),
                        ..
                    } | X86Inst::Setcc {
                        dst: RegOrMem::Mem(_),
                        ..
                    } | X86Inst::Push { .. }
                );
                if is_pure_write {
                    if is_root && mc.region_idx == 0 {
                        if let Some(off) = mc.const_off {
                            for k in 0..acc_len {
                                let b = off.saturating_add(k);
                                if !needed.contains(&b) {
                                    killed_in_root.insert(b);
                                }
                            }
                        }
                    }
                } else if !record_read(mc, acc_len, needed, killed_in_root) {
                    return false;
                }
            }
            true
        };

        while let Some(idx) = work.pop() {
            if !visited.insert(idx) {
                continue;
            }
            if visited.len() > 2048 {
                return None;
            }
            let is_root = idx == root_idx;
            let slot = slots.get(idx)?;
            let Some(blk) = slot.final_block.as_ref().map(|b| &b.base) else {
                // Active ancestor block: the only stack overrides an edge into it can
                // depend on are its already-fixed `entry_overrides` on `StackFrame`.
                if is_root {
                    return None;
                }
                for ov in &slot.entry_overrides {
                    if ov.region_idx == 0 && !killed_in_root.contains(&ov.off) {
                        needed.insert(ov.off);
                    }
                }
                continue;
            };
            let mut cur_rip = blk.entry_core.rip;
            for hint in &blk.inst_hints {
                let Ok((inst, ilen)) = decode_at_rip(self.code_base, self.code, cur_rip) else {
                    return None;
                };
                cur_rip = cur_rip.wrapping_add(ilen as u64);
                if !record_hint(inst, hint, is_root, &mut needed, &mut killed_in_root) {
                    return None;
                }
            }
            match &blk.term {
                OwnedTermCert::Jmp(e) => {
                    work.push(e.target_block as usize);
                }
                OwnedTermCert::Jcc {
                    taken_edge,
                    not_taken_edge,
                    ..
                } => {
                    if let Some(e) = taken_edge {
                        work.push(e.target_block as usize);
                    }
                    if let Some(e) = not_taken_edge {
                        work.push(e.target_block as usize);
                    }
                }
                OwnedTermCert::Fallthrough { last_hint, edge } => {
                    let Ok((inst, _)) = decode_at_rip(self.code_base, self.code, cur_rip) else {
                        return None;
                    };
                    if !record_hint(inst, last_hint, is_root, &mut needed, &mut killed_in_root) {
                        return None;
                    }
                    work.push(edge.target_block as usize);
                }
                OwnedTermCert::Rep(rc) => {
                    if let Some(mc) = rc.src_mem {
                        if mc.region_idx == 0 {
                            if let Some(off) = mc.const_off {
                                for k in 0..8u32 {
                                    let b = off.saturating_add(k);
                                    if !killed_in_root.contains(&b) {
                                        needed.insert(b);
                                    }
                                }
                            }
                        }
                    }
                    if let Some(e) = &rc.done_edge {
                        work.push(e.target_block as usize);
                    }
                    if let Some(e) = &rc.loop_edge {
                        work.push(e.target_block as usize);
                    }
                }
                OwnedTermCert::Call(cc) => {
                    let callee = self
                        .postorder_callees
                        .get(cc.callee_idx as usize)
                        .map(|c| &c.base)?;
                    let summary_needed = self
                        .callee_usage_summary
                        .get(&(cc.callee_idx as usize))
                        .map(|(_, v)| v.as_slice());
                    for (cr, bind) in cc.region_binds.iter().enumerate() {
                        if cr < 2 || bind.caller_region_idx != 0 {
                            continue;
                        }
                        if let Some(c_off) = bind.const_sub_off {
                            let ref_offs = summary_needed
                                .and_then(|v| v.get(cr))
                                .and_then(|o| o.as_deref());
                            if let Some(offs) = ref_offs {
                                for &rel in offs {
                                    let b = c_off.saturating_add(rel);
                                    if !killed_in_root.contains(&b) {
                                        needed.insert(b);
                                    }
                                }
                                if cr >= 3 {
                                    for rel in 0..16u32 {
                                        let b = c_off.saturating_add(rel);
                                        if !killed_in_root.contains(&b) {
                                            needed.insert(b);
                                        }
                                    }
                                }
                            } else {
                                for ov in &callee.entry_overrides {
                                    if ov.region_idx == (cr as u8) {
                                        let b = c_off.saturating_add(ov.off);
                                        if !killed_in_root.contains(&b) {
                                            needed.insert(b);
                                        }
                                    }
                                }
                                if cr == 2 {
                                    if let Some(&SymNode::Const(arg_len)) = callee
                                        .regions
                                        .get(2)
                                        .and_then(|r| callee.func_nodes.get(r.len_node as usize))
                                    {
                                        let cap = (arg_len.min(256)) as u32;
                                        for rel in 0x20..cap {
                                            let b = c_off.saturating_add(rel);
                                            if !killed_in_root.contains(&b) {
                                                needed.insert(b);
                                            }
                                        }
                                    }
                                } else {
                                    for rel in 0..16u32 {
                                        let b = c_off.saturating_add(rel);
                                        if !killed_in_root.contains(&b) {
                                            needed.insert(b);
                                        }
                                    }
                                }
                            }
                        } else if callee
                            .entry_overrides
                            .iter()
                            .any(|ov| ov.region_idx == (cr as u8))
                        {
                            return None;
                        }
                    }
                    work.push(cc.ret_edge.target_block as usize);
                    if let Some(ar) = &cc.alt_ret {
                        work.push(ar.ret_edge.target_block as usize);
                    }
                }
                OwnedTermCert::Hlt(hc) => {
                    work.push(hc.stay_edge.target_block as usize);
                    if let Some(irq) = &hc.irq {
                        work.push(irq.resume_edge.target_block as usize);
                    }
                }
                OwnedTermCert::Ret(_)
                | OwnedTermCert::Iretq(_)
                | OwnedTermCert::Ud2Unreachable(_) => {}
            }
        }
        Some(needed)
    }
}
