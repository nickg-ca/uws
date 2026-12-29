//! Callee argument/region usage analysis, pointer classification, and `Call` terminator builder.

use super::cert_emit::decode_at_rip;
use super::inst_hint::alloc_override_buf;
use super::join::embed_nodes_into_dag;
use super::state::{for_each_constraint_root, for_each_sym_node_child};
use super::{
    BlockSlot, BundleBuilder, DiamondPatch, OwnedAltCallRet, OwnedCallCert, OwnedCallReleaseCert,
    OwnedTermCert, RegionRefinement, RetSite, apply_diamond_patch,
    apply_diamond_patch_secrecy_edges,
};
use std::collections::{HashMap, HashSet};
use uws_ct_dag::dag::{
    ProofCtx, REG_R8, REG_R9, REG_RAX, REG_RBP, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP,
    SymDag, abs_word_from_node, raw_word_node_w64, read_reg_local, wipe_subrange_local,
    write_reg_local,
};
use uws_ct_dag::loops::BlockEntrySnap;
use uws_x86_ct::isa::model::{
    AluOp, MemAddr, MulForm, Operand, PortOperand, RegOrMem, ShiftCount, Width, X86Inst,
    cpuid_leaf_uses_ecx,
};
use uws_x86_ct::symbolic::cert::CalleeMemTransfer;
use uws_x86_ct::symbolic::cert::{PubMemRange, ReleaseWitness};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlag, AbsFlagPub, Constraint, FlagId, FreshVarDecl, MemRegionSpec,
    ProofRule, RegionDefault, RegionKind, RegionValInv, SymFlags, SymNode, TrackedMemByte,
    VerifiedStep, map_constraint_exec, region_is_writable_exec, region_uses_overrides_exec,
};
use uws_x86_ct::symbolic::step::{PubOpHint, SymCoreState, write_mem_abs_exec};

/// Returns a proven constant lower bound `d` in `(min_exclusive, max_exclusive)` for
/// a dynamic sub-region offset `o_dyn` (typically `index + d`) so adjacent constant-offset
/// sub-regions can clamp their upper extent without overlapping.
pub(super) fn proven_dyn_off_const_lb(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    o_dyn: u16,
    min_exclusive: u64,
    max_exclusive: u64,
) -> Option<u64> {
    let syntactic_d = match dag.as_base_plus_disp(o_dyn).1 {
        d if d > 0 && d < (1u64 << 32) => Some(d),
        _ => match dag.nodes.get(o_dyn as usize).copied() {
            Some(SymNode::AddrVal {
                disp,
                mask: u64::MAX,
                ..
            }) if disp > 0 && disp < (1u64 << 32) => Some(disp),
            _ => None,
        },
    };
    if let Some(d) = syntactic_d {
        if d > min_exclusive && d < max_exclusive {
            let lb_n = dag.const_u64(d);
            if ctx.prove_ule(dag, lb_n, o_dyn).is_some() {
                return Some(d);
            }
        }
    }
    if let Some(lb) = ctx.proven_const_lb_of(dag, o_dyn) {
        if lb > min_exclusive && lb < max_exclusive {
            let lb_n = dag.const_u64(lb);
            if ctx.prove_ule(dag, lb_n, o_dyn).is_some() {
                return Some(lb);
            }
        }
    }
    None
}

#[derive(Clone, Debug)]
pub struct PtrArgInfo {
    pub hr: u8,
    pub const_off: Option<u32>,
    pub dyn_off: Option<u16>,
    pub ptr_caller_node: u16,
}

/// Strips up to 4 constant-displacement additions (`AddrVal` or `AluOp::Add`)
/// from a dynamic offset expression `cur`, returning `(base_expr, total_disp)`.
fn decompose_dyn_plus_const(dag: &SymDag, mut cur: u16) -> (u16, u64) {
    let mut total_disp = 0u64;
    for _ in 0..4 {
        match dag.nodes.get(cur as usize).copied() {
            Some(SymNode::AddrVal {
                base: Some(b),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) if disp < (1u64 << 32) => {
                total_disp = total_disp.wrapping_add(disp);
                cur = b;
            }
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            }) => {
                if let Some(c) = dag.const_of(b).filter(|&c| c < (1u64 << 32)) {
                    total_disp = total_disp.wrapping_add(c);
                    cur = a;
                } else if let Some(c) = dag.const_of(a).filter(|&c| c < (1u64 << 32)) {
                    total_disp = total_disp.wrapping_add(c);
                    cur = b;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    (cur, total_disp)
}

/// If `lo_dyn` and `hi_dyn` share the same dynamic base expression (`base + off_lo` vs
/// `base + off_hi` with `0 < off_hi - off_lo < 2^32`) and `NoOverflowAdd(lo_dyn, gap)` +
/// `Eq(lo_dyn + gap, hi_dyn)` hold, returns `Some(gap)`.
pub fn same_base_dyn_const_gap(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    lo_dyn: u16,
    hi_dyn: u16,
) -> Option<u64> {
    let (base_lo, off_lo) = decompose_dyn_plus_const(dag, lo_dyn);
    let (base_hi, off_hi) = decompose_dyn_plus_const(dag, hi_dyn);
    if off_hi <= off_lo || off_hi - off_lo >= (1u64 << 32) {
        return None;
    }
    let gap = off_hi - off_lo;
    let (s0, n0) = (ctx.steps.len(), dag.nodes.len());
    let same_base = base_lo == base_hi || ctx.prove_eq(dag, base_lo, base_hi).is_some();
    if same_base {
        let gap_n = dag.const_u64(gap);
        let sum_n = dag.alu_val(Width::W64, AluOp::Add, lo_dyn, gap_n);
        if ctx.prove_no_overflow_add(dag, lo_dyn, gap_n).is_some()
            && ctx.prove_eq(dag, sum_n, hi_dyn).is_some()
        {
            return Some(gap);
        }
    }
    ctx.rollback_to(dag, s0, n0);
    None
}

/// Returns whether two sibling pointer arguments into the same `BufferRw`/`StackFrame`
/// caller region (`reg_len_node`) — where at least one has a dynamic offset — can be
/// proved non-overlapping by clamping the lower interval's upper bound against the upper
/// interval's constant offset, proven constant lower bound, or positive same-base offset gap.
pub fn dyn_rw_pair_provably_separated(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    reg_len_node: u16,
    const_a: Option<u32>,
    dyn_a: Option<u16>,
    const_b: Option<u32>,
    dyn_b: Option<u16>,
) -> bool {
    if let (None, Some(da), None, Some(db)) = (const_a, dyn_a, const_b, dyn_b) {
        if same_base_dyn_const_gap(dag, ctx, da, db).is_some()
            || same_base_dyn_const_gap(dag, ctx, db, da).is_some()
        {
            return true;
        }
        if da != db {
            let (s0, n0) = (ctx.steps.len(), dag.nodes.len());
            if ctx.prove_ult_depth(dag, da, db, 3).is_some()
                || ctx.prove_ult_depth(dag, db, da, 3).is_some()
            {
                return true;
            }
            ctx.rollback_to(dag, s0, n0);
        }
        return false;
    }
    let (c_off, d_off) = match (const_a, dyn_a, const_b, dyn_b) {
        (Some(c), None, None, Some(d)) | (None, Some(d), Some(c), None) => (c as u64, d),
        _ => return false,
    };
    if c_off > 0 {
        let (s0, n0) = (ctx.steps.len(), dag.nodes.len());
        let c_n = dag.const_u64(c_off);
        let c_in_reg = dag.const_of(reg_len_node).map_or_else(
            || ctx.prove_ule_depth(dag, c_n, reg_len_node, 2).is_some(),
            |rl| c_off <= rl,
        );
        if c_in_reg && ctx.prove_ule_depth(dag, d_off, c_n, 3).is_some() {
            return true;
        }
        ctx.rollback_to(dag, s0, n0);
    }
    if let Some(rl) = dag.const_of(reg_len_node) {
        let (s1, n1) = (ctx.steps.len(), dag.nodes.len());
        if proven_dyn_off_const_lb(dag, ctx, d_off, c_off, rl).is_some() {
            return true;
        }
        ctx.rollback_to(dag, s1, n1);
    }
    false
}

/// Clamps the upper offset limit `limit_n` of a dynamic sub-region (`dyn_off` inside `h_reg`)
/// against any sibling constant-offset sub-region `o_off` in the same `hr` for which
/// `dyn_off <= o_off` (and `o_off <= h_reg.len_node`), ensuring pairwise disjointness.
pub fn clamp_dyn_sub_region_limit(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    h_reg: MemRegionSpec,
    hr: u8,
    pi: usize,
    ptr_infos: &[PtrArgInfo],
    dyn_off: u16,
    limit_n: u16,
) -> u16 {
    if !region_uses_overrides_exec(h_reg.kind) {
        return limit_n;
    }
    let mut best_const_lim: Option<u64> = dag.const_of(limit_n);
    let mut clamped_const_lim: Option<u64> = None;
    for (pj, other) in ptr_infos.iter().enumerate() {
        if pj != pi && other.hr == hr {
            if let Some(o_off) = other.const_off {
                let o_u64 = o_off as u64;
                if o_u64 > 0 && best_const_lim.is_none_or(|cur| o_u64 < cur) {
                    let (s_cl, n_cl) = (ctx.steps.len(), dag.nodes.len());
                    let o_n = dag.const_u64(o_u64);
                    let o_in_reg = best_const_lim.is_some()
                        || ctx.prove_ule_depth(dag, o_n, h_reg.len_node, 2).is_some();
                    if o_in_reg && ctx.prove_ule_depth(dag, dyn_off, o_n, 3).is_some() {
                        best_const_lim = Some(o_u64);
                        clamped_const_lim = Some(o_u64);
                    } else {
                        ctx.rollback_to(dag, s_cl, n_cl);
                    }
                }
            }
        }
    }
    // Also clamp against an ordered dynamic sibling (`dyn_off < o_dyn <= cur_lim`) in the
    // same region (e.g. `&hs_stream[cert_start..cert_end]` vs `&hs_stream[m_off + 4..]`
    // where `cert_start <= cert_end <= m_off < m_off + 4`), keeping both `BufferRw` regions
    // provably `Disjoint` even when a higher constant sibling also exists.
    let mut cur_lim = if let Some(c_lim) = clamped_const_lim {
        dag.const_u64(c_lim)
    } else {
        limit_n
    };
    for (pj, other) in ptr_infos.iter().enumerate() {
        if pj != pi && other.hr == hr && other.const_off.is_none() {
            if let Some(o_dyn) = other.dyn_off {
                if o_dyn != dyn_off && o_dyn != cur_lim {
                    let (s_cl, n_cl) = (ctx.steps.len(), dag.nodes.len());
                    if ctx.prove_ult_depth(dag, dyn_off, o_dyn, 3).is_some()
                        && ctx.prove_ule_depth(dag, o_dyn, cur_lim, 3).is_some()
                    {
                        cur_lim = o_dyn;
                    } else {
                        ctx.rollback_to(dag, s_cl, n_cl);
                    }
                }
            }
        }
    }
    cur_lim
}

/// For a dynamic sub-slice offset `dyn_off` of strided struct-array form
/// `MulLo(_, W64, idx, Const(stride)) + d` (`stride >= 256`, `d < 2^32`) inside a fixed-size
/// caller region (`limit_const`), returns a tight constant sub-slice length (`stride` when the
/// element fits, else `limit_const - (max_idx * stride + d)`), optionally clamped by `tight_len`.
pub fn strided_dyn_const_sub_len(
    dag: &SymDag,
    ctx: &ProofCtx,
    dyn_off: u16,
    limit_const: u64,
    tight_len: Option<u64>,
) -> Option<u64> {
    let mut cur = dyn_off;
    let mut d = 0u64;
    for _ in 0..4 {
        match dag.nodes.get(cur as usize).copied()? {
            SymNode::AddrVal {
                base: Some(n),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            } => {
                d = d.wrapping_add(disp);
                cur = n;
            }
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: p,
                b: q,
                cf_in: AbsFlagPub::Const(false),
            } => match (dag.const_of(p), dag.const_of(q)) {
                (None, Some(c)) => {
                    d = d.wrapping_add(c);
                    cur = p;
                }
                (Some(c), None) => {
                    d = d.wrapping_add(c);
                    cur = q;
                }
                _ => return None,
            },
            _ => break,
        }
    }
    if d >= (1u64 << 32) {
        return None;
    }
    let (idx, stride) = match dag.nodes.get(cur as usize).copied()? {
        SymNode::MulLo {
            w: Width::W64,
            a: ma,
            b: mb,
            ..
        } => match (dag.const_of(ma), dag.const_of(mb)) {
            (None, Some(c)) if c >= 256 && c < (1u64 << 32) => (ma, c),
            (Some(c), None) if c >= 256 && c < (1u64 << 32) => (mb, c),
            _ => return None,
        },
        _ => return None,
    };
    let max_idx = ctx.tight_const_max_of(dag, idx)?;
    let max_off = max_idx.checked_mul(stride)?.checked_add(d)?;
    if max_off >= limit_const {
        return None;
    }
    let rem_const = limit_const - max_off;
    let upper_const_len = rem_const.min(stride);
    let sub_len = match tight_len {
        Some(t) if t > 0 => t.min(upper_const_len),
        _ => upper_const_len,
    };
    if sub_len > 0 { Some(sub_len) } else { None }
}

pub fn classify_caller_ptr(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    n: u16,
) -> Option<(u8, Option<u32>, Option<u16>)> {
    let mut probe_dag = dag.clone();
    let mut probe_ctx = ctx.clone();
    let mut visited: Vec<u16> = Vec::new();
    let res =
        classify_caller_ptr_depth(&mut probe_dag, &mut probe_ctx, regions, n, 4, &mut visited)?;
    *dag = probe_dag;
    *ctx = probe_ctx;
    Some(res)
}

/// Returns whether a constant-base caller region referenced by a callee pointer argument should be
/// promoted into `static_const_regions` (e.g. structs carrying `RegionValInv`s or small concrete
/// override headers) rather than bound as a generic `BufferRw` sub-slice. Dynamic interior slices
/// (`dyn_off.is_some()`, such as `&mut LIVE_NET.tls[i]`) must stay generic `BufferRw` sub-regions.
pub fn should_pull_ptr_region_into_static(
    const_off: Option<u32>,
    dyn_off: Option<u16>,
    hr: u8,
    region_invs: &[RegionValInv],
    reg_const_len: Option<u64>,
    has_ovs: bool,
) -> bool {
    if dyn_off.is_some() {
        return false;
    }
    let c_off = const_off.unwrap_or(0);
    let has_inv = region_invs
        .iter()
        .any(|inv| inv.region_idx == hr && inv.end_off > c_off);
    let is_small_with_ovs = reg_const_len.is_some_and(|cl| cl <= 512) && has_ovs;
    has_inv || is_small_with_ovs
}

/// Collects candidate constant upper bounds `<= 65536` (sorted ascending as `(ub, prove_depth)`)
/// for a scalar callee argument `ca_n`, including Sub-cancellation ceilings `c` from existing
/// `Sub(Const(c), x)` nodes when `ca_n` is an additive expression `x + y` whose compositional
/// `tight_const_max_of` over-approximates `max(x) + max(y)`.
pub fn collect_callee_scalar_ub_cands(
    caller_dag: &SymDag,
    caller_ctx: &ProofCtx,
    ca_n: u16,
    tightest_reg_ub: Option<u64>,
) -> Vec<(u64, u8)> {
    let mut cands: Vec<(u64, u8)> = Vec::new();
    let mut push_cand = |ub: u64, d: u8| {
        if ub > 65536 || tightest_reg_ub.is_some_and(|r| ub >= r) {
            return;
        }
        if let Some(entry) = cands.iter_mut().find(|(prev, _)| *prev == ub) {
            entry.1 = entry.1.max(d);
        } else {
            cands.push((ub, d));
        }
    };

    let add_pair = match caller_dag.nodes.get(ca_n as usize).copied() {
        Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: sx,
            b: sy,
            cf_in: AbsFlagPub::Const(false),
        })
        | Some(SymNode::AddrVal {
            base: Some(sx),
            index: Some(sy),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }) => Some((sx, sy)),
        _ => None,
    };
    if let Some((sx, sy)) = add_pair {
        for &nd in &caller_dag.nodes {
            if let SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: sub_a,
                b: sub_b,
                cf_in: AbsFlagPub::Const(false),
            } = nd
            {
                if sub_b == sx || sub_b == sy {
                    if let Some(c) = caller_dag.const_of(sub_a) {
                        push_cand(c, 3);
                    }
                }
            }
        }
    }

    if let Some(exact_ub) = caller_ctx.tight_const_max_of(caller_dag, ca_n) {
        push_cand(exact_ub, 2);
    }

    cands.sort_unstable_by_key(|&(ub, _)| ub);
    cands
}

/// Select a source/operand register holding a small zero-extended `Secret` byte/word for
/// single-trace M2 promotion before `inst` consumes it (including `Lea` base/index registers).
pub fn single_trace_zext_cand_reg(
    inst: X86Inst,
    mut is_zext_small: impl FnMut(u8) -> bool,
) -> Option<u8> {
    match inst {
        X86Inst::Mov {
            src_op: Operand::Reg(r),
            ..
        } => Some(r),
        X86Inst::Movzx {
            src: RegOrMem::Reg(r),
            ..
        }
        | X86Inst::Movsx {
            src: RegOrMem::Reg(r),
            ..
        }
        | X86Inst::Shift {
            dst: RegOrMem::Reg(r),
            ..
        }
        | X86Inst::AluUnary {
            dst: RegOrMem::Reg(r),
            ..
        }
        | X86Inst::Bswap { reg: r, .. } => Some(r),
        X86Inst::AluBin {
            dst: RegOrMem::Reg(r1),
            src_op: Operand::Reg(r2),
            ..
        } => {
            if is_zext_small(r1) {
                Some(r1)
            } else {
                Some(r2)
            }
        }
        X86Inst::AluBin {
            dst: RegOrMem::Reg(r1),
            ..
        } => Some(r1),
        X86Inst::Lea { addr, .. } => {
            if let Some(b) = addr.base {
                if is_zext_small(b) {
                    return Some(b);
                }
            }
            if let Some((ix, _)) = addr.index {
                if is_zext_small(ix) {
                    return Some(ix);
                }
            }
            None
        }
        _ => None,
    }
}

/// Select a 32/64-bit `Secret` (non-`Param`, non-small-zext) operand register of a `Sub`
/// instruction whose flags feed a `Jcc` (LLVM's `off <= len; len - off` bounds-check lowering)
/// for M2 single-trace promotion.
pub fn single_trace_sub_jcc_cand_reg(
    inst: X86Inst,
    followed_by_jcc: bool,
    mut reg_has_secret: impl FnMut(u8, Width) -> bool,
    mut reg_has_param: impl FnMut(u8, Width) -> bool,
    mut is_zext_small: impl FnMut(u8) -> bool,
) -> Option<(u8, Width)> {
    if !followed_by_jcc {
        return None;
    }
    match inst {
        X86Inst::AluBin {
            bin_op: AluOp::Sub,
            width,
            dst: RegOrMem::Reg(r1),
            src_op: Operand::Reg(r2),
            ..
        } if matches!(width, Width::W64 | Width::W32) => {
            let s1 = reg_has_secret(r1, width);
            let s2 = reg_has_secret(r2, width);
            if s1 ^ s2 {
                let r = if s1 { r1 } else { r2 };
                if !reg_has_param(r, width) && !is_zext_small(r) {
                    return Some((r, width));
                }
            }
            None
        }
        X86Inst::AluBin {
            bin_op: AluOp::Sub,
            width,
            dst: RegOrMem::Reg(r1),
            src_op: Operand::Imm(_),
            ..
        } if matches!(width, Width::W64 | Width::W32) => {
            if reg_has_secret(r1, width) && !reg_has_param(r1, width) && !is_zext_small(r1) {
                Some((r1, width))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn try_prove_dyn_off_with_eq_peers(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    term: u16,
    disp: u64,
    r_len: u16,
) -> Option<u16> {
    let mut cands = vec![term];
    for peer in ctx.eq_neighbors(term).into_iter().take(4) {
        if !cands.contains(&peer) {
            cands.push(peer);
        }
    }
    for &c in &cands {
        let off = if disp == 0 {
            c
        } else {
            dag.addr_offset(c, disp)
        };
        if ctx.prove_ule(dag, off, r_len).is_some() {
            return Some(off);
        }
        if disp != 0 {
            let d_c = dag.const_u64(disp);
            let add_off = dag.alu_val(Width::W64, AluOp::Add, c, d_c);
            if ctx.prove_ule(dag, add_off, r_len).is_some() {
                return Some(add_off);
            }
        }
    }
    None
}

fn try_nested_subslice_offset(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    r_base: u16,
    r_len: u16,
    nested: u16,
    other: u16,
    extra_disp: u64,
) -> Option<u16> {
    let (nested_base, nested_d) = dag.as_base_plus_disp(nested);
    let (inner_other, raw_inner_d) = match dag.nodes[nested_base as usize] {
        SymNode::AddrVal {
            base: Some(ab0),
            index: Some(ix0),
            scale: 1,
            disp: d0,
            mask: u64::MAX,
        } => {
            let (ab_b, ab_d) = dag.as_base_plus_disp(ab0);
            let (ix_b, ix_d) = dag.as_base_plus_disp(ix0);
            if ab_b == r_base {
                (ix0, ab_d.wrapping_add(d0))
            } else if ix_b == r_base {
                (ab0, ix_d.wrapping_add(d0))
            } else {
                return None;
            }
        }
        SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: ax0,
            b: ay0,
            cf_in: AbsFlagPub::Const(false),
        } => {
            let (ax_b, ax_d) = dag.as_base_plus_disp(ax0);
            let (ay_b, ay_d) = dag.as_base_plus_disp(ay0);
            if ax_b == r_base {
                (ay0, ax_d)
            } else if ay_b == r_base {
                (ax0, ay_d)
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let inner_d = raw_inner_d.wrapping_add(nested_d);
    let (o_b, o_d) = dag.as_base_plus_disp(other);
    let tail_d = o_d.wrapping_add(extra_disp);
    let d_tot = inner_d.wrapping_add(tail_d);
    let mut inner_cands = vec![inner_other];
    for peer in ctx.eq_neighbors(inner_other).into_iter().take(4) {
        if !inner_cands.contains(&peer) {
            inner_cands.push(peer);
        }
    }
    let mut o_cands = vec![o_b];
    for peer in ctx.eq_neighbors(o_b).into_iter().take(4) {
        if !o_cands.contains(&peer) {
            o_cands.push(peer);
        }
    }
    for &io in &inner_cands {
        for &oc in &o_cands {
            for use_add in [false, true] {
                if use_add && d_tot != 0 {
                    continue;
                }
                for (idx, (p1, p2)) in [(io, oc), (oc, io)].into_iter().enumerate() {
                    if idx == 1 && io == oc {
                        continue;
                    }
                    let off = if use_add {
                        dag.alu_val(Width::W64, AluOp::Add, p1, p2)
                    } else {
                        dag.addr_val(Some(p1), Some(p2), 1, d_tot, u64::MAX)
                    };
                    if ctx.prove_ule(dag, off, r_len).is_some() {
                        return Some(off);
                    }
                }
            }
        }
    }
    if inner_d < 65536 && tail_d < 65536 && (inner_d > 0 || tail_d > 0) {
        let lhs_o = if inner_d == 0 {
            inner_other
        } else {
            dag.addr_offset(inner_other, inner_d)
        };
        let rhs_o = if tail_d == 0 {
            o_b
        } else {
            dag.addr_offset(o_b, tail_d)
        };
        let split_off = dag.alu_val(Width::W64, AluOp::Add, lhs_o, rhs_o);
        if ctx.prove_ule(dag, split_off, r_len).is_some() {
            return Some(split_off);
        }
    }
    None
}

fn try_const_region_pair_offset(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    rb: u64,
    rl: u64,
    r_len: u16,
    x: u16,
    y: u16,
    total_disp: u64,
) -> Option<u16> {
    if total_disp < rb || (total_disp - rb) >= rl {
        return None;
    }
    let base_off = total_disp - rb;
    let off = dag.addr_val(Some(x), Some(y), 1, base_off, u64::MAX);
    if ctx.prove_ule(dag, off, r_len).is_some() {
        return Some(off);
    }
    if base_off >= 2 {
        let s1 = dag.addr_offset(x, 1);
        let s2 = dag.addr_offset(y, 1);
        let split_sum = dag.alu_val(Width::W64, AluOp::Add, s1, s2);
        let split_off = if base_off == 2 {
            split_sum
        } else {
            dag.addr_offset(split_sum, base_off - 2)
        };
        if ctx.prove_ule(dag, split_off, r_len).is_some() {
            return Some(split_off);
        }
    }
    if base_off >= 1 {
        for (p, q) in [(x, y), (y, x)] {
            let sp = dag.addr_offset(p, 1);
            let sum1 = dag.alu_val(Width::W64, AluOp::Add, sp, q);
            let off1 = if base_off == 1 {
                sum1
            } else {
                dag.addr_offset(sum1, base_off - 1)
            };
            if ctx.prove_ule(dag, off1, r_len).is_some() {
                return Some(off1);
            }
        }
    }
    None
}

fn classify_caller_ptr_depth(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    regions: &[MemRegionSpec],
    n: u16,
    depth: u8,
    visited: &mut Vec<u16>,
) -> Option<(u8, Option<u32>, Option<u16>)> {
    let (canon, _) = ctx.normalize_node(dag, n);
    if visited.contains(&canon) {
        return None;
    }
    visited.push(canon);
    let (base, outer_disp) = dag.as_base_plus_disp(canon);
    for (i, r) in regions.iter().enumerate() {
        if matches!(
            r.kind,
            RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
        ) {
            continue;
        }
        if let (Some(cn), Some(rb), Some(rl)) = (
            dag.const_of(canon),
            dag.const_of(r.base_node),
            dag.const_of(r.len_node),
        ) {
            if cn >= rb && (cn - rb) < rl && (cn - rb) <= (u32::MAX as u64) {
                return Some((i as u8, Some((cn - rb) as u32), None));
            }
        }
        if base == r.base_node {
            if outer_disp <= (u32::MAX as u64) {
                return Some((i as u8, Some(outer_disp as u32), None));
            }
        }
        // Check `AluVal(Add, r.base_node, dyn_off)`, `AddrVal(Some(r.base_node), Some(dyn_off), 1, 0)`,
        // or constant-base interior `base + outer_disp` (`rb <= outer_disp < rb + rl`)!
        let const_region = dag.const_of(r.base_node).zip(dag.const_of(r.len_node));
        if let Some((rb, rl)) = const_region {
            if outer_disp >= rb && (outer_disp - rb) < rl {
                let base_off = outer_disp - rb;
                let off = if base_off == 0 {
                    base
                } else {
                    dag.addr_offset(base, base_off)
                };
                if ctx.prove_ule(dag, off, r.len_node).is_some() {
                    return Some((i as u8, None, Some(off)));
                }
            }
        }
        match dag.nodes[base as usize] {
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            } => {
                if a == r.base_node || b == r.base_node {
                    let dyn_term = if a == r.base_node { b } else { a };
                    if let Some(c) = dag.const_of(dyn_term) {
                        let tot = c.wrapping_add(outer_disp);
                        if tot <= (u32::MAX as u64) {
                            return Some((i as u8, Some(tot as u32), None));
                        }
                    }
                    if let Some(off) =
                        try_prove_dyn_off_with_eq_peers(dag, ctx, dyn_term, outer_disp, r.len_node)
                    {
                        return Some((i as u8, None, Some(off)));
                    }
                } else if let Some((rb, rl)) = const_region {
                    for (c_side, dyn_side) in [(a, b), (b, a)] {
                        if let Some(d) = dag.const_of(c_side) {
                            let d_tot = d.wrapping_add(outer_disp);
                            if d_tot >= rb && (d_tot - rb) < rl {
                                let base_off = d_tot - rb;
                                let off = if base_off == 0 {
                                    dyn_side
                                } else {
                                    dag.addr_offset(dyn_side, base_off)
                                };
                                if ctx.prove_ule(dag, off, r.len_node).is_some() {
                                    return Some((i as u8, None, Some(off)));
                                }
                            }
                        }
                    }
                    if dag.const_of(a).is_none() && dag.const_of(b).is_none() {
                        let (ba, da) = dag.as_base_plus_disp(a);
                        let (bb, db) = dag.as_base_plus_disp(b);
                        let d_tot = da.wrapping_add(db).wrapping_add(outer_disp);
                        if let Some(off) = try_const_region_pair_offset(
                            dag, ctx, rb, rl, r.len_node, ba, bb, d_tot,
                        ) {
                            return Some((i as u8, None, Some(off)));
                        }
                    }
                } else {
                    // Check `Add(AddrVal(r.base_node, d0), dyn_side)` or `Add(AddrVal(r.base_node, ix, 1, d0), Const(d1))`!
                    for (s1, s2) in [(a, b), (b, a)] {
                        let (b1, d1) = dag.as_base_plus_disp(s1);
                        if b1 == r.base_node {
                            let d_tot = d1.wrapping_add(outer_disp);
                            if let Some(c2) = dag.const_of(s2) {
                                let tot = d_tot.wrapping_add(c2);
                                if tot <= (u32::MAX as u64) {
                                    return Some((i as u8, Some(tot as u32), None));
                                }
                            }
                            let off = if d_tot == 0 {
                                s2
                            } else {
                                dag.addr_offset(s2, d_tot)
                            };
                            if ctx.prove_ule(dag, off, r.len_node).is_some() {
                                return Some((i as u8, None, Some(off)));
                            }
                        }
                        if let Some(c2) = dag.const_of(s2) {
                            if let SymNode::AddrVal {
                                base: Some(ab),
                                index: Some(ix),
                                scale: 1,
                                disp: d0,
                                mask: u64::MAX,
                            } = dag.nodes[s1 as usize]
                            {
                                let (ab_base, ab_d) = dag.as_base_plus_disp(ab);
                                if ab_base == r.base_node {
                                    let d_tot = ab_d
                                        .wrapping_add(d0)
                                        .wrapping_add(c2)
                                        .wrapping_add(outer_disp);
                                    let off = if d_tot == 0 {
                                        ix
                                    } else {
                                        dag.addr_offset(ix, d_tot)
                                    };
                                    if ctx.prove_ule(dag, off, r.len_node).is_some() {
                                        return Some((i as u8, None, Some(off)));
                                    }
                                }
                                let (ix_base, ix_d) = dag.as_base_plus_disp(ix);
                                if ix_base == r.base_node {
                                    let d_tot = ix_d
                                        .wrapping_add(d0)
                                        .wrapping_add(c2)
                                        .wrapping_add(outer_disp);
                                    let off = if d_tot == 0 {
                                        ab
                                    } else {
                                        dag.addr_offset(ab, d_tot)
                                    };
                                    if ctx.prove_ule(dag, off, r.len_node).is_some() {
                                        return Some((i as u8, None, Some(off)));
                                    }
                                }
                            }
                        }
                        if let Some(off) = try_nested_subslice_offset(
                            dag,
                            ctx,
                            r.base_node,
                            r.len_node,
                            s1,
                            s2,
                            outer_disp,
                        ) {
                            return Some((i as u8, None, Some(off)));
                        }
                    }
                }
            }
            SymNode::AddrVal {
                base: Some(ab),
                index: Some(ix),
                scale: 1,
                disp: d_node,
                mask: u64::MAX,
            } => {
                let eff_disp = d_node.wrapping_add(outer_disp);
                let (ab_base, ab_d) = dag.as_base_plus_disp(ab);
                if ab_base == r.base_node {
                    let d_tot = ab_d.wrapping_add(eff_disp);
                    if let Some(off) =
                        try_prove_dyn_off_with_eq_peers(dag, ctx, ix, d_tot, r.len_node)
                    {
                        return Some((i as u8, None, Some(off)));
                    }
                }
                let (ix_base, ix_d) = dag.as_base_plus_disp(ix);
                if ix_base == r.base_node {
                    let d_tot = ix_d.wrapping_add(eff_disp);
                    if let Some(off) =
                        try_prove_dyn_off_with_eq_peers(dag, ctx, ab, d_tot, r.len_node)
                    {
                        return Some((i as u8, None, Some(off)));
                    }
                }
                for (nested, other) in [(ab, ix), (ix, ab)] {
                    if let Some(off) = try_nested_subslice_offset(
                        dag,
                        ctx,
                        r.base_node,
                        r.len_node,
                        nested,
                        other,
                        eff_disp,
                    ) {
                        return Some((i as u8, None, Some(off)));
                    }
                }
                if let Some((rb, rl)) = const_region {
                    let (ab_b, ab_d) = dag.as_base_plus_disp(ab);
                    let (ix_b, ix_d) = dag.as_base_plus_disp(ix);
                    let d_tot = ab_d.wrapping_add(ix_d).wrapping_add(eff_disp);
                    if let Some(off) = try_const_region_pair_offset(
                        dag, ctx, rb, rl, r.len_node, ab_b, ix_b, d_tot,
                    ) {
                        return Some((i as u8, None, Some(off)));
                    }
                }
            }
            _ => {}
        }
    }
    if depth > 0 {
        if let SymNode::Ite { t_val, f_val, .. } = dag.nodes[base as usize] {
            if outer_disp < (1u64 << 32) {
                let mut vt = visited.clone();
                let mut vf = visited.clone();
                if let (Some((hr_t, Some(ot), None)), Some((hr_f, Some(of), None))) = (
                    classify_caller_ptr_depth(dag, ctx, regions, t_val, depth - 1, &mut vt),
                    classify_caller_ptr_depth(dag, ctx, regions, f_val, depth - 1, &mut vf),
                ) {
                    if hr_t == hr_f {
                        let r = regions[hr_t as usize];
                        if !matches!(
                            r.kind,
                            RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
                        ) {
                            let ot_tot = (ot as u64).wrapping_add(outer_disp);
                            let of_tot = (of as u64).wrapping_add(outer_disp);
                            if ot_tot == of_tot && ot_tot <= (u32::MAX as u64) {
                                return Some((hr_t, Some(ot_tot as u32), None));
                            }
                            if ot_tot < (1u64 << 32) && of_tot < (1u64 << 32) {
                                let lo = ot_tot.min(of_tot);
                                let hi = ot_tot.max(of_tot);
                                let sub_off =
                                    dag.alu_val(Width::W64, AluOp::Sub, canon, r.base_node);
                                let hi_n = dag.const_u64(hi);
                                let _ = ctx.prove_ule_depth(dag, sub_off, hi_n, 4);
                                if lo > 0 {
                                    let lo_n = dag.const_u64(lo);
                                    let _ = ctx.prove_ule_depth(dag, lo_n, sub_off, 4);
                                }
                                if ctx.prove_ule_depth(dag, sub_off, r.len_node, 4).is_some() {
                                    return Some((hr_t, None, Some(sub_off)));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if canon != n {
        let raw_pair = match dag.nodes[n as usize] {
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            } => Some((a, b, 0u64)),
            SymNode::AddrVal {
                base: Some(a),
                index: Some(b),
                scale: 1,
                disp,
                mask: u64::MAX,
            } => Some((a, b, disp)),
            _ => None,
        };
        if let Some((a, b, raw_disp)) = raw_pair {
            for (i, r) in regions.iter().enumerate() {
                if matches!(
                    r.kind,
                    RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
                ) {
                    continue;
                }
                if raw_disp == 0 && (a == r.base_node || b == r.base_node) {
                    let other = if a == r.base_node { b } else { a };
                    if let Some(c) = dag.const_of(other) {
                        if c <= (u32::MAX as u64) {
                            return Some((i as u8, Some(c as u32), None));
                        }
                    }
                    if let Some(off) =
                        try_prove_dyn_off_with_eq_peers(dag, ctx, other, 0, r.len_node)
                    {
                        return Some((i as u8, None, Some(off)));
                    }
                }
                for (nested, other) in [(a, b), (b, a)] {
                    if let Some(off) = try_nested_subslice_offset(
                        dag,
                        ctx,
                        r.base_node,
                        r.len_node,
                        nested,
                        other,
                        raw_disp,
                    ) {
                        return Some((i as u8, None, Some(off)));
                    }
                }
            }
        }
    }
    // Non-pointer small scalars (lengths/counts/ports known `<= 65536`) cannot be symbolic
    // interior pointers into any buffer region; skip the expensive `Ule` + recursive fallback.
    if dag.const_of(canon).is_some()
        || ctx
            .tight_const_max_of(dag, canon)
            .is_some_and(|m| m <= 65536)
    {
        return None;
    }
    let canon_max = ctx.tight_const_max_of(dag, canon);
    // Fallback for existential sub-slice pointers returned from 2-exit parsers (e.g. `Ipv4Packet::parse`):
    // check both direct `r.base_node <= canon` and displaced sub-slice `r.base_node + d <= canon`
    // (including `StackFrame` buffers like `rx_buf` on `http_plain_exchange`'s stack).
    let try_parent_cand = |dag: &mut SymDag,
                           ctx: &mut ProofCtx,
                           visited: &mut Vec<u16>,
                           parent_ptr: u16,
                           require_parent_rem: bool|
     -> Option<(u8, Option<u32>, Option<u16>)> {
        let (hr, p_co, p_do) =
            classify_caller_ptr_depth(dag, ctx, regions, parent_ptr, depth - 1, visited)?;
        let r = regions[hr as usize];
        if matches!(
            r.kind,
            RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
        ) {
            return None;
        }
        let rel_off = dag.alu_val(Width::W64, AluOp::Sub, canon, parent_ptr);
        let total_cands: Vec<u16> = match (p_co, p_do) {
            (Some(d), _) if d > 0 => {
                if require_parent_rem {
                    return None;
                }
                let d_n = dag.const_u64(d as u64);
                vec![
                    dag.addr_offset(rel_off, d as u64),
                    dag.alu_val(Width::W64, AluOp::Add, d_n, rel_off),
                ]
            }
            (_, Some(po)) => {
                let has_parent_rem = dag
                    .find(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: r.len_node,
                        b: po,
                        cf_in: AbsFlagPub::Const(false),
                    })
                    .is_some();
                if require_parent_rem && !has_parent_rem {
                    return None;
                }
                let (po_b, po_d) = dag.as_base_plus_disp(po);
                if po_d > 0 {
                    let add_po_rel = dag.alu_val(Width::W64, AluOp::Add, po, rel_off);
                    let av_po_rel = dag.addr_val(Some(po_b), Some(rel_off), 1, po_d, u64::MAX);
                    if has_parent_rem {
                        vec![add_po_rel, av_po_rel]
                    } else {
                        vec![av_po_rel, add_po_rel]
                    }
                } else {
                    vec![dag.alu_val(Width::W64, AluOp::Add, po, rel_off)]
                }
            }
            _ => {
                if require_parent_rem {
                    return None;
                }
                vec![rel_off]
            }
        };
        for total_off in total_cands {
            if ctx.prove_ule(dag, total_off, r.len_node).is_some() {
                return Some((hr, None, Some(total_off)));
            }
        }
        None
    };
    // Priority pass for multi-level nested sub-slices (e.g. `Ethernet -> IPv4 -> ICMP/TCP -> payload`):
    // if `canon` already has an immediate parent `parent_ptr` with `Sub(canon, parent_ptr)` in `dag`
    // whose own dynamic offset `po` has an existing remaining capacity `Sub(r.len_node, po)` in `dag`,
    // prefer `Add(po, Sub(canon, parent_ptr))` before falling back to an outer `Sub(canon, r.base_node)`
    // that drops the intermediate capacity bound.
    let mut existing_parent_cands: Vec<u16> = Vec::new();
    let mut deferred_parent_cands: Vec<u16> = Vec::new();
    if depth > 0 {
        for st in &ctx.steps {
            if let Constraint::Ule { a, b } = st.out {
                if b == canon && a != canon && dag.const_of(a).is_none() {
                    if dag
                        .find(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: canon,
                            b: a,
                            cf_in: AbsFlagPub::Const(false),
                        })
                        .is_some()
                    {
                        if !existing_parent_cands.contains(&a) {
                            existing_parent_cands.push(a);
                        }
                    } else if !deferred_parent_cands.contains(&a) {
                        deferred_parent_cands.push(a);
                    }
                }
            }
        }
        for &parent_ptr in &existing_parent_cands {
            if let Some(res) = try_parent_cand(dag, ctx, visited, parent_ptr, true) {
                return Some(res);
            }
        }
    }
    let mut deferred_sub_bases: Vec<(u8, u16, u16, u64)> = Vec::new();
    let mut deferred_region_bases: Vec<u8> = Vec::new();
    for (i, r) in regions.iter().enumerate() {
        if matches!(
            r.kind,
            RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
        ) {
            continue;
        }
        // Check if `ctx.steps` has `Ule(sub_base, canon)` where `sub_base == r.base_node + d`
        // (either symbolic `AddrVal(r.base_node, d)` or constant `rb + d`).
        let rb_const = dag.const_of(r.base_node);
        if let (Some(rb), Some(cm)) = (rb_const, canon_max) {
            if cm < rb {
                continue;
            }
        }
        let sub_bases: Vec<(u16, u16, u64)> = ctx
            .steps
            .iter()
            .filter_map(|st| {
                if let Constraint::Ule { a, b } = st.out {
                    let extra_disp = if b == canon {
                        Some((canon, 0u64))
                    } else if b == base && outer_disp < (1u64 << 32) {
                        Some((base, outer_disp))
                    } else {
                        None
                    };
                    if let Some((b_root, extra_d)) = extra_disp {
                        let (sb, sd) = dag.as_base_plus_disp(a);
                        if sb == r.base_node && sd > 0 && sd <= (1u64 << 20) {
                            return Some((a, b_root, sd.wrapping_add(extra_d)));
                        }
                        if let (Some(rb), Some(ca)) = (rb_const, dag.const_of(a)) {
                            if ca > rb && (ca - rb) <= (1u64 << 20) {
                                return Some((a, b_root, (ca - rb).wrapping_add(extra_d)));
                            }
                        }
                    }
                }
                None
            })
            .collect();
        for (sub_base, b_root, sd) in sub_bases {
            if dag
                .find(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: b_root,
                    b: sub_base,
                    cf_in: AbsFlagPub::Const(false),
                })
                .is_none()
            {
                deferred_sub_bases.push((i as u8, sub_base, b_root, sd));
                continue;
            }
            let rel_off = dag.alu_val(Width::W64, AluOp::Sub, b_root, sub_base);
            let sd_n = dag.const_u64(sd);
            for total_off in [
                dag.addr_offset(rel_off, sd),
                dag.alu_val(Width::W64, AluOp::Add, sd_n, rel_off),
            ] {
                if ctx.prove_ule_depth(dag, total_off, r.len_node, 2).is_some() {
                    return Some((i as u8, None, Some(total_off)));
                }
            }
        }
        if dag
            .find(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: canon,
                b: r.base_node,
                cf_in: AbsFlagPub::Const(false),
            })
            .is_some()
        {
            if ctx.prove_ule_depth(dag, r.base_node, canon, 2).is_some() {
                let sub_off = dag.alu_val(Width::W64, AluOp::Sub, canon, r.base_node);
                if ctx.prove_ule_depth(dag, sub_off, r.len_node, 2).is_some() {
                    return Some((i as u8, None, Some(sub_off)));
                }
            }
        } else {
            deferred_region_bases.push(i as u8);
        }
    }
    if depth > 0 {
        for parent_ptr in existing_parent_cands {
            if let Some(res) = try_parent_cand(dag, ctx, visited, parent_ptr, false) {
                return Some(res);
            }
        }
    }
    for (hr, sub_base, b_root, sd) in deferred_sub_bases {
        let r = regions[hr as usize];
        let rel_off = dag.alu_val(Width::W64, AluOp::Sub, b_root, sub_base);
        let sd_n = dag.const_u64(sd);
        for total_off in [
            dag.addr_offset(rel_off, sd),
            dag.alu_val(Width::W64, AluOp::Add, sd_n, rel_off),
        ] {
            if ctx.prove_ule_depth(dag, total_off, r.len_node, 2).is_some() {
                return Some((hr, None, Some(total_off)));
            }
        }
    }
    for hr in deferred_region_bases {
        let r = regions[hr as usize];
        if ctx.prove_ule_depth(dag, r.base_node, canon, 2).is_some() {
            let sub_off = dag.alu_val(Width::W64, AluOp::Sub, canon, r.base_node);
            if ctx.prove_ule_depth(dag, sub_off, r.len_node, 2).is_some() {
                return Some((hr, None, Some(sub_off)));
            }
        }
    }
    if depth > 0 {
        for parent_ptr in deferred_parent_cands {
            if let Some(res) = try_parent_cand(dag, ctx, visited, parent_ptr, false) {
                return Some(res);
            }
        }
        // Also handle explicit `parent_ptr + delta` (`AluVal(Add, W64, a, b)` or
        // `AddrVal(Some(a), Some(b), 1, d)`), e.g. advancing an existential IPv4 payload pointer
        // by a dynamic `tcp_hdr_len` before calling `ClientTcpAssembler::ingest`.
        let add_pairs: Vec<(u16, u16, u64)> = match dag.nodes[base as usize] {
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            } => vec![(a, b, outer_disp), (b, a, outer_disp)],
            SymNode::AddrVal {
                base: Some(ab),
                index: Some(ix),
                scale: 1,
                disp: d0,
                mask: u64::MAX,
            } => {
                let d = d0.wrapping_add(outer_disp);
                vec![(ab, ix, d), (ix, ab, d)]
            }
            _ => Vec::new(),
        };
        for (parent_ptr, delta, extra_d) in add_pairs {
            if dag.const_of(parent_ptr).is_some()
                || ctx
                    .tight_const_max_of(dag, parent_ptr)
                    .is_some_and(|m| m <= 65536)
            {
                continue;
            }
            if let Some((hr, p_co, p_do)) =
                classify_caller_ptr_depth(dag, ctx, regions, parent_ptr, depth - 1, visited)
            {
                let r = regions[hr as usize];
                if matches!(
                    r.kind,
                    RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
                ) {
                    continue;
                }
                let step_delta = if extra_d == 0 {
                    delta
                } else {
                    dag.addr_offset(delta, extra_d)
                };
                let total_cands: Vec<u16> = match (p_co, p_do) {
                    (Some(d), _) if d > 0 => {
                        let d_n = dag.const_u64(d as u64);
                        vec![
                            dag.addr_offset(step_delta, d as u64),
                            dag.alu_val(Width::W64, AluOp::Add, d_n, step_delta),
                        ]
                    }
                    (_, Some(po)) => {
                        let (po_b, po_d) = dag.as_base_plus_disp(po);
                        let tot_d = po_d.wrapping_add(extra_d);
                        let mut cs = Vec::with_capacity(3);
                        if tot_d > 0 {
                            cs.push(dag.addr_val(Some(po_b), Some(delta), 1, tot_d, u64::MAX));
                        }
                        cs.push(dag.alu_val(Width::W64, AluOp::Add, po, step_delta));
                        if tot_d == 0 {
                            cs.push(dag.addr_val(Some(po), Some(delta), 1, 0, u64::MAX));
                        }
                        cs
                    }
                    _ => vec![step_delta],
                };
                for total_off in total_cands {
                    if ctx.prove_ule_depth(dag, total_off, r.len_node, 3).is_some() {
                        return Some((hr, None, Some(total_off)));
                    }
                }
            }
        }
    }
    None
}

impl<'a> BundleBuilder<'a> {
    /// Statically scan `target`'s intra-procedural CFG to determine:
    /// - which registers in `0..16` may be read before being overwritten/clobbered on entry, and
    /// - the tight Win64 stack-argument window end `max_stack_arg_end` in `0x20..=0x48`
    ///   (`0x20` when the callee only uses the 32-byte shadow space and reads zero stack args).
    pub fn scan_callee_arg_usage(&mut self, target: u64) -> ([bool; 16], u64) {
        let mut scanning = std::collections::HashSet::new();
        self.scan_callee_arg_usage_rec(target, &mut scanning)
    }
    fn scan_callee_arg_usage_rec(
        &mut self,
        target: u64,
        scanning: &mut std::collections::HashSet<u64>,
    ) -> ([bool; 16], u64) {
        if let Some(&cached) = self.arg_usage_cache.get(&target) {
            return cached;
        }
        if !scanning.insert(target) {
            return ([true; 16], 0x48);
        }

        let mut live_in: u16 = 0;
        let mut max_win: u64 = 0x20;
        // Map `block_rip -> (def_mask, sp_delta, fp_delta)`
        let mut visited: HashMap<u64, (u16, Option<i64>, Option<i64>)> = HashMap::new();
        let mut worklist: Vec<(u64, u16, Option<i64>, Option<i64>)> = Vec::new();
        visited.insert(target, (0u16, Some(0i64), None));
        worklist.push((target, 0u16, Some(0i64), None));

        let enqueue =
            |rip: u64,
             dm: u16,
             sp: Option<i64>,
             fp: Option<i64>,
             visited: &mut HashMap<u64, (u16, Option<i64>, Option<i64>)>,
             worklist: &mut Vec<(u64, u16, Option<i64>, Option<i64>)>| {
                if let Some(&(prev_dm, prev_sp, prev_fp)) = visited.get(&rip) {
                    let next_dm = prev_dm & dm;
                    let next_sp = if prev_sp == sp { prev_sp } else { None };
                    let next_fp = if prev_fp == fp { prev_fp } else { None };
                    if (next_dm, next_sp, next_fp) != (prev_dm, prev_sp, prev_fp) {
                        visited.insert(rip, (next_dm, next_sp, next_fp));
                        worklist.push((rip, next_dm, next_sp, next_fp));
                    }
                } else {
                    visited.insert(rip, (dm, sp, fp));
                    worklist.push((rip, dm, sp, fp));
                }
            };

        let mark_read = |r: u8, dm: u16, live_in: &mut u16| {
            if r < 16 && (dm & (1u16 << r)) == 0 {
                *live_in |= 1u16 << r;
            }
        };
        let mark_read_w = |r: u8, w: Width, has_rex: bool, dm: u16, live_in: &mut u16| {
            let eff = if matches!(w, Width::W8) && !has_rex && (4..=7).contains(&r) {
                r - 4
            } else {
                r
            };
            mark_read(eff, dm, live_in);
        };

        let mark_addr = |addr: MemAddr,
                         is_lea: bool,
                         sp: Option<i64>,
                         fp: Option<i64>,
                         dm: u16,
                         live_in: &mut u16,
                         max_win: &mut u64| {
            if !addr.rip_rel {
                if let Some(b) = addr.base {
                    mark_read(b, dm, live_in);
                }
                if let Some((ix, _)) = addr.index {
                    mark_read(ix, dm, live_in);
                }
                if addr.index.is_none() {
                    let rel_opt = match addr.base {
                        Some(REG_RSP) => match sp {
                            Some(d) => Some(addr.disp.saturating_sub(d).saturating_sub(8)),
                            None => {
                                if !is_lea {
                                    *max_win = (*max_win).max(0xc0);
                                }
                                None
                            }
                        },
                        Some(REG_RBP) => {
                            fp.map(|fd| addr.disp.saturating_sub(fd).saturating_sub(8))
                        }
                        _ => None,
                    };
                    if let Some(rel) = rel_opt {
                        if (0x20..0xc0).contains(&rel) {
                            let end = (((rel as u64) + 15) & !7).min(0xc0);
                            *max_win = (*max_win).max(end);
                        }
                    }
                } else if matches!(addr.base, Some(REG_RSP) | Some(REG_RBP)) && !is_lea {
                    let base_rel = match addr.base {
                        Some(REG_RSP) => sp.map(|d| addr.disp.saturating_sub(d).saturating_sub(8)),
                        Some(REG_RBP) => {
                            fp.map(|fd| addr.disp.saturating_sub(fd).saturating_sub(8))
                        }
                        _ => None,
                    };
                    let is_sp_unknown = addr.base == Some(REG_RSP) && sp.is_none();
                    if is_sp_unknown || base_rel.is_some_and(|r| (0x18..0xc0).contains(&r)) {
                        *max_win = (*max_win).max(0xc0);
                    }
                }
            }
        };

        let mut popped_blocks = 0usize;
        while let Some((start_rip, mut dm, mut sp, mut fp)) = worklist.pop() {
            popped_blocks += 1;
            if popped_blocks > 8192 {
                let res = ([true; 16], 0xc0);
                scanning.remove(&target);
                self.arg_usage_cache.insert(target, res);
                return res;
            }
            let mut cur_rip = start_rip;
            let mut rax_const: Option<i64> = None;
            for _step in 0..4096 {
                if let Some(ref m3) = self.m3 {
                    let rp_mask = m3.rp_regs_mask_at(cur_rip);
                    if rp_mask != 0 {
                        for r in 0..16u8 {
                            if (rp_mask & (1u16 << r)) != 0 {
                                mark_read(r, dm, &mut live_in);
                            }
                        }
                    }
                }
                let Ok((inst, inst_len)) = decode_at_rip(self.code_base, self.code, cur_rip) else {
                    live_in = 0xffff;
                    max_win = 0x48;
                    break;
                };
                let ft = cur_rip.wrapping_add(inst_len as u64);
                match inst {
                    X86Inst::Nop
                    | X86Inst::Lfence
                    | X86Inst::Cld
                    | X86Inst::Std
                    | X86Inst::Cli
                    | X86Inst::Sti => {}
                    X86Inst::Mov {
                        width,
                        has_rex,
                        dst,
                        src_op,
                    } => {
                        match src_op {
                            Operand::Reg(r) => mark_read_w(r, width, has_rex, dm, &mut live_in),
                            Operand::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                            Operand::Imm(_) => {}
                        }
                        if let RegOrMem::Mem(a) = dst {
                            mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win);
                        }
                        if dst == RegOrMem::Reg(REG_RBP)
                            && src_op == Operand::Reg(REG_RSP)
                            && width == Width::W64
                        {
                            fp = sp;
                        } else if dst == RegOrMem::Reg(REG_RSP)
                            && src_op == Operand::Reg(REG_RBP)
                            && width == Width::W64
                        {
                            sp = fp;
                        } else if dst == RegOrMem::Reg(REG_RSP) {
                            sp = None;
                        } else if dst == RegOrMem::Reg(REG_RBP) {
                            fp = None;
                        }
                        if dst == RegOrMem::Reg(REG_RAX) {
                            rax_const = match (width, src_op) {
                                (Width::W32 | Width::W64, Operand::Imm(imm)) => Some(imm as i64),
                                _ => None,
                            };
                        }
                        if let RegOrMem::Reg(r) = dst {
                            if r < 16 && matches!(width, Width::W32 | Width::W64) {
                                dm |= 1u16 << r;
                            }
                        }
                    }
                    X86Inst::Movzx {
                        dst_width,
                        src_width,
                        src_has_rex,
                        dst_reg,
                        src,
                    }
                    | X86Inst::Movsx {
                        dst_width,
                        src_width,
                        src_has_rex,
                        dst_reg,
                        src,
                    } => {
                        match src {
                            RegOrMem::Reg(r) => {
                                mark_read_w(r, src_width, src_has_rex, dm, &mut live_in)
                            }
                            RegOrMem::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                        }
                        if dst_reg == REG_RSP {
                            sp = None;
                        } else if dst_reg == REG_RBP {
                            fp = None;
                        } else if dst_reg == REG_RAX {
                            rax_const = None;
                        }
                        if dst_reg < 16 && matches!(dst_width, Width::W32 | Width::W64) {
                            dm |= 1u16 << dst_reg;
                        }
                    }
                    X86Inst::Cdqe { width } => {
                        mark_read(REG_RAX, dm, &mut live_in);
                        rax_const = None;
                        if matches!(width, Width::W32 | Width::W64) {
                            dm |= 1u16 << REG_RAX;
                        }
                    }
                    X86Inst::Cqo { width } => {
                        mark_read(REG_RAX, dm, &mut live_in);
                        if matches!(width, Width::W32 | Width::W64) {
                            dm |= 1u16 << REG_RDX;
                        }
                    }
                    X86Inst::Lea {
                        width,
                        dst_reg,
                        addr,
                    } => {
                        mark_addr(addr, true, sp, fp, dm, &mut live_in, &mut max_win);
                        if width == Width::W64 && !addr.rip_rel && addr.index.is_none() {
                            if dst_reg == REG_RBP && addr.base == Some(REG_RSP) {
                                fp = sp.map(|d| d - addr.disp);
                            } else if dst_reg == REG_RSP && addr.base == Some(REG_RBP) {
                                sp = fp.map(|fd| fd - addr.disp);
                            } else if dst_reg == REG_RSP && addr.base == Some(REG_RSP) {
                                sp = sp.map(|d| d - addr.disp);
                            } else if dst_reg == REG_RSP {
                                sp = None;
                            } else if dst_reg == REG_RBP {
                                fp = None;
                            }
                        } else if dst_reg == REG_RSP {
                            sp = None;
                        } else if dst_reg == REG_RBP {
                            fp = None;
                        }
                        if dst_reg == REG_RAX {
                            rax_const = None;
                        }
                        if dst_reg < 16 && matches!(width, Width::W32 | Width::W64) {
                            dm |= 1u16 << dst_reg;
                        }
                    }
                    X86Inst::AluBin {
                        bin_op,
                        width,
                        has_rex,
                        dst,
                        src_op,
                    } => {
                        let is_zero_idiom = matches!(bin_op, AluOp::Xor | AluOp::Sub)
                            && matches!(
                                (dst, src_op),
                                (RegOrMem::Reg(r1), Operand::Reg(r2)) if r1 == r2
                            );
                        if !is_zero_idiom {
                            match dst {
                                RegOrMem::Reg(r) => {
                                    mark_read_w(r, width, has_rex, dm, &mut live_in)
                                }
                                RegOrMem::Mem(a) => {
                                    mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                                }
                            }
                            match src_op {
                                Operand::Reg(r) => mark_read_w(r, width, has_rex, dm, &mut live_in),
                                Operand::Mem(a) => {
                                    mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                                }
                                Operand::Imm(_) => {}
                            }
                        }
                        if !matches!(bin_op, AluOp::Cmp | AluOp::Test) {
                            if dst == RegOrMem::Reg(REG_RSP) {
                                if width == Width::W64 && bin_op == AluOp::Sub {
                                    sp = match src_op {
                                        Operand::Imm(imm) => sp.map(|d| d + (imm as i64)),
                                        Operand::Reg(REG_RAX) => match (sp, rax_const) {
                                            (Some(d), Some(a)) => Some(d + a),
                                            _ => None,
                                        },
                                        _ => None,
                                    };
                                } else if width == Width::W64 && bin_op == AluOp::Add {
                                    sp = match src_op {
                                        Operand::Imm(imm) => sp.map(|d| d - (imm as i64)),
                                        _ => None,
                                    };
                                } else {
                                    sp = None;
                                }
                            } else if dst == RegOrMem::Reg(REG_RBP) {
                                fp = None;
                            } else if dst == RegOrMem::Reg(REG_RAX) {
                                rax_const = if is_zero_idiom { Some(0) } else { None };
                            }
                            if is_zero_idiom {
                                if let RegOrMem::Reg(r) = dst {
                                    if r < 16 && matches!(width, Width::W32 | Width::W64) {
                                        dm |= 1u16 << r;
                                    }
                                }
                            }
                        }
                    }
                    X86Inst::AluUnary {
                        width,
                        has_rex,
                        dst,
                        ..
                    } => match dst {
                        RegOrMem::Reg(r) => {
                            mark_read_w(r, width, has_rex, dm, &mut live_in);
                            if r == REG_RSP {
                                sp = None;
                            } else if r == REG_RBP {
                                fp = None;
                            } else if r == REG_RAX {
                                rax_const = None;
                            }
                        }
                        RegOrMem::Mem(a) => {
                            mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                        }
                    },
                    X86Inst::Shift {
                        width,
                        has_rex,
                        dst,
                        count,
                        ..
                    } => {
                        match dst {
                            RegOrMem::Reg(r) => {
                                mark_read_w(r, width, has_rex, dm, &mut live_in);
                                if r == REG_RSP {
                                    sp = None;
                                } else if r == REG_RBP {
                                    fp = None;
                                } else if r == REG_RAX {
                                    rax_const = None;
                                }
                            }
                            RegOrMem::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                        }
                        if matches!(count, ShiftCount::Cl) {
                            mark_read(REG_RCX, dm, &mut live_in);
                        }
                    }
                    X86Inst::DoubleShift {
                        dst,
                        src_reg,
                        count,
                        ..
                    } => {
                        match dst {
                            RegOrMem::Reg(r) => {
                                mark_read(r, dm, &mut live_in);
                                if r == REG_RSP {
                                    sp = None;
                                } else if r == REG_RBP {
                                    fp = None;
                                } else if r == REG_RAX {
                                    rax_const = None;
                                }
                            }
                            RegOrMem::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                        }
                        mark_read(src_reg, dm, &mut live_in);
                        if matches!(count, ShiftCount::Cl) {
                            mark_read(REG_RCX, dm, &mut live_in);
                        }
                    }
                    X86Inst::BitTest { base, bit_off, .. } => {
                        match base {
                            RegOrMem::Reg(r) => mark_read(r, dm, &mut live_in),
                            RegOrMem::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                        }
                        match bit_off {
                            Operand::Reg(r) => mark_read(r, dm, &mut live_in),
                            Operand::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                            Operand::Imm(_) => {}
                        }
                    }
                    X86Inst::Mulx {
                        width,
                        dst_hi,
                        dst_lo,
                        src,
                    } => {
                        mark_read(REG_RDX, dm, &mut live_in);
                        match src {
                            RegOrMem::Reg(r) => mark_read(r, dm, &mut live_in),
                            RegOrMem::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                        }
                        if matches!(width, Width::W32 | Width::W64) {
                            dm |= (1u16 << dst_lo) | (1u16 << dst_hi);
                        }
                        if dst_lo == REG_RSP || dst_hi == REG_RSP {
                            sp = None;
                        }
                        if dst_lo == REG_RBP || dst_hi == REG_RBP {
                            fp = None;
                        }
                        if dst_lo == REG_RAX || dst_hi == REG_RAX {
                            rax_const = None;
                        }
                    }
                    X86Inst::Adcx { dst_reg, src, .. } | X86Inst::Adox { dst_reg, src, .. } => {
                        mark_read(dst_reg, dm, &mut live_in);
                        match src {
                            RegOrMem::Reg(r) => mark_read(r, dm, &mut live_in),
                            RegOrMem::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                        }
                        if dst_reg == REG_RSP {
                            sp = None;
                        } else if dst_reg == REG_RBP {
                            fp = None;
                        } else if dst_reg == REG_RAX {
                            rax_const = None;
                        }
                    }
                    X86Inst::Simd(si) => {
                        use uws_x86_ct::isa::simd::SimdInst;
                        match si {
                            SimdInst::VmovdquLoad { src: a, .. }
                            | SimdInst::VmovdqaLoad { src: a, .. }
                            | SimdInst::Vbroadcasti128 { src: a, .. } => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                            SimdInst::VmovdquStore { dst: a, .. }
                            | SimdInst::VmovdqaStore { dst: a, .. } => {
                                mark_addr(a, true, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                            SimdInst::Vextracti128 {
                                dst_is_mem: true,
                                dst_mem: a,
                                ..
                            } => mark_addr(a, true, sp, fp, dm, &mut live_in, &mut max_win),
                            SimdInst::Vpbroadcast {
                                src_is_mem: true,
                                src_mem: a,
                                ..
                            }
                            | SimdInst::SimdBin {
                                src2_is_mem: true,
                                src2_mem: a,
                                ..
                            }
                            | SimdInst::SimdShuffleImm {
                                src_is_mem: true,
                                src_mem: a,
                                ..
                            }
                            | SimdInst::SimdBinImm {
                                src2_is_mem: true,
                                src2_mem: a,
                                ..
                            } => mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win),
                            SimdInst::VmovdToXmm { src, .. } | SimdInst::VmovqToXmm { src, .. } => {
                                match src {
                                    RegOrMem::Reg(r) => mark_read(r, dm, &mut live_in),
                                    RegOrMem::Mem(a) => {
                                        mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                                    }
                                }
                            }
                            SimdInst::VmovdFromXmm { dst, .. }
                            | SimdInst::VmovqFromXmm { dst, .. } => match dst {
                                RegOrMem::Reg(r) => {
                                    dm |= 1u16 << r;
                                    if r == REG_RSP {
                                        sp = None;
                                    } else if r == REG_RBP {
                                        fp = None;
                                    } else if r == REG_RAX {
                                        rax_const = None;
                                    }
                                }
                                RegOrMem::Mem(a) => {
                                    mark_addr(a, true, sp, fp, dm, &mut live_in, &mut max_win)
                                }
                            },
                            _ => {}
                        }
                    }
                    X86Inst::Mul { width, form, .. } => match form {
                        MulForm::OneOp { src } => {
                            mark_read(REG_RAX, dm, &mut live_in);
                            match src {
                                RegOrMem::Reg(r) => mark_read(r, dm, &mut live_in),
                                RegOrMem::Mem(a) => {
                                    mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                                }
                            }
                            rax_const = None;
                            if matches!(width, Width::W32 | Width::W64) {
                                dm |= (1u16 << REG_RAX) | (1u16 << REG_RDX);
                            }
                        }
                        MulForm::TwoOp { dst_reg, src } => {
                            mark_read(dst_reg, dm, &mut live_in);
                            match src {
                                RegOrMem::Reg(r) => mark_read(r, dm, &mut live_in),
                                RegOrMem::Mem(a) => {
                                    mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                                }
                            }
                            if dst_reg == REG_RSP {
                                sp = None;
                            } else if dst_reg == REG_RBP {
                                fp = None;
                            } else if dst_reg == REG_RAX {
                                rax_const = None;
                            }
                        }
                        MulForm::ThreeOp { dst_reg, src, .. } => {
                            match src {
                                RegOrMem::Reg(r) => mark_read(r, dm, &mut live_in),
                                RegOrMem::Mem(a) => {
                                    mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                                }
                            }
                            if dst_reg == REG_RSP {
                                sp = None;
                            } else if dst_reg == REG_RBP {
                                fp = None;
                            } else if dst_reg == REG_RAX {
                                rax_const = None;
                            }
                            if dst_reg < 16 && matches!(width, Width::W32 | Width::W64) {
                                dm |= 1u16 << dst_reg;
                            }
                        }
                    },
                    X86Inst::Div { src, .. } => {
                        mark_read(REG_RAX, dm, &mut live_in);
                        mark_read(REG_RDX, dm, &mut live_in);
                        match src {
                            RegOrMem::Reg(r) => mark_read(r, dm, &mut live_in),
                            RegOrMem::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                        }
                        rax_const = None;
                    }
                    X86Inst::Bswap { reg, .. } => {
                        mark_read(reg, dm, &mut live_in);
                        if reg == REG_RSP {
                            sp = None;
                        } else if reg == REG_RBP {
                            fp = None;
                        } else if reg == REG_RAX {
                            rax_const = None;
                        }
                    }
                    X86Inst::Setcc { dst, .. } => match dst {
                        RegOrMem::Reg(r) => {
                            if r == REG_RSP {
                                sp = None;
                            } else if r == REG_RBP {
                                fp = None;
                            } else if r == REG_RAX {
                                rax_const = None;
                            }
                        }
                        RegOrMem::Mem(a) => {
                            mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                        }
                    },
                    X86Inst::Cmovcc { dst_reg, src, .. } => {
                        mark_read(dst_reg, dm, &mut live_in);
                        match src {
                            RegOrMem::Reg(r) => mark_read(r, dm, &mut live_in),
                            RegOrMem::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                        }
                        if dst_reg == REG_RSP {
                            sp = None;
                        } else if dst_reg == REG_RBP {
                            fp = None;
                        } else if dst_reg == REG_RAX {
                            rax_const = None;
                        }
                    }
                    X86Inst::Push { src_op } => {
                        match src_op {
                            Operand::Reg(r) => mark_read(r, dm, &mut live_in),
                            Operand::Mem(a) => {
                                mark_addr(a, false, sp, fp, dm, &mut live_in, &mut max_win)
                            }
                            Operand::Imm(_) => {}
                        }
                        sp = sp.map(|d| d + 8);
                    }
                    X86Inst::Pop { dst_reg } => {
                        sp = if dst_reg == REG_RSP {
                            None
                        } else {
                            sp.map(|d| d - 8)
                        };
                        if dst_reg == REG_RBP {
                            fp = None;
                        } else if dst_reg == REG_RAX {
                            rax_const = None;
                        }
                        if dst_reg < 16 {
                            dm |= 1u16 << dst_reg;
                        }
                    }
                    X86Inst::Leave => {
                        mark_read(REG_RBP, dm, &mut live_in);
                        sp = fp.map(|fd| fd - 8);
                        fp = None;
                        dm |= 1u16 << REG_RBP;
                    }
                    X86Inst::RepMovs { .. } => {
                        mark_read(REG_RCX, dm, &mut live_in);
                        mark_read(REG_RSI, dm, &mut live_in);
                        mark_read(REG_RDI, dm, &mut live_in);
                    }
                    X86Inst::RepStos { .. } => {
                        mark_read(REG_RCX, dm, &mut live_in);
                        mark_read(REG_RAX, dm, &mut live_in);
                        mark_read(REG_RDI, dm, &mut live_in);
                    }
                    X86Inst::PortOut { port, .. } => {
                        if matches!(port, PortOperand::Dx) {
                            mark_read(REG_RDX, dm, &mut live_in);
                        }
                        mark_read(REG_RAX, dm, &mut live_in);
                    }
                    X86Inst::PortIn { port, .. } => {
                        if matches!(port, PortOperand::Dx) {
                            mark_read(REG_RDX, dm, &mut live_in);
                        }
                        rax_const = None;
                        dm |= 1u16 << REG_RAX;
                    }
                    X86Inst::Rdrand { dst_reg, .. } | X86Inst::Rdseed { dst_reg, .. } => {
                        if dst_reg == REG_RAX {
                            rax_const = None;
                        }
                        if dst_reg < 16 {
                            dm |= 1u16 << dst_reg;
                        }
                    }
                    X86Inst::Cpuid => {
                        mark_read(REG_RAX, dm, &mut live_in);
                        let ignores_ecx = match rax_const {
                            Some(c) => !cpuid_leaf_uses_ecx((c & 0xffff_ffff) as u32),
                            None => false,
                        };
                        if !ignores_ecx {
                            mark_read(REG_RCX, dm, &mut live_in);
                        }
                        rax_const = None;
                        dm |=
                            (1u16 << REG_RAX) | (1u16 << 3) | (1u16 << REG_RCX) | (1u16 << REG_RDX);
                    }
                    X86Inst::Rdtsc => {
                        rax_const = None;
                        dm |= (1u16 << REG_RAX) | (1u16 << REG_RDX);
                    }
                    X86Inst::Xchg { reg, rm, .. } => {
                        mark_read(reg, dm, &mut live_in);
                        match rm {
                            RegOrMem::Reg(r2) => {
                                mark_read(r2, dm, &mut live_in);
                                if r2 == REG_RAX {
                                    rax_const = None;
                                }
                                if r2 < 16 {
                                    dm |= 1u16 << r2;
                                }
                            }
                            RegOrMem::Mem(addr) => {
                                if let Some(b) = addr.base {
                                    mark_read(b, dm, &mut live_in);
                                }
                                if let Some((ix, _)) = addr.index {
                                    mark_read(ix, dm, &mut live_in);
                                }
                            }
                        }
                        if reg == REG_RAX {
                            rax_const = None;
                        }
                        if reg < 16 {
                            dm |= 1u16 << reg;
                        }
                    }
                    X86Inst::Xadd { dst, src_reg, .. } => {
                        mark_read(src_reg, dm, &mut live_in);
                        match dst {
                            RegOrMem::Reg(r) => {
                                mark_read(r, dm, &mut live_in);
                                if r == REG_RAX {
                                    rax_const = None;
                                }
                                if r < 16 {
                                    dm |= 1u16 << r;
                                }
                            }
                            RegOrMem::Mem(addr) => {
                                if let Some(b) = addr.base {
                                    mark_read(b, dm, &mut live_in);
                                }
                                if let Some((ix, _)) = addr.index {
                                    mark_read(ix, dm, &mut live_in);
                                }
                            }
                        }
                        if src_reg == REG_RAX {
                            rax_const = None;
                        }
                        if src_reg < 16 {
                            dm |= 1u16 << src_reg;
                        }
                    }
                    X86Inst::Cmpxchg { dst, src_reg, .. } => {
                        mark_read(REG_RAX, dm, &mut live_in);
                        mark_read(src_reg, dm, &mut live_in);
                        match dst {
                            RegOrMem::Reg(r) => {
                                mark_read(r, dm, &mut live_in);
                                if r < 16 {
                                    dm |= 1u16 << r;
                                }
                            }
                            RegOrMem::Mem(addr) => {
                                if let Some(b) = addr.base {
                                    mark_read(b, dm, &mut live_in);
                                }
                                if let Some((ix, _)) = addr.index {
                                    mark_read(ix, dm, &mut live_in);
                                }
                            }
                        }
                        rax_const = None;
                        dm |= 1u16 << REG_RAX;
                    }
                    X86Inst::Call { target: ct } => {
                        if self.is_chkstk_at(ct) {
                            let (sub_live, _) = self.scan_callee_arg_usage_rec(ct, scanning);
                            for ar in [
                                REG_RAX, REG_RCX, REG_RDX, 3, 5, 6, 7, REG_R8, REG_R9, 12, 13, 14,
                                15,
                            ] {
                                if sub_live[ar as usize] {
                                    mark_read(ar, dm, &mut live_in);
                                }
                            }
                            mark_read(REG_RAX, dm, &mut live_in);
                        } else {
                            let sym_ct = self.sym_name(ct);
                            let diverges = sym_ct.contains("panicking")
                                || sym_ct.contains("slice_index_fail")
                                || sym_ct.contains("unwrap_failed")
                                || sym_ct.contains("rust_begin_unwind")
                                || sym_ct.contains("fatal_reboot_or_halt");
                            if !diverges {
                                let (sub_live, _) = self.scan_callee_arg_usage_rec(ct, scanning);
                                for ar in
                                    [REG_RCX, REG_RDX, REG_R8, REG_R9, 3, 5, 6, 7, 12, 13, 14, 15]
                                {
                                    if sub_live[ar as usize] {
                                        mark_read(ar, dm, &mut live_in);
                                    }
                                }
                            }
                            rax_const = None;
                            dm |= (1u16 << REG_RAX)
                                | (1u16 << REG_RCX)
                                | (1u16 << REG_RDX)
                                | (1u16 << REG_R8)
                                | (1u16 << REG_R9)
                                | (1u16 << 10)
                                | (1u16 << 11);
                            if diverges {
                                break;
                            }
                        }
                    }
                    X86Inst::Jmp { target: jt } => {
                        enqueue(jt, dm, sp, fp, &mut visited, &mut worklist);
                        break;
                    }
                    X86Inst::Jcc { target: jt, .. } => {
                        enqueue(jt, dm, sp, fp, &mut visited, &mut worklist);
                        enqueue(ft, dm, sp, fp, &mut visited, &mut worklist);
                        break;
                    }
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => {
                        break;
                    }
                    X86Inst::Hlt => {
                        enqueue(ft, dm, sp, fp, &mut visited, &mut worklist);
                        break;
                    }
                }
                cur_rip = ft;
            }
        }

        let mut regs_arr = [false; 16];
        for (i, slot) in regs_arr.iter_mut().enumerate() {
            *slot = (live_in & (1u16 << i)) != 0;
        }
        let res = (regs_arr, max_win);
        scanning.remove(&target);
        self.arg_usage_cache.insert(target, res);
        res
    }

    /// Estimate a canonical 4KB-aligned transitive stack budget for `target` in M2 mode so
    /// calls at different caller stack depths share the exact same `StackFrame` length while
    /// always leaving enough room for every transitive callee's own canonical budget.
    pub fn estimate_callee_stack_budget(&mut self, target: u64) -> u32 {
        let mut visiting = HashSet::new();
        self.estimate_callee_stack_need_rec(target, &mut visiting)
    }

    fn estimate_callee_stack_need_rec(&mut self, target: u64, visiting: &mut HashSet<u64>) -> u32 {
        // When `target` is a declared M2 compositional boundary (other than the currently
        // certified module root), callers bind against its declared `max_stack_bytes` rather
        // than exploring its body inline, so parent internal callees must reserve at least
        // `contract.max_stack_bytes` of stack headroom at the call site.
        if self.active_contract_root_rip != Some(target) {
            if let Some(contract) = self
                .m2_contracts
                .as_ref()
                .and_then(|t| t.lookup_by_rip(target))
            {
                return contract.max_stack_bytes;
            }
        }
        if let Some(&b) = self.callee_stack_budgets.get(&target) {
            return b;
        }
        if !visiting.insert(target) {
            return 32_768;
        }
        let mut visited: HashSet<u64> = HashSet::new();
        let mut worklist: Vec<(u64, u64)> = vec![(target, 0)];
        visited.insert(target);
        let mut max_local: u64 = 512;
        let mut call_sites: Vec<(u64, u64)> = Vec::new();
        let mut blocks_seen = 0usize;

        while let Some((start_rip, init_sp)) = worklist.pop() {
            blocks_seen += 1;
            if blocks_seen > 1024 {
                max_local = max_local.max(32_768);
                break;
            }
            let mut cur_rip = start_rip;
            let mut cur_sp = init_sp;
            let mut rax_const: Option<u64> = None;
            for _ in 0..512 {
                let Ok((inst, inst_len)) = decode_at_rip(self.code_base, self.code, cur_rip) else {
                    break;
                };
                let ft = cur_rip.wrapping_add(inst_len as u64);
                match inst {
                    X86Inst::Push { .. } => {
                        cur_sp = cur_sp.saturating_add(8);
                        max_local = max_local.max(cur_sp);
                    }
                    X86Inst::Pop { .. } => {
                        cur_sp = cur_sp.saturating_sub(8);
                    }
                    X86Inst::Mov {
                        width: Width::W32 | Width::W64,
                        dst: RegOrMem::Reg(REG_RAX),
                        src_op: Operand::Imm(imm),
                        ..
                    } => {
                        rax_const = Some(imm);
                    }
                    X86Inst::AluBin {
                        bin_op: AluOp::Sub,
                        width: Width::W64,
                        dst: RegOrMem::Reg(REG_RSP),
                        src_op: Operand::Imm(imm),
                        ..
                    } => {
                        if imm <= 262_144 {
                            cur_sp = cur_sp.saturating_add(imm);
                            max_local = max_local.max(cur_sp);
                        }
                    }
                    X86Inst::AluBin {
                        bin_op: AluOp::Sub,
                        width: Width::W64,
                        dst: RegOrMem::Reg(REG_RSP),
                        src_op: Operand::Reg(REG_RAX),
                        ..
                    } => {
                        if let Some(v) = rax_const {
                            if v <= 262_144 {
                                cur_sp = cur_sp.saturating_add(v);
                                max_local = max_local.max(cur_sp);
                            }
                        }
                    }
                    X86Inst::AluBin {
                        bin_op: AluOp::Add,
                        width: Width::W64,
                        dst: RegOrMem::Reg(REG_RSP),
                        src_op: Operand::Imm(imm),
                        ..
                    } => {
                        cur_sp = cur_sp.saturating_sub(imm);
                    }
                    X86Inst::Call { target: ct } => {
                        if self.is_chkstk_at(ct) {
                            if let Some(v) = rax_const {
                                if v <= 262_144 {
                                    max_local =
                                        max_local.max(cur_sp.saturating_add(v).saturating_add(64));
                                }
                            }
                        } else {
                            let sym_ct = self.sym_name(ct);
                            let diverges = sym_ct.contains("panicking")
                                || sym_ct.contains("slice_index_fail")
                                || sym_ct.contains("unwrap_failed")
                                || sym_ct.contains("rust_begin_unwind")
                                || sym_ct.contains("fatal_reboot_or_halt");
                            if diverges {
                                break;
                            }
                            call_sites.push((ct, cur_sp));
                            rax_const = None;
                        }
                    }
                    X86Inst::Jmp { target: jt } => {
                        if visited.insert(jt) {
                            worklist.push((jt, cur_sp));
                        }
                        break;
                    }
                    X86Inst::Jcc { target: jt, .. } => {
                        if visited.insert(jt) {
                            worklist.push((jt, cur_sp));
                        }
                        if visited.insert(ft) {
                            worklist.push((ft, cur_sp));
                        }
                        break;
                    }
                    X86Inst::Ret | X86Inst::Iretq | X86Inst::Ud2 => {
                        break;
                    }
                    X86Inst::Hlt => {
                        max_local = max_local.max(cur_sp.saturating_add(512));
                        if visited.insert(ft) {
                            worklist.push((ft, cur_sp));
                        }
                        break;
                    }
                    _ => {}
                }
                cur_rip = ft;
            }
        }

        let mut total = max_local;
        let mut seen_callees: HashMap<u64, u64> = HashMap::new();
        for (ct, sp_at_call) in call_sites {
            let entry = seen_callees.entry(ct).or_insert(0);
            if sp_at_call > *entry {
                *entry = sp_at_call;
            }
        }
        for (ct, max_sp_at_call) in seen_callees {
            let child_budget = self.estimate_callee_stack_need_rec(ct, visiting) as u64;
            total = total.max(
                max_sp_at_call
                    .saturating_add(8)
                    .saturating_add(child_budget),
            );
        }
        visiting.remove(&target);
        let with_margin = total.saturating_add(1024).max(8192);
        let bucket = (with_margin.div_ceil(4096) * 4096).min(393_216) as u32;
        self.callee_stack_budgets.insert(target, bucket);
        bucket
    }

    pub fn analyze_callee_region_usage(
        &self,
        certified: &super::OwnedCertifiedFunc,
    ) -> (bool, Vec<RegionRefinement>) {
        let func = &certified.base;
        let nr = func.regions.len();
        let mut written = vec![false; nr];
        let mut read = vec![false; nr];
        let mut has_non_const = vec![false; nr];
        let mut max_end = vec![0u64; nr];
        let mut direct_read_offs: Vec<Vec<u32>> = vec![Vec::new(); nr];
        let mut sub_needed_offs: Vec<Vec<u32>> = vec![Vec::new(); nr];
        let mut sub_need_all_offs = vec![false; nr];
        let mut need_all_offs = vec![false; nr];
        let mut func_has_branch = false;

        let reg_const_lens: Vec<Option<u64>> = func
            .regions
            .iter()
            .map(|reg| match func.func_nodes.get(reg.len_node as usize) {
                Some(&SymNode::Const(c)) => Some(c),
                _ => None,
            })
            .collect();
        let proven_node_const_ub = |nodes: &[SymNode],
                                    assumptions: &[Constraint],
                                    steps: &[VerifiedStep],
                                    target: u16,
                                    max_cap: u64|
         -> Option<u64> {
            if let Some(&SymNode::Const(cv)) = nodes.get(target as usize) {
                return (cv <= max_cap).then_some(cv);
            }
            let mut const_ub: HashMap<u16, u64> = HashMap::new();
            let ub_of = |n: u16, const_ub: &HashMap<u16, u64>| -> Option<u64> {
                if let Some(&SymNode::Const(cv)) = nodes.get(n as usize) {
                    Some(cv)
                } else {
                    const_ub.get(&n).copied()
                }
            };
            for _ in 0..4 {
                let mut updates: Vec<(u16, u64)> = Vec::new();
                for c in assumptions.iter().chain(steps.iter().map(|st| &st.out)) {
                    match *c {
                        Constraint::Ule { a, b } => {
                            if let Some(v) = ub_of(b, &const_ub) {
                                updates.push((a, v));
                            }
                        }
                        Constraint::Ult { a, b } => {
                            if let Some(v) = ub_of(b, &const_ub) {
                                if v > 0 {
                                    updates.push((a, v - 1));
                                }
                            }
                        }
                        Constraint::Eq { a, b } => {
                            if let Some(v) = ub_of(b, &const_ub) {
                                updates.push((a, v));
                            }
                            if let Some(v) = ub_of(a, &const_ub) {
                                updates.push((b, v));
                            }
                        }
                        Constraint::NoOverflowAdd { a, b } => {
                            for (ni, sn) in nodes.iter().enumerate() {
                                if let SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: na,
                                    b: nb,
                                    cf_in: AbsFlagPub::Const(false),
                                } = *sn
                                {
                                    if (na == a && nb == b) || (na == b && nb == a) {
                                        if let Some(u) = ub_of(ni as u16, &const_ub) {
                                            updates.push((a, u));
                                            updates.push((b, u));
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                for (ni, sn) in nodes.iter().enumerate() {
                    match *sn {
                        SymNode::AluVal {
                            bin_op: AluOp::And,
                            a,
                            b,
                            ..
                        } => {
                            if let Some(v) = ub_of(a, &const_ub) {
                                updates.push((ni as u16, v));
                            }
                            if let Some(v) = ub_of(b, &const_ub) {
                                updates.push((ni as u16, v));
                            }
                        }
                        SymNode::Ite { t_val, f_val, .. } => {
                            if let (Some(tu), Some(fu)) =
                                (ub_of(t_val, &const_ub), ub_of(f_val, &const_ub))
                            {
                                updates.push((ni as u16, tu.max(fu)));
                            }
                        }
                        SymNode::AddrVal {
                            base,
                            index: None,
                            disp,
                            mask: u64::MAX,
                            ..
                        } => match base {
                            None => updates.push((ni as u16, disp)),
                            Some(ba) => {
                                if let Some(v) = ub_of(ba, &const_ub) {
                                    if let Some(s) = v.checked_add(disp) {
                                        updates.push((ni as u16, s));
                                    }
                                }
                            }
                        },
                        SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a,
                            b,
                            cf_in: AbsFlagPub::Const(false),
                        } => {
                            if let (Some(va), Some(vb)) = (ub_of(a, &const_ub), ub_of(b, &const_ub))
                            {
                                if let Some(s) = va.checked_add(vb) {
                                    updates.push((ni as u16, s));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                let mut changed = false;
                for (n, v) in updates {
                    if v <= max_cap {
                        let prev = const_ub.get(&n).copied();
                        if prev.is_none_or(|p| v < p) {
                            const_ub.insert(n, v);
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            const_ub.get(&target).copied()
        };
        let proven_dyn_end = |nodes: &[SymNode],
                              assumptions: &[Constraint],
                              steps: &[VerifiedStep],
                              mc: &uws_x86_ct::symbolic::step::MemAccessCert,
                              byte_len: u64,
                              reg_len_opt: Option<u64>,
                              allow_indirect_ub: bool|
         -> Option<u64> {
            let rl = reg_len_opt?;
            let mut best: Option<u64> = None;
            let mut consider = |end: u64| {
                if end <= rl {
                    best = Some(best.map_or(end, |prev| prev.min(end)));
                }
            };
            if let Some(sr) = mc.sub_range {
                consider(sr.hi as u64);
            }
            if let Some(ss) = mc.stride_slot {
                if let Some(span) = (ss.max_count as u64).checked_mul(ss.stride as u64) {
                    if let Some(end) = (ss.start_off as u64).checked_add(span) {
                        consider(end);
                    }
                }
            }
            let eq_closure = |seed: u16| -> Vec<u16> {
                let mut set = vec![seed];
                let mut changed = true;
                let mut iters = 0usize;
                while changed && iters < 6 && set.len() < 32 {
                    changed = false;
                    iters += 1;
                    for c in assumptions.iter().chain(steps.iter().map(|st| &st.out)) {
                        if let Constraint::Eq { a, b: eb } = *c {
                            let has_a = set.contains(&a);
                            let has_b = set.contains(&eb);
                            if has_a && !has_b {
                                set.push(eb);
                                changed = true;
                            } else if has_b && !has_a {
                                set.push(a);
                                changed = true;
                            }
                            if set.len() >= 32 {
                                break;
                            }
                        }
                    }
                }
                set
            };
            let wb_eqs = eq_closure(mc.wb_add_node);
            let off_eqs = eq_closure(mc.off_node);
            let mut const_ub: HashMap<u16, u64> = HashMap::new();
            if allow_indirect_ub {
                let mut no_underflow_sub: HashSet<(u16, u16)> = HashSet::new();
                for c in assumptions.iter().chain(steps.iter().map(|st| &st.out)) {
                    match *c {
                        Constraint::Ule { a: lo, b: hi } | Constraint::Ult { a: lo, b: hi } => {
                            no_underflow_sub.insert((lo, hi));
                        }
                        _ => {}
                    }
                }
                let pack_zero_ext_src = |bs: [AbsBytePub; 8]| -> Option<u16> {
                    if let [
                        AbsBytePub::SymByte {
                            node: s,
                            byte_idx: 0,
                        },
                        AbsBytePub::SymByte {
                            node: s1,
                            byte_idx: 1,
                        },
                        AbsBytePub::SymByte {
                            node: s2,
                            byte_idx: 2,
                        },
                        AbsBytePub::SymByte {
                            node: s3,
                            byte_idx: 3,
                        },
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                    ] = bs
                    {
                        if s == s1 && s == s2 && s == s3 {
                            return Some(s);
                        }
                    }
                    if let [
                        AbsBytePub::SymByte {
                            node: s,
                            byte_idx: 0,
                        },
                        AbsBytePub::SymByte {
                            node: s1,
                            byte_idx: 1,
                        },
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                    ] = bs
                    {
                        if s == s1 {
                            return Some(s);
                        }
                    }
                    if let [
                        AbsBytePub::SymByte {
                            node: s,
                            byte_idx: 0,
                        },
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                        AbsBytePub::Const(0),
                    ] = bs
                    {
                        return Some(s);
                    }
                    None
                };
                let cf_sub_cmp = |cond: AbsFlagPub| -> Option<(u16, u16, bool)> {
                    let AbsFlagPub::Sym(cnode) = cond else {
                        return None;
                    };
                    let (fn_idx, inverted) = match *nodes.get(cnode as usize)? {
                        SymNode::CondCode {
                            cc: 2,
                            cf: AbsFlag::Sym(f),
                            ..
                        } => (f, false),
                        SymNode::CondCode {
                            cc: 3,
                            cf: AbsFlag::Sym(f),
                            ..
                        } => (f, true),
                        SymNode::AluFlag { .. } => (cnode, false),
                        _ => return None,
                    };
                    match *nodes.get(fn_idx as usize)? {
                        SymNode::AluFlag {
                            bin_op: AluOp::Sub,
                            a,
                            b,
                            cf_in: AbsFlagPub::Const(false),
                            which: FlagId::Cf,
                            ..
                        } => Some((a, b, inverted)),
                        _ => None,
                    }
                };
                let mut changed = true;
                let mut iters = 0usize;
                while changed && iters < 8 {
                    changed = false;
                    iters += 1;
                    let mut updates: Vec<(u16, u64)> = Vec::new();
                    let ub_of = |n: u16, const_ub: &HashMap<u16, u64>| -> Option<u64> {
                        if let Some(&SymNode::Const(cv)) = nodes.get(n as usize) {
                            Some(cv)
                        } else {
                            const_ub.get(&n).copied()
                        }
                    };
                    for c in assumptions.iter().chain(steps.iter().map(|st| &st.out)) {
                        match *c {
                            Constraint::Ule { a, b } => {
                                if let Some(v) = ub_of(b, &const_ub) {
                                    updates.push((a, v));
                                }
                            }
                            Constraint::Ult { a, b } => {
                                if let Some(v) = ub_of(b, &const_ub) {
                                    if v > 0 {
                                        updates.push((a, v - 1));
                                    }
                                }
                            }
                            Constraint::Eq { a, b } => {
                                if let Some(v) = ub_of(b, &const_ub) {
                                    updates.push((a, v));
                                }
                                if let Some(v) = ub_of(a, &const_ub) {
                                    updates.push((b, v));
                                }
                            }
                            _ => {}
                        }
                    }
                    for (ni, sn) in nodes.iter().enumerate() {
                        match *sn {
                            SymNode::AluVal {
                                bin_op: AluOp::And,
                                a,
                                b,
                                ..
                            } => {
                                if let Some(v) = ub_of(a, &const_ub) {
                                    updates.push((ni as u16, v));
                                }
                                if let Some(v) = ub_of(b, &const_ub) {
                                    updates.push((ni as u16, v));
                                }
                            }
                            SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64 | Width::W32,
                                a,
                                b,
                                cf_in: AbsFlagPub::Const(false),
                            } => {
                                if no_underflow_sub.contains(&(b, a)) {
                                    if let Some(va) = ub_of(a, &const_ub) {
                                        updates.push((ni as u16, va));
                                    }
                                }
                            }
                            SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a,
                                b,
                                cf_in: AbsFlagPub::Const(false),
                            } => {
                                if let (Some(va), Some(vb)) =
                                    (ub_of(a, &const_ub), ub_of(b, &const_ub))
                                {
                                    if let Some(sum) = va.checked_add(vb) {
                                        updates.push((ni as u16, sum));
                                    }
                                }
                            }
                            SymNode::AddrVal {
                                base: Some(ba),
                                index: None,
                                scale: 1,
                                disp,
                                mask: u64::MAX,
                            } => {
                                if disp < rl {
                                    if let Some(va) = ub_of(ba, &const_ub) {
                                        if let Some(sum) = va.checked_add(disp) {
                                            updates.push((ni as u16, sum));
                                        }
                                    }
                                }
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
                                if let Some(s) = pack_zero_ext_src([b0, b1, b2, b3, b4, b5, b6, b7])
                                {
                                    if let Some(vs) = ub_of(s, &const_ub) {
                                        updates.push((ni as u16, vs));
                                    }
                                }
                            }
                            SymNode::Ite { cond, t_val, f_val } => {
                                if let (Some(vt), Some(ve)) =
                                    (ub_of(t_val, &const_ub), ub_of(f_val, &const_ub))
                                {
                                    updates.push((ni as u16, vt.max(ve)));
                                }
                                if let Some((ca, cb, inverted)) = cf_sub_cmp(cond) {
                                    let is_min = (!inverted && t_val == ca && f_val == cb)
                                        || (inverted && t_val == cb && f_val == ca);
                                    if is_min {
                                        if let Some(va) = ub_of(ca, &const_ub) {
                                            updates.push((ni as u16, va));
                                        }
                                        if let Some(vb) = ub_of(cb, &const_ub) {
                                            updates.push((ni as u16, vb));
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    for (n, v) in updates {
                        if v <= rl {
                            let prev = const_ub.get(&n).copied();
                            if prev.is_none_or(|p| v < p) {
                                const_ub.insert(n, v);
                                changed = true;
                            }
                        }
                    }
                }
            }
            let const_ub_of = |ub: u16| -> Option<u64> {
                if let Some(&SymNode::Const(cv)) = nodes.get(ub as usize) {
                    return Some(cv);
                }
                if allow_indirect_ub {
                    return const_ub.get(&ub).copied();
                }
                None
            };
            if allow_indirect_ub {
                for &wn in &wb_eqs {
                    if let Some(&cv) = const_ub.get(&wn) {
                        consider(cv);
                    }
                }
                for &on in &off_eqs {
                    if let Some(&cv) = const_ub.get(&on) {
                        if let Some(end) = cv.checked_add(byte_len) {
                            consider(end);
                        }
                    }
                }
            }
            let mut check_c = |c: &Constraint| match *c {
                Constraint::Ule { a, b: ub } if wb_eqs.contains(&a) => {
                    if let Some(cv) = const_ub_of(ub) {
                        consider(cv);
                    }
                }
                Constraint::Ult { a, b: ub } if wb_eqs.contains(&a) => {
                    if let Some(cv) = const_ub_of(ub) {
                        if cv > 0 {
                            consider(cv - 1);
                        }
                    }
                }
                Constraint::Ule { a, b: ub } if off_eqs.contains(&a) => {
                    if let Some(cv) = const_ub_of(ub) {
                        if let Some(end) = cv.checked_add(byte_len) {
                            consider(end);
                        }
                    }
                }
                Constraint::Ult { a, b: ub } if off_eqs.contains(&a) => {
                    if let Some(cv) = const_ub_of(ub) {
                        if cv > 0 {
                            if let Some(end) = (cv - 1).checked_add(byte_len) {
                                consider(end);
                            }
                        }
                    }
                }
                _ => {}
            };
            for c in assumptions {
                check_c(c);
            }
            for st in steps {
                check_c(&st.out);
            }
            best
        };

        for b in &func.blocks {
            let mut cur_rip = b.entry_core.rip;
            let extra_fallthrough = match &b.term {
                OwnedTermCert::Fallthrough { last_hint, .. } => Some(last_hint),
                _ => None,
            };
            for hint in b.inst_hints.iter().chain(extra_fallthrough) {
                let Ok((inst, inst_len)) = decode_at_rip(self.code_base, self.code, cur_rip) else {
                    for flag in &mut written {
                        *flag = true;
                    }
                    for flag in &mut has_non_const {
                        *flag = true;
                    }
                    for flag in &mut need_all_offs {
                        *flag = true;
                    }
                    for flag in &mut sub_need_all_offs {
                        *flag = true;
                    }
                    func_has_branch = true;
                    break;
                };
                cur_rip = cur_rip.wrapping_add(inst_len as u64);

                let (dst_bytes, dst_writes, dst_dyn, src_bytes, src_dyn) = match inst {
                    X86Inst::Mov { width, .. } => (
                        width.byte_len() as u64,
                        true,
                        false,
                        width.byte_len() as u64,
                        false,
                    ),
                    X86Inst::Movzx { src_width, .. } | X86Inst::Movsx { src_width, .. } => (
                        src_width.byte_len() as u64,
                        false,
                        false,
                        src_width.byte_len() as u64,
                        false,
                    ),
                    X86Inst::AluBin { bin_op, width, .. } => (
                        width.byte_len() as u64,
                        !matches!(bin_op, AluOp::Cmp | AluOp::Test),
                        false,
                        width.byte_len() as u64,
                        false,
                    ),
                    X86Inst::AluUnary { width, .. }
                    | X86Inst::Shift { width, .. }
                    | X86Inst::DoubleShift { width, .. }
                    | X86Inst::Xchg { width, .. }
                    | X86Inst::Xadd { width, .. }
                    | X86Inst::Cmpxchg { width, .. } => (
                        width.byte_len() as u64,
                        true,
                        false,
                        width.byte_len() as u64,
                        false,
                    ),
                    X86Inst::BitTest { set_bit, width, .. } => (
                        width.byte_len() as u64,
                        set_bit,
                        true,
                        width.byte_len() as u64,
                        true,
                    ),
                    X86Inst::Mul { width, .. }
                    | X86Inst::Div { width, .. }
                    | X86Inst::Cmovcc { width, .. } => (
                        width.byte_len() as u64,
                        false,
                        false,
                        width.byte_len() as u64,
                        false,
                    ),
                    X86Inst::Setcc { .. } => (1, true, false, 1, false),
                    X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave => {
                        (8, true, false, 8, false)
                    }
                    X86Inst::Simd(si) => {
                        use uws_x86_ct::isa::simd::{SimdBinImmOp, SimdElemWidth, SimdInst};
                        match si {
                            SimdInst::VmovdquLoad { is_256, .. }
                            | SimdInst::VmovdqaLoad { is_256, .. } => {
                                (8, false, false, if is_256 { 32 } else { 16 }, false)
                            }
                            SimdInst::VmovdquStore { is_256, .. }
                            | SimdInst::VmovdqaStore { is_256, .. } => {
                                (if is_256 { 32 } else { 16 }, true, false, 8, false)
                            }
                            SimdInst::VmovdToXmm { .. } => (8, false, false, 4, false),
                            SimdInst::VmovqToXmm { .. } => (8, false, false, 8, false),
                            SimdInst::VmovdFromXmm {
                                dst: RegOrMem::Mem(_),
                                ..
                            } => (4, true, false, 8, false),
                            SimdInst::VmovqFromXmm {
                                dst: RegOrMem::Mem(_),
                                ..
                            } => (8, true, false, 8, false),
                            SimdInst::Vpbroadcast {
                                elem,
                                src_is_mem: true,
                                ..
                            } => {
                                let eb = match elem {
                                    SimdElemWidth::B8 => 1,
                                    SimdElemWidth::W16 => 2,
                                    SimdElemWidth::D32 => 4,
                                    SimdElemWidth::Q64 => 8,
                                };
                                (8, false, false, eb, false)
                            }
                            SimdInst::Vbroadcasti128 { .. } => (8, false, false, 16, false),
                            SimdInst::Vextracti128 {
                                dst_is_mem: true, ..
                            } => (16, true, false, 8, false),
                            SimdInst::SimdBin {
                                is_256,
                                src2_is_mem: true,
                                ..
                            }
                            | SimdInst::SimdShuffleImm {
                                is_256,
                                src_is_mem: true,
                                ..
                            } => (8, false, false, if is_256 { 32 } else { 16 }, false),
                            SimdInst::SimdBinImm {
                                op,
                                is_256,
                                src2_is_mem: true,
                                ..
                            } => {
                                let nb = if matches!(op, SimdBinImmOp::Vinserti128) || !is_256 {
                                    16
                                } else {
                                    32
                                };
                                (8, false, false, nb, false)
                            }
                            _ => (8, false, false, 8, false),
                        }
                    }
                    _ => (8, false, false, 8, false),
                };

                if let Some(mc) = hint.mem_dst {
                    let r = mc.region_idx as usize;
                    if dst_writes {
                        written[r] = true;
                    } else {
                        read[r] = true;
                        if !dst_dyn {
                            if let Some(off) = mc.const_off {
                                for k in 0..(dst_bytes as u32) {
                                    let boff = off.saturating_add(k);
                                    direct_read_offs[r].push(boff);
                                }
                            }
                        }
                    }
                    if dst_dyn {
                        has_non_const[r] = true;
                    } else if let Some(off) = mc.const_off {
                        let end = (off as u64) + dst_bytes;
                        max_end[r] = max_end[r].max(end);
                    } else if let Some(end) = proven_dyn_end(
                        &b.nodes,
                        &b.assumptions,
                        &b.steps,
                        &mc,
                        dst_bytes,
                        reg_const_lens[r],
                        self.m3.is_some() && dst_writes,
                    ) {
                        max_end[r] = max_end[r].max(end);
                    } else {
                        has_non_const[r] = true;
                    }
                }
                if let Some(mc) = hint.mem_src {
                    let r = mc.region_idx as usize;
                    read[r] = true;
                    if src_dyn {
                        has_non_const[r] = true;
                    } else if let Some(off) = mc.const_off {
                        max_end[r] = max_end[r].max((off as u64) + src_bytes);
                        for k in 0..(src_bytes as u32) {
                            let boff = off.saturating_add(k);
                            direct_read_offs[r].push(boff);
                        }
                    } else if let Some(end) = proven_dyn_end(
                        &b.nodes,
                        &b.assumptions,
                        &b.steps,
                        &mc,
                        src_bytes,
                        reg_const_lens[r],
                        false,
                    ) {
                        max_end[r] = max_end[r].max(end);
                    } else {
                        has_non_const[r] = true;
                    }
                }
            }

            match &b.term {
                OwnedTermCert::Jcc { .. } => {
                    func_has_branch = true;
                }
                OwnedTermCert::Rep(rep) => {
                    let rep_bytes = decode_at_rip(self.code_base, self.code, cur_rip)
                        .ok()
                        .and_then(|(inst, _)| match inst {
                            X86Inst::RepMovs { width } | X86Inst::RepStos { width } => {
                                Some(width.byte_len() as u64)
                            }
                            _ => None,
                        });
                    if let Some(mc) = rep.src_mem {
                        let r = mc.region_idx as usize;
                        read[r] = true;
                        if !matches!(func.regions[r].default_class, RegionDefault::PubUnknown) {
                            need_all_offs[r] = true;
                        }
                        if let (Some(bl), Some(off)) = (rep_bytes, mc.const_off) {
                            max_end[r] = max_end[r].max((off as u64) + bl);
                        } else if let Some(end) = rep_bytes.and_then(|bl| {
                            proven_dyn_end(
                                &b.nodes,
                                &rep.body_hyps,
                                &rep.body_steps,
                                &mc,
                                bl,
                                reg_const_lens[r],
                                false,
                            )
                        }) {
                            max_end[r] = max_end[r].max(end);
                        } else {
                            has_non_const[r] = true;
                        }
                    }
                    if let Some(mc) = rep.dst_mem {
                        let r = mc.region_idx as usize;
                        written[r] = true;
                        if let (Some(bl), Some(off)) = (rep_bytes, mc.const_off) {
                            max_end[r] = max_end[r].max((off as u64) + bl);
                        } else if let Some(end) = rep_bytes.and_then(|bl| {
                            proven_dyn_end(
                                &b.nodes,
                                &rep.body_hyps,
                                &rep.body_steps,
                                &mc,
                                bl,
                                reg_const_lens[r],
                                true,
                            )
                        }) {
                            max_end[r] = max_end[r].max(end);
                        } else {
                            has_non_const[r] = true;
                        }
                    }
                }
                OwnedTermCert::Call(cc) => {
                    written[cc.push_mem.region_idx as usize] = true;
                    let sub_callee = &self.postorder_callees[cc.callee_idx as usize].base;
                    let sub_summary = self.callee_usage_summary.get(&(cc.callee_idx as usize));
                    if let Some((sub_hb, _)) = sub_summary {
                        if *sub_hb {
                            func_has_branch = true;
                        }
                    } else {
                        func_has_branch = true;
                    }
                    for (sub_cr, bind) in cc.region_binds.iter().enumerate() {
                        let r = bind.caller_region_idx as usize;
                        let sub_reg = sub_callee.regions[sub_cr];
                        if region_is_writable_exec(sub_reg.kind) {
                            written[r] = true;
                        }
                        if sub_cr < 3 {
                            continue;
                        }
                        if let Some((_, sub_needed)) = sub_summary {
                            match sub_needed.get(sub_cr) {
                                Some(Some(sub_offs)) => {
                                    if !sub_offs.is_empty() {
                                        read[r] = true;
                                        if let Some(sub_off) = bind.const_sub_off {
                                            for &o in sub_offs {
                                                let mo = sub_off.saturating_add(o);
                                                direct_read_offs[r].push(mo);
                                                sub_needed_offs[r].push(mo);
                                            }
                                        } else {
                                            need_all_offs[r] = true;
                                            sub_need_all_offs[r] = true;
                                        }
                                    }
                                }
                                _ => {
                                    read[r] = true;
                                    need_all_offs[r] = true;
                                    sub_need_all_offs[r] = true;
                                }
                            }
                        } else {
                            read[r] = true;
                            need_all_offs[r] = true;
                            sub_need_all_offs[r] = true;
                        }
                        if let (Some(sub_off), SymNode::Const(sub_len)) = (
                            bind.const_sub_off,
                            sub_callee.func_nodes[sub_reg.len_node as usize],
                        ) {
                            if sub_len > 0 {
                                let end = (sub_off as u64).saturating_add(sub_len);
                                max_end[r] = max_end[r].max(end);
                            }
                        } else if let Some(sub_off) = bind.const_sub_off {
                            let bounded = reg_const_lens[r].and_then(|rl| {
                                let cl_m = *cc.callee_node_map.get(sub_reg.len_node as usize)?;
                                let ub = proven_node_const_ub(
                                    &b.nodes,
                                    &b.assumptions,
                                    &b.steps,
                                    cl_m,
                                    rl,
                                )?;
                                let end = (sub_off as u64).saturating_add(ub);
                                (end <= rl).then_some(end)
                            });
                            if let Some(end) = bounded {
                                if end > 0 {
                                    max_end[r] = max_end[r].max(end);
                                }
                            } else {
                                has_non_const[r] = true;
                            }
                        } else if bind.sub_off_node.is_some() {
                            let bounded = reg_const_lens[r].and_then(|rl| {
                                let ub = proven_node_const_ub(
                                    &b.nodes,
                                    &b.assumptions,
                                    &b.steps,
                                    bind.sub_end_add_node,
                                    rl,
                                )?;
                                (ub <= rl).then_some(ub)
                            });
                            if let Some(end) = bounded {
                                if end > 0 {
                                    max_end[r] = max_end[r].max(end);
                                }
                            } else {
                                has_non_const[r] = true;
                            }
                        } else {
                            has_non_const[r] = true;
                        }
                    }
                }
                OwnedTermCert::Hlt(hlt) if hlt.irq.is_some() => {
                    for flag in &mut written {
                        *flag = true;
                    }
                    for flag in &mut has_non_const {
                        *flag = true;
                    }
                    for flag in &mut need_all_offs {
                        *flag = true;
                    }
                    for flag in &mut sub_need_all_offs {
                        *flag = true;
                    }
                    func_has_branch = true;
                }
                _ => {}
            }
        }

        // For M2 `RegionDefault::PubUnknown` regions `r >= 3`, non-overridden bytes are already
        // public (`PubUnknown`), so entry overrides are only needed when their values actually
        // constrain preconditions/postconditions/exits, fold a branch/trap/Rep, or are requested
        // by a sub-callee. Stripping bulk data overrides (e.g. SHA-256/Poly1305/AEAD buffers)
        // lets all call sites share one cached certificate.
        let has_any_pub_unk = self.m2.is_some()
            && func.alt_exit.is_none()
            && (3..nr).any(|r| matches!(func.regions[r].default_class, RegionDefault::PubUnknown));
        let ref_entry_vars: HashSet<u16> = if has_any_pub_unk {
            let fn_len = func.func_nodes.len();
            let mut live_n = vec![false; fn_len];
            for &c in &func.postconditions {
                for_each_constraint_root(c, |root| {
                    if let Some(s) = live_n.get_mut(root as usize) {
                        *s = true;
                    }
                });
            }
            for &b in &func.exit_core.regs {
                if let AbsByte::PubExpr { node, .. } = b {
                    if let Some(s) = live_n.get_mut(node as usize) {
                        *s = true;
                    }
                }
            }
            for ov in &func.exit_overrides {
                if let AbsByte::PubExpr { node, .. } = ov.val {
                    if let Some(s) = live_n.get_mut(node as usize) {
                        *s = true;
                    }
                }
            }
            for i in (0..fn_len).rev() {
                if !live_n[i] {
                    continue;
                }
                for_each_sym_node_child(func.func_nodes[i], |ch| {
                    if let Some(s) = live_n.get_mut(ch as usize) {
                        *s = true;
                    }
                });
            }
            let mut vars = HashSet::new();
            for (i, &is_live) in live_n.iter().enumerate() {
                if is_live {
                    if let SymNode::Var(vid) = func.func_nodes[i] {
                        vars.insert(vid);
                    }
                }
            }
            // Also mark any entry variable (`vid < num_func_vars`) actually consumed by a
            // safety/control-flow/call proof inside any block (mem bounds/addrs, branch conds,
            // div-valid, rep counts, callee args/preconds, ret postconds, ud2 proofs) — NOT
            // unused `func.preconditions` that Pass 1 opportunistically emitted for bulk data!
            fn for_each_rule_step(rule: ProofRule, mut f: impl FnMut(u16)) {
                match rule {
                    ProofRule::Premise { .. }
                    | ProofRule::EqRefl
                    | ProofRule::RingAddrId { .. } => {}
                    ProofRule::CopyStep { idx }
                    | ProofRule::EqSym { idx }
                    | ProofRule::NeSym { idx }
                    | ProofRule::SuccPredOrder { p_idx: idx, .. }
                    | ProofRule::SubEqAddIff { p_idx: idx }
                    | ProofRule::RdataFiniteCheck {
                        limit_step: idx, ..
                    } => f(idx),
                    ProofRule::EqTrans { idx1, idx2 }
                    | ProofRule::SubstConstraint {
                        c_idx: idx1,
                        eq_idx: idx2,
                    } => {
                        f(idx1);
                        f(idx2);
                    }
                    ProofRule::Congruence { eq1, eq2, eq3, feq } => {
                        for o in [eq1, eq2, eq3, feq].into_iter().flatten() {
                            f(o);
                        }
                    }
                    ProofRule::EvalConst { eq1, eq2, eq3 } => {
                        for o in [eq1, eq2, eq3].into_iter().flatten() {
                            f(o);
                        }
                    }
                    ProofRule::OrderBasic { p1, p2 } | ProofRule::BitwiseShiftMul { p1, p2 } => {
                        for o in [p1, p2].into_iter().flatten() {
                            f(o);
                        }
                    }
                    ProofRule::OverflowAndRegion { p1, p2, p3, p4 } => {
                        f(p1);
                        for o in [p2, p3, p4].into_iter().flatten() {
                            f(o);
                        }
                    }
                    ProofRule::AddSubOrder { p1, p2, p3 } => {
                        f(p1);
                        for o in [p2, p3].into_iter().flatten() {
                            f(o);
                        }
                    }
                    ProofRule::DisjointRule { p1, p2, p3, p4, p5 } => {
                        f(p1);
                        for o in [p2, p3, p4, p5].into_iter().flatten() {
                            f(o);
                        }
                    }
                    ProofRule::FlagBridge {
                        p_idx,
                        ule_a,
                        ule_b,
                    } => {
                        for o in [p_idx, ule_a, ule_b].into_iter().flatten() {
                            f(o);
                        }
                    }
                }
            }
            for blk in &func.blocks {
                let bn_len = blk.nodes.len();
                let bs_len = blk.steps.len();
                let mut b_live_n = vec![false; bn_len];
                let mut b_live_s = vec![false; bs_len];
                let mut s_work: Vec<u16> = Vec::new();
                let mark_n = |n: u16, ln: &mut [bool]| {
                    if let Some(s) = ln.get_mut(n as usize) {
                        *s = true;
                    }
                };
                let mark_s = |st: u16, ls: &mut [bool], sw: &mut Vec<u16>| {
                    if let Some(s) = ls.get_mut(st as usize) {
                        if !*s {
                            *s = true;
                            sw.push(st);
                        }
                    }
                };
                let mark_mc = |mc: uws_x86_ct::symbolic::step::MemAccessCert,
                               ln: &mut [bool],
                               ls: &mut [bool],
                               sw: &mut Vec<u16>| {
                    mark_n(mc.addr_node, ln);
                    mark_n(mc.off_node, ln);
                    mark_n(mc.wb_add_node, ln);
                    for st in [
                        mc.addr_eq_step,
                        mc.off_eq_step,
                        mc.no_ovf_step,
                        mc.bound_step,
                    ]
                    .into_iter()
                    .flatten()
                    {
                        mark_s(st, ls, sw);
                    }
                    if let Some(sr) = mc.sub_range {
                        if let Some(st) = sr.lo_step {
                            mark_s(st, ls, sw);
                        }
                        mark_s(sr.hi_step, ls, sw);
                    }
                    if let Some(iv) = mc.inv_val_cert {
                        mark_n(iv.val_node, ln);
                        for st in [iv.lo_step, iv.hi_step, iv.no_ovf_step]
                            .into_iter()
                            .flatten()
                        {
                            mark_s(st, ls, sw);
                        }
                    }
                };
                let mark_hint = |h: &uws_x86_ct::symbolic::step::InstCertHint,
                                 ln: &mut [bool],
                                 ls: &mut [bool],
                                 sw: &mut Vec<u16>| {
                    if let Some(mc) = h.mem_dst {
                        mark_mc(mc, ln, ls, sw);
                    }
                    if let Some(mc) = h.mem_src {
                        mark_mc(mc, ln, ls, sw);
                    }
                    if let Some(st) = h.aux_step {
                        mark_s(st, ls, sw);
                    }
                };
                for h in &blk.inst_hints {
                    mark_hint(h, &mut b_live_n, &mut b_live_s, &mut s_work);
                }
                match &blk.term {
                    OwnedTermCert::Jcc {
                        cond_node,
                        flag_eq_step,
                        ..
                    } => {
                        if let Some(n) = *cond_node {
                            mark_n(n, &mut b_live_n);
                        }
                        if let Some(st) = *flag_eq_step {
                            mark_s(st, &mut b_live_s, &mut s_work);
                        }
                    }
                    OwnedTermCert::Rep(rc) => {
                        mark_n(rc.rcx_hint.node, &mut b_live_n);
                        if let Some(st) = rc.rcx_hint.eq_step {
                            mark_s(st, &mut b_live_s, &mut s_work);
                        }
                        if let Some(mc) = rc.src_mem {
                            mark_n(mc.addr_node, &mut b_live_n);
                            mark_n(mc.off_node, &mut b_live_n);
                            mark_n(mc.wb_add_node, &mut b_live_n);
                        }
                        if let Some(mc) = rc.dst_mem {
                            mark_n(mc.addr_node, &mut b_live_n);
                            mark_n(mc.off_node, &mut b_live_n);
                            mark_n(mc.wb_add_node, &mut b_live_n);
                        }
                    }
                    OwnedTermCert::Call(cc) => {
                        mark_mc(cc.push_mem, &mut b_live_n, &mut b_live_s, &mut s_work);
                        for &vn in &cc.callee_var_subst {
                            mark_n(vn, &mut b_live_n);
                        }
                        for &st in &cc.callee_precond_proofs {
                            mark_s(st, &mut b_live_s, &mut s_work);
                        }
                        for rb in &cc.region_binds {
                            for st in [rb.base_eq_step, rb.end_no_ovf_step, rb.end_bound_step]
                                .into_iter()
                                .flatten()
                            {
                                mark_s(st, &mut b_live_s, &mut s_work);
                            }
                        }
                    }
                    OwnedTermCert::Ret(rc) => {
                        for &st in &rc.exit_postcond_proofs {
                            mark_s(st, &mut b_live_s, &mut s_work);
                        }
                        for st in rc
                            .exit_reg_eq_steps
                            .iter()
                            .chain(rc.exit_ov_eq_steps.iter())
                            .copied()
                            .flatten()
                        {
                            mark_s(st, &mut b_live_s, &mut s_work);
                        }
                    }
                    OwnedTermCert::Ud2Unreachable(ud) => {
                        mark_s(ud.false_step, &mut b_live_s, &mut s_work);
                        if let Some(st) = ud.alt_step {
                            mark_s(st, &mut b_live_s, &mut s_work);
                        }
                    }
                    OwnedTermCert::Fallthrough { last_hint, .. } => {
                        mark_hint(last_hint, &mut b_live_n, &mut b_live_s, &mut s_work);
                    }
                    OwnedTermCert::Jmp(_) | OwnedTermCert::Iretq(_) | OwnedTermCert::Hlt(_) => {}
                }
                while let Some(si) = s_work.pop() {
                    if let Some(vs) = blk.steps.get(si as usize) {
                        for_each_constraint_root(vs.out, |root| {
                            mark_n(root, &mut b_live_n);
                        });
                        for_each_rule_step(vs.rule, |ch_s| {
                            mark_s(ch_s, &mut b_live_s, &mut s_work);
                        });
                    }
                }
                for i in (0..bn_len).rev() {
                    if !b_live_n[i] {
                        continue;
                    }
                    for_each_sym_node_child(blk.nodes[i], |ch| {
                        mark_n(ch, &mut b_live_n);
                    });
                }
                for (i, &is_live) in b_live_n.iter().enumerate() {
                    if is_live {
                        if let SymNode::Var(vid) = blk.nodes[i] {
                            if vid < func.num_func_vars {
                                vars.insert(vid);
                            }
                        }
                    }
                }
            }
            vars
        } else {
            HashSet::new()
        };
        let exit_has_const_ret = (0..8)
            .all(|k| matches!(func.exit_core.regs[k], AbsByte::Const(_)))
            || (16..24).all(|k| matches!(func.exit_core.regs[k], AbsByte::Const(_)));

        // Do not shrink a region's `tight_len` when `postconditions` reference its `base_node`
        // or symbolic `len_node` (e.g. `opt_slice_split` parsers like `TcpSegment::parse` that
        // read only header bytes `0..16` but return a sub-slice starting at offset `>= 20`).
        let alt_posts: &[Constraint] = func
            .alt_exit
            .as_ref()
            .map_or(&[], |ae| ae.postconditions.as_slice());
        if !func.postconditions.is_empty() || !alt_posts.is_empty() {
            let fn_len = func.func_nodes.len();
            let mut post_live = vec![false; fn_len];
            for &c in func.postconditions.iter().chain(alt_posts.iter()) {
                for_each_constraint_root(c, |root| {
                    if let Some(s) = post_live.get_mut(root as usize) {
                        *s = true;
                    }
                });
            }
            for i in (0..fn_len).rev() {
                if !post_live[i] {
                    continue;
                }
                for_each_sym_node_child(func.func_nodes[i], |ch| {
                    if let Some(s) = post_live.get_mut(ch as usize) {
                        *s = true;
                    }
                });
            }
            for r in 3..nr {
                let reg = func.regions[r];
                let base_used = post_live
                    .get(reg.base_node as usize)
                    .copied()
                    .unwrap_or(false);
                let sym_len_used = !matches!(
                    func.func_nodes.get(reg.len_node as usize),
                    Some(SymNode::Const(_))
                ) && post_live
                    .get(reg.len_node as usize)
                    .copied()
                    .unwrap_or(false);
                if base_used || sym_len_used {
                    has_non_const[r] = true;
                }
            }
        }

        if self.m3.is_some() {
            if let Some(ref m3_func) = certified.release {
                if m3_func.blocks.len() == func.blocks.len() {
                    let has_entry_pr = |r_idx: u8| {
                        m3_func
                            .entry_pub_ranges
                            .iter()
                            .any(|pr| pr.region_idx == r_idx)
                    };
                    let post_const_ub = |posts: &[Constraint], node: u16| -> Option<u64> {
                        let mut best: Option<u64> = None;
                        for c in posts {
                            let cand = match *c {
                                Constraint::Ule { a, b } if a == node => {
                                    match func.func_nodes.get(b as usize) {
                                        Some(&SymNode::Const(ub)) => Some(ub),
                                        _ => None,
                                    }
                                }
                                Constraint::Ult { a, b } if a == node => {
                                    match func.func_nodes.get(b as usize) {
                                        Some(&SymNode::Const(ub)) => Some(ub.saturating_sub(1)),
                                        _ => None,
                                    }
                                }
                                _ => None,
                            };
                            if let Some(u) = cand {
                                best = Some(best.map_or(u, |b| b.min(u)));
                            }
                        }
                        best
                    };
                    let orig_max_end = max_end.clone();
                    let mut mark_m3_pr =
                        |pr_opt: Option<(uws_x86_ct::symbolic::cert::PubMemRange, &[SymNode])>,
                         r_idx: u8,
                         mark_written: bool,
                         skip_unused_pos: bool,
                         off_ub_opt: Option<u64>,
                         len_ub_opt: Option<u64>| {
                            let r = r_idx as usize;
                            if r < nr {
                                if let Some((pr, nodes)) = pr_opt {
                                    let po_opt = match nodes.get(pr.off_node as usize) {
                                        Some(&SymNode::Const(po)) => Some(po),
                                        _ => off_ub_opt,
                                    };
                                    let pl_opt = match nodes.get(pr.len_node as usize) {
                                        Some(&SymNode::Const(pl)) => Some(pl),
                                        _ => len_ub_opt,
                                    };
                                    if let (Some(po), Some(pl)) = (po_opt, pl_opt) {
                                        if skip_unused_pos
                                            && !has_non_const[r]
                                            && (orig_max_end[r] > 0 || (po > 0 && po >= max_end[r]))
                                        {
                                            return;
                                        }
                                        if mark_written {
                                            written[r] = true;
                                        }
                                        if let Some(end) = po.checked_add(pl) {
                                            max_end[r] = max_end[r].max(end);
                                            return;
                                        }
                                    }
                                }
                                if mark_written {
                                    written[r] = true;
                                }
                                has_non_const[r] = true;
                            }
                        };
                    for pr in &m3_func.entry_pub_ranges {
                        mark_m3_pr(
                            Some((*pr, &func.func_nodes)),
                            pr.region_idx,
                            false,
                            true,
                            None,
                            None,
                        );
                    }
                    for pr in &m3_func.exit_pub_ranges {
                        mark_m3_pr(
                            Some((*pr, &func.func_nodes)),
                            pr.region_idx,
                            !has_entry_pr(pr.region_idx),
                            has_entry_pr(pr.region_idx),
                            None,
                            post_const_ub(&func.postconditions, pr.len_node),
                        );
                    }
                    for pr in &m3_func.alt_exit_pub_ranges {
                        let alt_ub = func
                            .alt_exit
                            .as_ref()
                            .and_then(|ae| post_const_ub(&ae.postconditions, pr.len_node));
                        mark_m3_pr(
                            Some((*pr, &func.func_nodes)),
                            pr.region_idx,
                            !has_entry_pr(pr.region_idx),
                            has_entry_pr(pr.region_idx),
                            None,
                            alt_ub,
                        );
                    }
                    for (bi, mb) in m3_func.blocks.iter().enumerate() {
                        let b = &func.blocks[bi];
                        for pr in &mb.entry_pub_ranges {
                            let cap = reg_const_lens
                                .get(pr.region_idx as usize)
                                .copied()
                                .flatten()
                                .unwrap_or(u32::MAX as u64);
                            let off_ub = (!matches!(
                                b.nodes.get(pr.off_node as usize),
                                Some(&SymNode::Const(_))
                            ))
                            .then(|| {
                                proven_node_const_ub(
                                    &b.nodes,
                                    &b.assumptions,
                                    &b.steps,
                                    pr.off_node,
                                    cap,
                                )
                            })
                            .flatten();
                            let len_ub = (!matches!(
                                b.nodes.get(pr.len_node as usize),
                                Some(&SymNode::Const(_))
                            ))
                            .then(|| {
                                proven_node_const_ub(
                                    &b.nodes,
                                    &b.assumptions,
                                    &b.steps,
                                    pr.len_node,
                                    cap,
                                )
                            })
                            .flatten();
                            let has_off = matches!(
                                b.nodes.get(pr.off_node as usize),
                                Some(&SymNode::Const(_))
                            ) || off_ub.is_some();
                            let has_len = matches!(
                                b.nodes.get(pr.len_node as usize),
                                Some(&SymNode::Const(_))
                            ) || len_ub.is_some();
                            let sum_end_ub = if !(has_off && has_len) {
                                let has_no_ovf = b
                                    .assumptions
                                    .iter()
                                    .chain(b.steps.iter().map(|st| &st.out))
                                    .any(|c| {
                                        matches!(
                                            *c,
                                            Constraint::NoOverflowAdd { a, b: bb }
                                                if (a == pr.off_node && bb == pr.len_node)
                                                    || (a == pr.len_node && bb == pr.off_node)
                                        )
                                    });
                                if has_no_ovf {
                                    b.nodes.iter().enumerate().find_map(|(ei, sn)| {
                                        if let SymNode::AluVal {
                                            bin_op: AluOp::Add,
                                            w: Width::W64,
                                            a,
                                            b: bb,
                                            cf_in: AbsFlagPub::Const(false),
                                        } = *sn
                                        {
                                            if (a == pr.off_node && bb == pr.len_node)
                                                || (a == pr.len_node && bb == pr.off_node)
                                            {
                                                return proven_node_const_ub(
                                                    &b.nodes,
                                                    &b.assumptions,
                                                    &b.steps,
                                                    ei as u16,
                                                    cap,
                                                );
                                            }
                                        }
                                        None
                                    })
                                } else {
                                    None
                                }
                            } else {
                                None
                            };
                            if let Some(end_ub) = sum_end_ub {
                                let synth_pr = uws_x86_ct::symbolic::cert::PubMemRange {
                                    region_idx: pr.region_idx,
                                    off_node: u16::MAX,
                                    len_node: u16::MAX,
                                };
                                mark_m3_pr(
                                    Some((synth_pr, &b.nodes)),
                                    pr.region_idx,
                                    !has_entry_pr(pr.region_idx),
                                    has_entry_pr(pr.region_idx),
                                    Some(0),
                                    Some(end_ub),
                                );
                            } else {
                                mark_m3_pr(
                                    Some((*pr, &b.nodes)),
                                    pr.region_idx,
                                    !has_entry_pr(pr.region_idx),
                                    has_entry_pr(pr.region_idx),
                                    off_ub,
                                    len_ub,
                                );
                            }
                        }
                        for w in &mb.term_releases {
                            if let uws_x86_ct::symbolic::cert::ReleaseWitness::MemSlice {
                                region_idx,
                                ..
                            } = *w
                            {
                                mark_m3_pr(None, region_idx, true, false, None, None);
                            }
                        }
                        if let Some(ref cc) = mb.call_cert {
                            for w in &cc.pre_releases {
                                if let uws_x86_ct::symbolic::cert::ReleaseWitness::MemSlice {
                                    region_idx,
                                    ..
                                } = *w
                                {
                                    mark_m3_pr(None, region_idx, true, false, None, None);
                                }
                            }
                        }
                        for ic in &mb.inst_certs {
                            for w in &ic.releases {
                                if let uws_x86_ct::symbolic::cert::ReleaseWitness::MemSlice {
                                    region_idx,
                                    ..
                                } = *w
                                {
                                    mark_m3_pr(None, region_idx, true, false, None, None);
                                }
                            }
                        }
                    }
                }
            }
        }

        let refs: Vec<RegionRefinement> = (0..nr)
            .map(|r| {
                let tight_len = if has_non_const[r] {
                    None
                } else {
                    Some(max_end[r])
                };
                let is_m2_pub_unk_reg = has_any_pub_unk
                    && r >= 3
                    && matches!(func.regions[r].default_class, RegionDefault::PubUnknown)
                    && !sub_need_all_offs[r];
                let is_m3_non_pub_reg = self.m3.is_some()
                    && !matches!(func.regions[r].default_class, RegionDefault::PubUnknown);
                let needed_pub_offs = if !read[r] || (!func_has_branch && !is_m3_non_pub_reg) {
                    Some(Vec::new())
                } else if is_m2_pub_unk_reg
                    && !(exit_has_const_ret && !need_all_offs[r] && direct_read_offs[r].len() <= 16)
                {
                    let mut offs = std::mem::take(&mut sub_needed_offs[r]);
                    for ov in &func.entry_overrides {
                        if (ov.region_idx as usize) == r {
                            if let AbsByte::PubExpr { node, .. } = ov.val {
                                if let Some(SymNode::Var(vid)) = func.func_nodes.get(node as usize)
                                {
                                    if ref_entry_vars.contains(vid) {
                                        offs.push(ov.off);
                                    }
                                }
                            }
                        }
                    }
                    offs.sort_unstable();
                    offs.dedup();
                    Some(offs)
                } else if need_all_offs[r] {
                    None
                } else {
                    let mut offs = std::mem::take(&mut direct_read_offs[r]);
                    offs.sort_unstable();
                    offs.dedup();
                    Some(offs)
                };
                RegionRefinement {
                    written: written[r],
                    tight_len,
                    needed_pub_offs,
                }
            })
            .collect();
        (func_has_branch, refs)
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) fn build_call_term_secrecy(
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
        target: u64,
        inst_len: usize,
        loop_scope: Option<u16>,
        ancestors: &mut Vec<(Option<u16>, u64, Option<BlockEntrySnap>)>,
        slots: &mut Vec<BlockSlot>,
        ret_sites: &mut Vec<RetSite>,
        pre_releases: Vec<ReleaseWitness>,
        pre_call_cur_var: u16,
        cur_prs: &mut Vec<PubMemRange>,
        term_pub_range_ops: &mut Vec<uws_x86_ct::symbolic::cert::PubRangeOp>,
    ) -> Result<(OwnedCallCert, Option<OwnedCallReleaseCert>), String> {
        let fallthrough = core.rip.wrapping_add(inst_len as u64);
        let rsp_raw = raw_word_node_w64(dag, &core.regs, REG_RSP)
            .ok_or_else(|| format!("{fn_name}: Call with non-public RSP at 0x{:x}", core.rip))?;
        let rsp_hint = PubOpHint {
            node: rsp_raw,
            eq_step: None,
        };
        let new_rsp_raw_node = dag.addr_offset(rsp_raw, 0u64.wrapping_sub(8));
        let (new_rsp_node, new_rsp_eq_step) = ctx.normalize_node(dag, new_rsp_raw_node);

        let push_addr = MemAddr {
            base: Some(REG_RSP),
            index: None,
            disp: -8,
            rip_rel: false,
        };
        let mut push_mem = ctx
            .prove_mem_access(
                dag,
                regions,
                self.rdata_base,
                self.rdata,
                &core.regs,
                push_addr,
                fallthrough,
                Width::W64,
                false,
            )
            .ok_or_else(|| format!("{fn_name}: Call push OOB at 0x{:x}", core.rip))?;
        push_mem.addr_eq_step = if new_rsp_node == push_mem.addr_node {
            None
        } else {
            Some(
                ctx.prove_eq(dag, new_rsp_node, push_mem.addr_node)
                    .ok_or_else(|| format!("{fn_name}: Call new_rsp != push_mem.addr_node"))?,
            )
        };
        let c_off_ret = push_mem.const_off.ok_or_else(|| {
            format!(
                "{fn_name}: Call push non-constant stack offset at 0x{:x}",
                core.rip
            )
        })?;
        let s_hr = push_mem.region_idx;

        let mut ov_buf = alloc_override_buf();
        let mut ov_len = cur_ovs.len();
        ov_buf[..ov_len].copy_from_slice(cur_ovs);
        let aw_ret = uws_x86_ct::symbolic::step::word_from_const_u64(fallthrough);
        if !write_mem_abs_exec(
            &dag.nodes,
            dag.num_vars,
            regions,
            &[],
            &ctx.steps,
            self.rdata_base,
            self.rdata,
            &mut ov_buf,
            &mut ov_len,
            Width::W64,
            aw_ret,
            &push_mem,
        ) {
            return Err(format!(
                "{fn_name}: Call write_mem_abs_exec failed at 0x{:x}",
                core.rip
            ));
        }
        let mut post_push_core = *core;
        write_reg_local(
            &mut post_push_core.regs,
            REG_RSP,
            Width::W64,
            true,
            abs_word_from_node(new_rsp_node),
        );
        post_push_core.rip = target;
        let post_push_ovs = ov_buf[..ov_len].to_vec();

        let target_sym = self.sym_name(target);
        if target_sym.contains("panicking") || target_sym.contains("rust_begin_unwind") {
            let dbg_regs: Vec<String> = [0u8, 1, 2, 6, 12, 14]
                .iter()
                .map(|&r| {
                    let w = read_reg_local(&core.regs, r, Width::W64, true);
                    format!("r{r}={:?}", w.bytes[0])
                })
                .collect();
            let dbg_assumps: Vec<_> = ctx
                .steps
                .iter()
                .filter(|s| matches!(s.rule, ProofRule::Premise { .. }))
                .map(|s| s.out)
                .collect();
            return Err(format!(
                "{fn_name} @ 0x{:x} -> reachable panic call to {target_sym} | regs=[{}] | assumps={:?} | nodes[55..]={:?}",
                core.rip,
                dbg_regs.join(", "),
                dbg_assumps,
                &dag.nodes[55.min(dag.nodes.len())..]
            ));
        }

        // Synthesize (or reuse cached) callee `OwnedFuncCert` + `CallCert` bindings!
        if self.m3.is_some() {
            if !cur_prs.is_empty() {
                let mut pr_ridxs: Vec<u8> = cur_prs.iter().map(|p| p.region_idx).collect();
                pr_ridxs.sort_unstable();
                pr_ridxs.dedup();
                for ridx in pr_ridxs {
                    if regions
                        .get(ridx as usize)
                        .is_some_and(|r| matches!(r.kind, RegionKind::StackFrame))
                    {
                        super::secrecy_pub_ranges::try_synthesize_b4b_promote_adjacent_ovs_symbolic(
                            dag,
                            ctx,
                            regions,
                            cur_ovs,
                            cur_prs,
                            term_pub_range_ops,
                            ridx,
                        );
                        if cur_prs.iter().filter(|p| p.region_idx == ridx).count() >= 2 {
                            super::secrecy_pub_ranges::try_synthesize_b4a_merge_region_symbolic(
                                dag,
                                ctx,
                                regions,
                                pre_call_cur_var,
                                cur_prs,
                                term_pub_range_ops,
                                ridx,
                            );
                        }
                        continue;
                    }
                    super::secrecy_pub_ranges::try_synthesize_b4b_promote_adjacent_ovs(
                        dag,
                        ctx,
                        regions,
                        cur_ovs,
                        cur_prs,
                        term_pub_range_ops,
                        ridx,
                    );
                }
            }
            if cur_prs.len() >= 2 {
                super::secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                    dag,
                    ctx,
                    regions,
                    pre_call_cur_var,
                    cur_prs,
                    term_pub_range_ops,
                );
            }
            let read_stack_slot = |dag: &mut SymDag, slot: u32| -> Option<u16> {
                let arg_off = c_off_ret
                    .checked_add(8)
                    .and_then(|sp| sp.checked_add(slot))?;
                let mut b8 = [AbsByte::Secret; 8];
                for k in 0..8u32 {
                    b8[k as usize] =
                        uws_ct_dag::dag::lookup_override_local(cur_ovs, s_hr, arg_off + k)?;
                }
                match b8[0] {
                    AbsByte::PubExpr { node, byte_idx: 0 }
                        if (1..8).all(|k| {
                            b8[k]
                                == AbsByte::PubExpr {
                                    node,
                                    byte_idx: k as u8,
                                }
                        }) =>
                    {
                        Some(node)
                    }
                    AbsByte::Const(_) if (0..8).all(|k| matches!(b8[k], AbsByte::Const(_))) => {
                        let mut v = 0u64;
                        for k in 0..8 {
                            if let AbsByte::Const(c) = b8[k] {
                                v |= (c as u64) << (8 * k);
                            }
                        }
                        Some(dag.const_u64(v))
                    }
                    _ => None,
                }
            };
            let stack_slot_0x20 = read_stack_slot(dag, 0x20);
            let reg_pairs: [(u8, Option<u16>); 4] = [
                (REG_RCX, raw_word_node_w64(dag, &core.regs, REG_RDX)),
                (REG_RDX, raw_word_node_w64(dag, &core.regs, REG_R8)),
                (REG_R8, raw_word_node_w64(dag, &core.regs, REG_R9)),
                (REG_R9, stack_slot_0x20),
            ];
            let mut ptr_cands: Vec<(u16, u64, Option<u16>)> = Vec::new();
            let mut push_cand = |dag: &SymDag, pn: u16, len_opt: Option<u16>| {
                let min_len = len_opt
                    .and_then(|ln| dag.eval_ground_u64(ln))
                    .filter(|&v| (1..8).contains(&v))
                    .unwrap_or(8);
                ptr_cands.push((pn, min_len, len_opt));
            };
            for (r, len_opt) in reg_pairs {
                if let Some(pn) = raw_word_node_w64(dag, &core.regs, r) {
                    push_cand(dag, pn, len_opt);
                }
            }
            let stack_slots = [
                0x20u32, 0x28, 0x30, 0x38, 0x40, 0x48, 0x50, 0x58, 0x60, 0x68, 0x70, 0x78, 0x80,
            ];
            for (si, &slot) in stack_slots.iter().enumerate() {
                if let Some(pn) = read_stack_slot(dag, slot) {
                    let len_opt = if si + 1 < stack_slots.len() {
                        read_stack_slot(dag, stack_slots[si + 1])
                    } else {
                        None
                    };
                    push_cand(dag, pn, len_opt);
                }
            }
            let mut promoted_ptr_ov = false;
            for (pn, min_len, len_opt) in ptr_cands {
                let sn = dag.nodes.len();
                let ss = ctx.steps.len();
                if let Some((hr, Some(c_off), _)) = classify_caller_ptr(dag, ctx, regions, pn) {
                    if regions.get(hr as usize).is_some_and(|reg| {
                        region_uses_overrides_exec(reg.kind)
                            && !reg.is_dma
                            && matches!(
                                reg.default_class,
                                RegionDefault::Secret | RegionDefault::StridedSecretRanges { .. }
                            )
                    }) {
                        promoted_ptr_ov |=
                            super::secrecy_pub_ranges::try_synthesize_b4b_promote_from_off(
                                dag,
                                ctx,
                                regions,
                                cur_ovs,
                                cur_prs,
                                term_pub_range_ops,
                                hr,
                                c_off as u64,
                                min_len,
                            );
                        if matches!(regions[hr as usize].kind, RegionKind::StackFrame) {
                            if let Some(win_len) = len_opt
                                .and_then(|ln| {
                                    dag.eval_ground_u64(ln)
                                        .or_else(|| ctx.tight_const_max_of(dag, ln))
                                })
                                .filter(|&v| (1..=4096).contains(&v))
                            {
                                let win_off = c_off as u64;
                                if let Some(win_hi) = win_off.checked_add(win_len) {
                                    let mut eff_hi = win_hi;
                                    let mut win_pr_cnt = 0usize;
                                    for pr in cur_prs.iter() {
                                        if pr.region_idx == hr {
                                            if let (Some(po), Some(pl)) = (
                                                dag.eval_ground_u64(pr.off_node),
                                                dag.eval_ground_u64(pr.len_node),
                                            ) {
                                                if po >= win_off && po < win_hi {
                                                    win_pr_cnt += 1;
                                                    eff_hi = eff_hi.max(po.saturating_add(pl));
                                                }
                                            }
                                        }
                                    }
                                    let eff_len = eff_hi.saturating_sub(win_off);
                                    if win_pr_cnt >= 2 && eff_len <= 4096 {
                                        let _ = super::secrecy_pub_ranges::try_synthesize_b4_cover_window(
                                            dag,
                                            ctx,
                                            regions,
                                            pre_call_cur_var,
                                            cur_ovs,
                                            cur_prs,
                                            term_pub_range_ops,
                                            hr,
                                            win_off,
                                            eff_len,
                                        );
                                    }
                                }
                            }
                        }
                    }
                } else {
                    ctx.rollback_to(dag, ss, sn);
                }
            }
            if promoted_ptr_ov && cur_prs.len() >= 2 {
                super::secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                    dag,
                    ctx,
                    regions,
                    pre_call_cur_var,
                    cur_prs,
                    term_pub_range_ops,
                );
            }
            if target_sym == "memcpy" || target_sym.ends_with("::memcpy") {
                if let (Some(src_n), Some(len_n)) = (
                    raw_word_node_w64(dag, &post_push_core.regs, REG_RDX),
                    raw_word_node_w64(dag, &post_push_core.regs, REG_R8),
                ) {
                    if let Some(win_len) = dag.eval_ground_u64(len_n) {
                        if (1..=4096).contains(&win_len) {
                            let sn = dag.nodes.len();
                            let ss = ctx.steps.len();
                            if let Some((hr, Some(c_off), None)) =
                                classify_caller_ptr(dag, ctx, regions, src_n)
                            {
                                if regions
                                    .get(hr as usize)
                                    .is_some_and(|r| matches!(r.kind, RegionKind::StackFrame))
                                {
                                    let _ =
                                        super::secrecy_pub_ranges::try_synthesize_b4_cover_window(
                                            dag,
                                            ctx,
                                            regions,
                                            pre_call_cur_var,
                                            cur_ovs,
                                            cur_prs,
                                            term_pub_range_ops,
                                            hr,
                                            c_off as u64,
                                            win_len,
                                        );
                                }
                            } else {
                                ctx.rollback_to(dag, ss, sn);
                            }
                        }
                    }
                }
            }
            self.pending_entry_pub_ranges.clear();
        }
        let (
            post_callee_idx,
            callee_var_subst,
            callee_node_map,
            callee_precond_proofs,
            ret_addr_const_node,
            entry_reg_eq_steps,
            entry_flag_eq_steps,
            entry_ov_eq_steps,
            region_binds,
        ) = self
            .synthesize_or_bind_callee(
                fn_name,
                regions,
                dag,
                ctx,
                &post_push_core,
                &post_push_ovs,
                cur_prs,
                target,
                fallthrough,
                s_hr,
                c_off_ret,
            )
            .map_err(|e| format!("{fn_name} @ 0x{:x} -> {e}", core.rip))?;

        let callee_num_func_vars = self.postorder_callees[post_callee_idx].base.num_func_vars;
        let callee_num_exit_vars = self.postorder_callees[post_callee_idx].base.num_exit_vars;
        let callee_efn = self.postorder_callees[post_callee_idx]
            .base
            .entry_func_node_len as usize;
        let callee_func_nodes = self.postorder_callees[post_callee_idx]
            .base
            .func_nodes
            .clone();
        let extra_exit_vars = (callee_num_exit_vars - callee_num_func_vars) as usize;
        let mut callee_exit_var_nodes = Vec::with_capacity(extra_exit_vars);
        let mut full_cal_vs = callee_var_subst.clone();
        for _ in 0..extra_exit_vars {
            let fv = dag.alloc_var();
            fresh_vars.push(FreshVarDecl::Unconstrained);
            let fvn = dag.var(fv);
            callee_exit_var_nodes.push(fvn);
            full_cal_vs.push(fvn);
        }
        let mut full_cal_nm = callee_node_map.clone();
        let mut callee_exit_node_map =
            Vec::with_capacity(callee_func_nodes.len().saturating_sub(callee_efn));
        let mut full_emb_cache: Option<Vec<u16>> = None;
        for &sn in &callee_func_nodes[callee_efn..] {
            let mapped_n = match sn {
                SymNode::Var(v) => full_cal_vs[v as usize],
                SymNode::Const(c) => dag.const_u64(c),
                _ => {
                    let full_emb = match &full_emb_cache {
                        Some(v) => v,
                        None => full_emb_cache.insert(embed_nodes_into_dag(
                            &callee_func_nodes,
                            callee_func_nodes.len(),
                            &full_cal_vs,
                            dag,
                        )?),
                    };
                    full_emb[callee_efn + callee_exit_node_map.len()]
                }
            };
            callee_exit_node_map.push(mapped_n);
            full_cal_nm.push(mapped_n);
        }

        let callee_regions = self.postorder_callees[post_callee_idx].base.regions.clone();
        let pri_exit_core = self.postorder_callees[post_callee_idx].base.exit_core;
        let pri_exit_ovs = self.postorder_callees[post_callee_idx]
            .base
            .exit_overrides
            .clone();
        let pri_posts = self.postorder_callees[post_callee_idx]
            .base
            .postconditions
            .clone();
        let alt_exit_opt = self.postorder_callees[post_callee_idx]
            .base
            .alt_exit
            .clone();

        let pri_mapped_posts: Vec<Constraint> = pri_posts
            .iter()
            .map(|c| map_constraint_exec(*c, &full_cal_nm))
            .collect();
        let alt_mapped_posts_vec: Option<Vec<Constraint>> = alt_exit_opt.as_ref().map(|alt_ex| {
            alt_ex
                .postconditions
                .iter()
                .map(|c| map_constraint_exec(*c, &full_cal_nm))
                .collect()
        });

        let m3_callee_alt_untouched = if self.m3.is_some() {
            self.postorder_callees[post_callee_idx]
                .release
                .as_ref()
                .expect("M3 mode callee missing release overlay")
                .alt_exit_untouched_regions
        } else {
            0u64
        };
        let (mut m3_cc_opt, pri_prs, alt_prs_opt) = if self.m3.is_some() {
            let m3_callee = self.postorder_callees[post_callee_idx]
                .release
                .as_ref()
                .expect("M3 mode callee missing release overlay");
            let m3_callee_entry = m3_callee.entry_pub_ranges.clone();
            let m3_callee_exit = m3_callee.exit_pub_ranges.clone();
            let m3_callee_alt_exit = m3_callee.alt_exit_pub_ranges.clone();
            let (m3_cc, pri_p, alt_p) = super::secrecy_calls::synthesize_call_secrecy_transfers(
                fn_name,
                dag,
                ctx,
                regions,
                &self.postorder_callees[post_callee_idx].base,
                &m3_callee_entry,
                &m3_callee_exit,
                &m3_callee_alt_exit,
                m3_callee_alt_untouched,
                &pri_mapped_posts,
                alt_mapped_posts_vec.as_deref(),
                &full_cal_nm,
                &region_binds,
                cur_ovs,
                &post_push_ovs,
                pre_call_cur_var,
                cur_prs,
                pre_releases,
                term_pub_range_ops,
            )?;
            (Some(m3_cc), pri_p, alt_p)
        } else {
            (None, Vec::new(), None)
        };

        if self.m3.is_some() {
            for (cr, c_reg) in callee_regions.iter().enumerate() {
                let hr = region_binds[cr].caller_region_idx;
                if region_is_writable_exec(c_reg.kind)
                    && regions
                        .get(hr as usize)
                        .is_some_and(|reg| region_uses_overrides_exec(reg.kind))
                {
                    let cl_m = full_cal_nm[c_reg.len_node as usize];
                    if let (Some(c_off), Some(const_cl)) =
                        (region_binds[cr].const_sub_off, dag.const_of(cl_m))
                    {
                        if const_cl <= 4096 {
                            let max_rem = u32::MAX.saturating_sub(c_off);
                            let wipe_len = (const_cl.min(max_rem as u64)) as u32;
                            for k in 0..wipe_len {
                                self.current_fn_written_offs.insert((hr, c_off + k));
                            }
                            continue;
                        }
                    }
                    if let Some(slot) = self.current_fn_written_sym_regions.get_mut(hr as usize) {
                        *slot = true;
                    }
                }
            }
        }

        let build_ret_state = |dag: &mut SymDag,
                               ctx: &mut ProofCtx,
                               ex_core: SymCoreState,
                               ex_ovs: &[TrackedMemByte],
                               ex_posts: &[Constraint],
                               untouched_callee_regions: u64|
         -> (
            SymCoreState,
            Vec<TrackedMemByte>,
            Vec<CalleeMemTransfer>,
            Vec<Constraint>,
        ) {
            let mut res_regs = [AbsByte::Secret; 128];
            for ri in 0..128 {
                res_regs[ri] = match ex_core.regs[ri] {
                    AbsByte::Secret => AbsByte::Secret,
                    AbsByte::Const(c) => AbsByte::Const(c),
                    AbsByte::Param(slot) => post_push_core.regs[slot as usize],
                    AbsByte::CallerXmm(_) => AbsByte::Secret,
                    AbsByte::PubExpr { node: cn, byte_idx } => AbsByte::PubExpr {
                        node: full_cal_nm[cn as usize],
                        byte_idx,
                    },
                };
            }
            let map_ef = |f: AbsFlag| -> AbsFlag {
                match f {
                    AbsFlag::Secret => AbsFlag::Secret,
                    AbsFlag::Const(b) => AbsFlag::Const(b),
                    AbsFlag::Sym(cn) => AbsFlag::Sym(full_cal_nm[cn as usize]),
                }
            };
            let res_flags = SymFlags {
                cf: map_ef(ex_core.flags.cf),
                pf: map_ef(ex_core.flags.pf),
                af: map_ef(ex_core.flags.af),
                zf: map_ef(ex_core.flags.zf),
                sf: map_ef(ex_core.flags.sf),
                of: map_ef(ex_core.flags.of),
                df: map_ef(ex_core.flags.df),
                if_flag: map_ef(ex_core.flags.if_flag),
            };

            let mut res_ovs = post_push_ovs.clone();
            for (cr, c_reg) in callee_regions.iter().enumerate() {
                if cr < 64 && ((untouched_callee_regions >> cr) & 1) != 0 {
                    continue;
                }
                let bind = region_binds[cr];
                let hr = bind.caller_region_idx;
                if region_is_writable_exec(c_reg.kind)
                    && region_uses_overrides_exec(regions[hr as usize].kind)
                {
                    let cl_m = full_cal_nm[c_reg.len_node as usize];
                    if let (Some(c_off), Some(const_cl)) = (bind.const_sub_off, dag.const_of(cl_m))
                    {
                        let max_rem = u32::MAX.saturating_sub(c_off);
                        let wipe_len = (const_cl.min(max_rem as u64)) as u32;
                        wipe_subrange_local(&mut res_ovs, hr, c_off, wipe_len);
                    } else {
                        let mut best_hi: u64 = (u32::MAX as u64) + 1;
                        if bind.const_sub_off.is_none() && bind.sub_off_node.is_some() {
                            for st in &ctx.steps {
                                if let Constraint::Ule { a, b } | Constraint::Eq { a, b } = st.out {
                                    if a == bind.sub_end_add_node {
                                        if let Some(cv) = dag.const_of(b) {
                                            if cv < best_hi {
                                                best_hi = cv;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if best_hi <= (u32::MAX as u64) {
                            wipe_subrange_local(&mut res_ovs, hr, 0, best_hi as u32);
                        } else {
                            res_ovs.retain(|ov| ov.region_idx != hr);
                        }
                    }
                }
            }

            let mut exit_mem_transfers = Vec::new();
            for (oi, cov) in ex_ovs.iter().enumerate() {
                let c_reg = callee_regions[cov.region_idx as usize];
                if !region_uses_overrides_exec(c_reg.kind)
                    || matches!(cov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
                {
                    continue;
                }
                let bind = region_binds[cov.region_idx as usize];
                let Some(c_off) = bind.const_sub_off else {
                    continue;
                };
                let cl_m = full_cal_nm[c_reg.len_node as usize];
                let off_n = dag.const_u64(cov.off as u64);
                if let Some(bs) = ctx.prove_ult(dag, off_n, cl_m) {
                    if let Some(caller_off) = c_off.checked_add(cov.off) {
                        let mapped_val = match cov.val {
                            AbsByte::Secret => AbsByte::Secret,
                            AbsByte::Const(c) => AbsByte::Const(c),
                            AbsByte::PubExpr { node: cn, byte_idx } => AbsByte::PubExpr {
                                node: full_cal_nm[cn as usize],
                                byte_idx,
                            },
                            AbsByte::Param(_) | AbsByte::CallerXmm(_) => unreachable!(),
                        };
                        uws_ct_dag::dag::set_override_local(
                            &mut res_ovs,
                            bind.caller_region_idx,
                            caller_off,
                            mapped_val,
                        );
                        exit_mem_transfers.push(CalleeMemTransfer {
                            callee_exit_ov_idx: oi as u16,
                            bound_step: Some(bs),
                        });
                    }
                }
            }

            let res_core = SymCoreState {
                regs: res_regs,
                flags: res_flags,
                rip: fallthrough,
            };
            let mapped_posts: Vec<Constraint> = ex_posts
                .iter()
                .map(|c| map_constraint_exec(*c, &full_cal_nm))
                .collect();
            (res_core, res_ovs, exit_mem_transfers, mapped_posts)
        };

        let (res_core, res_ovs, exit_mem_transfers, mapped_posts) =
            build_ret_state(dag, ctx, pri_exit_core, &pri_exit_ovs, &pri_posts, 0);

        let mut pri_prs = pri_prs;
        let mut post_call_ops: Vec<uws_x86_ct::symbolic::cert::PubRangeOp> = Vec::new();
        if self.m3.is_some() && !pri_prs.is_empty() {
            let mut pr_ridxs: Vec<u8> = pri_prs.iter().map(|p| p.region_idx).collect();
            pr_ridxs.sort_unstable();
            pr_ridxs.dedup();
            let cur_v = dag.num_vars;
            for ridx in pr_ridxs {
                if regions
                    .get(ridx as usize)
                    .is_some_and(|r| matches!(r.kind, RegionKind::StackFrame))
                {
                    continue;
                }
                super::secrecy_pub_ranges::try_synthesize_b4b_promote_adjacent_ovs(
                    dag,
                    ctx,
                    regions,
                    &res_ovs,
                    &mut pri_prs,
                    &mut post_call_ops,
                    ridx,
                );
            }
            if pri_prs.len() >= 2 {
                super::secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                    dag,
                    ctx,
                    regions,
                    cur_v,
                    &mut pri_prs,
                    &mut post_call_ops,
                );
            }
        }
        let (mut ret_edge, ret_edge_ranges) = self
            .resolve_or_explore_edge_with_extra_hyps_ops_secrecy(
                fn_name,
                num_func_vars,
                ret_addr_node,
                func_nodes,
                regions,
                dag,
                assumptions,
                ctx,
                None,
                &mapped_posts,
                &res_core,
                &res_ovs,
                loop_scope,
                ancestors,
                slots,
                ret_sites,
                &mut pri_prs,
                self.m3.is_some().then_some((&mut post_call_ops, false)),
                None,
            )?;
        if let Some(ref mut m3_cc) = m3_cc_opt {
            m3_cc.ret_edge_ranges = ret_edge_ranges;
            m3_cc.post_call_pub_range_ops = post_call_ops;
        }
        let ret_w0 = slots[ret_edge.target_block as usize].widen_patches.len();

        let alt_ret = if let Some(alt_ex) = alt_exit_opt {
            let (alt_core, alt_ovs, alt_transfers, alt_posts) = build_ret_state(
                dag,
                ctx,
                alt_ex.exit_core,
                &alt_ex.exit_overrides,
                &alt_ex.postconditions,
                m3_callee_alt_untouched,
            );
            let mut alt_prs: Vec<PubMemRange> = alt_prs_opt.unwrap_or_default();
            self.alt_ret_no_widen_slot = Some(ret_edge.target_block);
            let mut alt_post_call_ops: Vec<uws_x86_ct::symbolic::cert::PubRangeOp> = Vec::new();
            if self.m3.is_some() && !alt_prs.is_empty() {
                let mut pr_ridxs: Vec<u8> = alt_prs.iter().map(|p| p.region_idx).collect();
                pr_ridxs.sort_unstable();
                pr_ridxs.dedup();
                let cur_v = dag.num_vars;
                for ridx in pr_ridxs {
                    if regions
                        .get(ridx as usize)
                        .is_some_and(|r| matches!(r.kind, RegionKind::StackFrame))
                    {
                        continue;
                    }
                    super::secrecy_pub_ranges::try_synthesize_b4b_promote_adjacent_ovs(
                        dag,
                        ctx,
                        regions,
                        &alt_ovs,
                        &mut alt_prs,
                        &mut alt_post_call_ops,
                        ridx,
                    );
                }
                if alt_prs.len() >= 2 {
                    super::secrecy_pub_ranges::try_synthesize_b4a_merge_all(
                        dag,
                        ctx,
                        regions,
                        cur_v,
                        &mut alt_prs,
                        &mut alt_post_call_ops,
                    );
                }
            }
            let (alt_edge, alt_edge_ranges) = self
                .resolve_or_explore_edge_with_extra_hyps_ops_secrecy(
                    fn_name,
                    num_func_vars,
                    ret_addr_node,
                    func_nodes,
                    regions,
                    dag,
                    assumptions,
                    ctx,
                    None,
                    &alt_posts,
                    &alt_core,
                    &alt_ovs,
                    loop_scope,
                    ancestors,
                    slots,
                    ret_sites,
                    &mut alt_prs,
                    self.m3.is_some().then_some((&mut alt_post_call_ops, false)),
                    None,
                )?;
            let ret_patches: Vec<DiamondPatch> =
                slots[ret_edge.target_block as usize].widen_patches[ret_w0..].to_vec();
            for p in &ret_patches {
                apply_diamond_patch(&mut ret_edge, p);
                if let Some(ref mut m3_cc) = m3_cc_opt {
                    apply_diamond_patch_secrecy_edges(&mut m3_cc.ret_edge_ranges, p);
                }
            }
            if let Some(ref mut m3_cc) = m3_cc_opt {
                m3_cc.alt_ret_edge_ranges = alt_edge_ranges;
                m3_cc.alt_post_call_pub_range_ops = alt_post_call_ops;
            }
            Some(OwnedAltCallRet {
                exit_mem_transfers: alt_transfers,
                callee_exit_var_nodes: callee_exit_var_nodes.clone(),
                callee_exit_node_map: callee_exit_node_map.clone(),
                ret_edge: alt_edge,
            })
        } else {
            None
        };

        Ok((
            OwnedCallCert {
                callee_idx: post_callee_idx as u16,
                rsp_hint,
                new_rsp_raw_node,
                new_rsp_node,
                new_rsp_eq_step,
                push_mem,
                ret_addr_const_node,
                ret_addr_eq_step: None,
                callee_var_subst,
                callee_node_map,
                callee_precond_proofs,
                entry_reg_eq_steps,
                entry_flag_eq_steps,
                entry_ov_eq_steps,
                region_binds,
                exit_mem_transfers,
                callee_exit_var_nodes,
                callee_exit_node_map,
                ret_edge,
                alt_ret,
            },
            m3_cc_opt,
        ))
    }
}
