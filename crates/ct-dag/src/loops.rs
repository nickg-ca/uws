//! General abstract-interpretation loop header widening and `rep movs`/`rep stos`
//! synthesis helpers for M1–M3 certificates.
//!
//! Loop headers are synthesized purely algebraically by comparing the first-entry
//! symbolic state (`BlockEntrySnap`) at `header_rip` against the back-edge state
//! (`back_*`), classifying unchanged GPRs, synchronized constant-stride affine GPRs,
//! and general changed public GPRs (`HeaderVarKind`), and inferring candidate relational
//! bounds verified at both entry and back-edge. Any non-inductive candidate assumption,
//! register byte, flag, or override is monotonically dropped during fixpoint exploration
//! in `explorer.rs`.

use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlag, AbsFlagPub, AbsWord, Constraint, MemRegionSpec, SymFlags,
    SymNode, TrackedMemByte, VerifiedStep, constraint_eq_exec,
};
use uws_x86_ct::symbolic::step::SymCoreState;

use super::dag::{
    ProofCtx, SymDag, abs_word_from_node, lookup_override_local, raw_word_node_w64,
    raw_word_node_w64_from_word, write_reg_local,
};

/// Threshold up to which concrete-count `rep movs` / `rep stos` instructions are
/// unrolled step-by-step (preserving byte-exact overrides), while symbolic or larger
/// counts use an inductive single-block `RepCert` invariant.
pub const CONCRETE_REP_UNROLL_LIMIT: u64 = 64;

/// Classification of how a `rep movs` / `rep stos` terminator should be certified.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RepStrategy {
    ConcreteCount(u64),
    Inductive { elem_width: Width },
}

impl RepStrategy {
    pub fn choose(concrete_rcx: Option<u64>, elem_width: Width) -> Self {
        match concrete_rcx {
            Some(n) if n <= CONCRETE_REP_UNROLL_LIMIT => RepStrategy::ConcreteCount(n),
            _ => RepStrategy::Inductive { elem_width },
        }
    }
}

/// Snapshot of symbolic block-entry state at the first visit to `rip` within a loop scope.
#[derive(Clone, Debug)]
pub struct BlockEntrySnap {
    pub rip: u64,
    pub dag: SymDag,
    pub assumptions: Vec<Constraint>,
    pub steps: Vec<VerifiedStep>,
    pub core: SymCoreState,
    pub ovs: Vec<TrackedMemByte>,
    pub prs: Vec<uws_x86_ct::symbolic::cert::PubMemRange>,
}

/// Witness rule describing how each fresh loop-header variable (`outer_vars .. num_vars`)
/// is instantiated on entry (`Const(1)` or `src_reg`) and on inductive back-edges
/// (`v + 1` or `src_reg`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderVarKind {
    /// Universal loop iteration counter `v_iter` (`1` on iter-1 entry from `b_orig`,
    /// `v_iter + 1` on inductive back-edge from inside `H`).
    IterCount,
    /// General public 64-bit register value `v_reg` instantiated from `reg` on every edge.
    RegVal { reg: u8 },
    /// General public zero-extended 32-bit register value (`bytes 4..8 == Const(0)`).
    RegVal32 { reg: u8 },
    /// General public 8-bit register value (`byte 0` only, leaving bytes `1..8` unconstrained).
    RegVal8 { reg: u8 },
    /// Stack-spilled 64-bit public induction variable at `(region_idx = 0, off..off+8)`.
    StackSlot { off: u32 },
    /// Stack-spilled sub-word (`width` in `{1, 2, 4}`) public local at `(region_idx = 0, off..off+width)`.
    StackSlotBytes { off: u32, width: u8 },
}

/// Newly synthesized inductive header block entry signature at `core.rip`.
#[derive(Clone, Debug)]
pub struct SynthesizedHeader {
    pub outer_vars: u16,
    pub header_vars: Vec<HeaderVarKind>,
    pub dag: SymDag,
    pub assumptions: Vec<Constraint>,
    pub core: SymCoreState,
    pub ovs: Vec<TrackedMemByte>,
    pub prs: Vec<uws_x86_ct::symbolic::cert::PubMemRange>,
}

/// Recursively import `node` from `src_dag` into `dst_dag` iff every `SymNode::Var(v)`
/// referenced in its cone has `v < outer_num_vars`.
pub fn try_import_outer_node(
    src_dag: &SymDag,
    node: u16,
    outer_num_vars: u16,
    dst_dag: &mut SymDag,
) -> Option<u16> {
    let mut memo: Vec<Option<Option<u16>>> = vec![None; src_dag.nodes.len()];
    import_rec(src_dag, node, outer_num_vars, dst_dag, &mut memo)
}

fn import_flag_pub(
    src_dag: &SymDag,
    fp: AbsFlagPub,
    outer_num_vars: u16,
    dst_dag: &mut SymDag,
    memo: &mut [Option<Option<u16>>],
) -> Option<AbsFlagPub> {
    match fp {
        AbsFlagPub::Const(b) => Some(AbsFlagPub::Const(b)),
        AbsFlagPub::Sym(n) => Some(AbsFlagPub::Sym(import_rec(
            src_dag,
            n,
            outer_num_vars,
            dst_dag,
            memo,
        )?)),
    }
}

fn import_flag(
    src_dag: &SymDag,
    af: AbsFlag,
    outer_num_vars: u16,
    dst_dag: &mut SymDag,
    memo: &mut [Option<Option<u16>>],
) -> Option<AbsFlag> {
    match af {
        AbsFlag::Secret => Some(AbsFlag::Secret),
        AbsFlag::Const(b) => Some(AbsFlag::Const(b)),
        AbsFlag::Sym(n) => Some(AbsFlag::Sym(import_rec(
            src_dag,
            n,
            outer_num_vars,
            dst_dag,
            memo,
        )?)),
    }
}

fn import_byte_pub(
    src_dag: &SymDag,
    bp: AbsBytePub,
    outer_num_vars: u16,
    dst_dag: &mut SymDag,
    memo: &mut [Option<Option<u16>>],
) -> Option<AbsBytePub> {
    match bp {
        AbsBytePub::Const(c) => Some(AbsBytePub::Const(c)),
        AbsBytePub::SymByte { node, byte_idx } => Some(AbsBytePub::SymByte {
            node: import_rec(src_dag, node, outer_num_vars, dst_dag, memo)?,
            byte_idx,
        }),
    }
}

fn import_rec(
    src_dag: &SymDag,
    node: u16,
    outer_num_vars: u16,
    dst_dag: &mut SymDag,
    memo: &mut [Option<Option<u16>>],
) -> Option<u16> {
    let idx = node as usize;
    if idx >= src_dag.nodes.len() {
        return None;
    }
    if let Some(cached) = memo[idx] {
        return cached;
    }
    let res = match src_dag.nodes[idx] {
        SymNode::Var(v) => {
            if v < outer_num_vars && v < dst_dag.num_vars {
                Some(dst_dag.var(v))
            } else {
                None
            }
        }
        SymNode::Const(c) => Some(dst_dag.const_u64(c)),
        SymNode::AluVal {
            bin_op,
            w,
            a,
            b,
            cf_in,
        } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            let mb = import_rec(src_dag, b, outer_num_vars, dst_dag, memo)?;
            let mcf = import_flag_pub(src_dag, cf_in, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.intern(SymNode::AluVal {
                bin_op,
                w,
                a: ma,
                b: mb,
                cf_in: mcf,
            }))
        }
        SymNode::UnaryVal { un_op, w, a } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.unary_val(w, un_op, ma))
        }
        SymNode::ShiftVal { sh_op, w, a, cnt } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            let mc = import_rec(src_dag, cnt, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.shift_val(w, sh_op, ma, mc))
        }
        SymNode::DoubleShiftVal {
            left,
            w,
            dst,
            src,
            cnt,
        } => {
            let md = import_rec(src_dag, dst, outer_num_vars, dst_dag, memo)?;
            let ms = import_rec(src_dag, src, outer_num_vars, dst_dag, memo)?;
            let mc = import_rec(src_dag, cnt, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.dshift_val(left, w, md, ms, mc))
        }
        SymNode::SignExt { src_w, dst_w, a } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.sign_ext(src_w, dst_w, ma))
        }
        SymNode::CqoVal { w, a } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.cqo_val(w, ma))
        }
        SymNode::MulLo { signed, w, a, b } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            let mb = import_rec(src_dag, b, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.mul_lo(w, signed, ma, mb))
        }
        SymNode::MulHi { signed, w, a, b } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            let mb = import_rec(src_dag, b, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.mul_hi(w, signed, ma, mb))
        }
        SymNode::DivQuot {
            signed,
            w,
            lo,
            hi,
            div,
        } => {
            let mlo = import_rec(src_dag, lo, outer_num_vars, dst_dag, memo)?;
            let mhi = import_rec(src_dag, hi, outer_num_vars, dst_dag, memo)?;
            let mdiv = import_rec(src_dag, div, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.div_quot(signed, w, mlo, mhi, mdiv))
        }
        SymNode::DivRem {
            signed,
            w,
            lo,
            hi,
            div,
        } => {
            let mlo = import_rec(src_dag, lo, outer_num_vars, dst_dag, memo)?;
            let mhi = import_rec(src_dag, hi, outer_num_vars, dst_dag, memo)?;
            let mdiv = import_rec(src_dag, div, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.div_rem(signed, w, mlo, mhi, mdiv))
        }
        SymNode::BitSetVal { w, a, bit_off } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            let mb = import_rec(src_dag, bit_off, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.bit_set_val(w, ma, mb))
        }
        SymNode::SetccVal { cond } => {
            let mc = import_flag_pub(src_dag, cond, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.setcc_val(mc))
        }
        SymNode::LoadPub { addr, w } => {
            let ma = import_rec(src_dag, addr, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.load_pub(ma, w))
        }
        SymNode::AddrVal {
            base,
            index,
            scale,
            disp,
            mask,
        } => {
            let mb = match base {
                Some(b) => Some(import_rec(src_dag, b, outer_num_vars, dst_dag, memo)?),
                None => None,
            };
            let mix = match index {
                Some(ix) => Some(import_rec(src_dag, ix, outer_num_vars, dst_dag, memo)?),
                None => None,
            };
            Some(dst_dag.addr_val(mb, mix, scale, disp, mask))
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
            let bytes = [
                import_byte_pub(src_dag, b0, outer_num_vars, dst_dag, memo)?,
                import_byte_pub(src_dag, b1, outer_num_vars, dst_dag, memo)?,
                import_byte_pub(src_dag, b2, outer_num_vars, dst_dag, memo)?,
                import_byte_pub(src_dag, b3, outer_num_vars, dst_dag, memo)?,
                import_byte_pub(src_dag, b4, outer_num_vars, dst_dag, memo)?,
                import_byte_pub(src_dag, b5, outer_num_vars, dst_dag, memo)?,
                import_byte_pub(src_dag, b6, outer_num_vars, dst_dag, memo)?,
                import_byte_pub(src_dag, b7, outer_num_vars, dst_dag, memo)?,
            ];
            Some(dst_dag.pack_bytes(bytes))
        }
        SymNode::Ite { cond, t_val, f_val } => {
            let mc = import_flag_pub(src_dag, cond, outer_num_vars, dst_dag, memo)?;
            let mt = import_rec(src_dag, t_val, outer_num_vars, dst_dag, memo)?;
            let mf = import_rec(src_dag, f_val, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.ite(mc, mt, mf))
        }
        SymNode::AluFlag {
            bin_op,
            w,
            which,
            a,
            b,
            cf_in,
        } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            let mb = import_rec(src_dag, b, outer_num_vars, dst_dag, memo)?;
            let mcf = import_flag_pub(src_dag, cf_in, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.alu_flag(w, bin_op, which, ma, mb, mcf))
        }
        SymNode::UnaryFlag { un_op, w, which, a } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.unary_flag(w, un_op, which, ma))
        }
        SymNode::ShiftFlag {
            sh_op,
            w,
            which,
            a,
            cnt,
        } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            let mc = import_rec(src_dag, cnt, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.shift_flag(w, sh_op, which, ma, mc))
        }
        SymNode::DoubleShiftFlag {
            left,
            w,
            which,
            dst,
            src,
            cnt,
        } => {
            let md = import_rec(src_dag, dst, outer_num_vars, dst_dag, memo)?;
            let ms = import_rec(src_dag, src, outer_num_vars, dst_dag, memo)?;
            let mc = import_rec(src_dag, cnt, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.dshift_flag(left, w, which, md, ms, mc))
        }
        SymNode::MulOvf { signed, w, a, b } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            let mb = import_rec(src_dag, b, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.mul_ovf(signed, w, ma, mb))
        }
        SymNode::BtCf { w, a, bit_off } => {
            let ma = import_rec(src_dag, a, outer_num_vars, dst_dag, memo)?;
            let mb = import_rec(src_dag, bit_off, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.bt_cf(w, ma, mb))
        }
        SymNode::CondCode {
            cc,
            cf,
            pf,
            zf,
            sf,
            of,
        } => {
            let mcf = import_flag(src_dag, cf, outer_num_vars, dst_dag, memo)?;
            let mpf = import_flag(src_dag, pf, outer_num_vars, dst_dag, memo)?;
            let mzf = import_flag(src_dag, zf, outer_num_vars, dst_dag, memo)?;
            let msf = import_flag(src_dag, sf, outer_num_vars, dst_dag, memo)?;
            let mof = import_flag(src_dag, of, outer_num_vars, dst_dag, memo)?;
            Some(dst_dag.intern(SymNode::CondCode {
                cc,
                cf: mcf,
                pf: mpf,
                zf: mzf,
                sf: msf,
                of: mof,
            }))
        }
    };
    memo[idx] = Some(res);
    res
}

fn abs_bytes_match_outer(
    snap_b: AbsByte,
    back_b: AbsByte,
    back_dag: &SymDag,
    outer_num_vars: u16,
    h_dag: &mut SymDag,
    snap_ctx: &mut ProofCtx,
) -> bool {
    match (snap_b, back_b) {
        (AbsByte::Const(c1), AbsByte::Const(c2)) => c1 == c2,
        (AbsByte::Param(p1), AbsByte::Param(p2)) => p1 == p2,
        (AbsByte::CallerXmm(p1), AbsByte::CallerXmm(p2)) => p1 == p2,
        (
            AbsByte::PubExpr {
                node: n1,
                byte_idx: i1,
            },
            AbsByte::PubExpr {
                node: n2,
                byte_idx: i2,
            },
        ) if i1 == i2 => {
            let Some(n2_h) = try_import_outer_node(back_dag, n2, outer_num_vars, h_dag) else {
                return false;
            };
            n1 == n2_h || snap_ctx.prove_eq(h_dag, n1, n2_h).is_some()
        }
        _ => false,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ChangedGpr {
    pub reg: u8,
    pub snap_node: u16,    // in `h_dag`
    pub snap_in_back: u16, // imported into `back_dag`
    pub back_node: u16,    // in `back_dag`
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AffineStride {
    Pos(u64),
    Neg(u64),
}

const MAX_ABS_STRIDE: u64 = 1u64 << 30;

/// Algebraically infer whether `cg.back_node == cg.snap_in_back + delta` in `back_ctx`
/// for some non-zero constant stride `delta`, without any hardcoded stride list.
fn infer_affine_stride(
    h_dag: &SymDag,
    back_dag: &mut SymDag,
    back_ctx: &mut ProofCtx,
    cg: ChangedGpr,
) -> Option<AffineStride> {
    let mut cand_deltas: Vec<u64> = Vec::new();
    let mut push_cand = |d: u64| {
        if d != 0
            && (d <= MAX_ABS_STRIDE || 0u64.wrapping_sub(d) <= MAX_ABS_STRIDE)
            && !cand_deltas.contains(&d)
        {
            cand_deltas.push(d);
        }
    };

    if let (Some(c0), Some(c1)) = (
        h_dag.eval_ground_u64(cg.snap_node),
        back_dag.eval_ground_u64(cg.back_node),
    ) {
        push_cand(c1.wrapping_sub(c0));
    }

    let (_, ds) = h_dag.as_base_plus_disp(cg.snap_node);
    let (_, db) = back_dag.as_base_plus_disp(cg.back_node);
    push_cand(db.wrapping_sub(ds));

    let (csn, _) = back_ctx.normalize_node(back_dag, cg.snap_in_back);
    let (cbn, _) = back_ctx.normalize_node(back_dag, cg.back_node);
    if let (Some(c0), Some(c1)) = (back_dag.eval_ground_u64(csn), back_dag.eval_ground_u64(cbn)) {
        push_cand(c1.wrapping_sub(c0));
    }
    let (_, ds_b) = back_dag.as_base_plus_disp(cg.snap_in_back);
    let (_, ds_norm) = back_dag.as_base_plus_disp(csn);
    let (_, db_norm) = back_dag.as_base_plus_disp(cbn);
    push_cand(db_norm.wrapping_sub(ds_b));
    push_cand(db_norm.wrapping_sub(ds_norm));

    for inspect_n in [cg.back_node, cbn] {
        if let Some(nd) = back_dag.nodes.get(inspect_n as usize).copied() {
            match nd {
                SymNode::AddrVal { disp, .. } => push_cand(disp),
                SymNode::AluVal {
                    bin_op: AluOp::Add,
                    b,
                    ..
                } => {
                    if let Some(c) = back_dag.const_of(b) {
                        push_cand(c);
                    }
                }
                SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    b,
                    ..
                } => {
                    if let Some(c) = back_dag.const_of(b) {
                        push_cand(0u64.wrapping_sub(c));
                    }
                }
                SymNode::UnaryVal {
                    un_op: UnaryOp::Inc,
                    ..
                } => push_cand(1),
                SymNode::UnaryVal {
                    un_op: UnaryOp::Dec,
                    ..
                } => push_cand(u64::MAX),
                _ => {}
            }
        }
    }

    for d in cand_deltas {
        let expected = back_dag.addr_offset(cg.snap_in_back, d);
        if back_ctx
            .prove_eq(back_dag, cg.back_node, expected)
            .is_some()
        {
            if d <= MAX_ABS_STRIDE {
                return Some(AffineStride::Pos(d));
            } else {
                return Some(AffineStride::Neg(0u64.wrapping_sub(d)));
            }
        }
    }
    None
}

/// Algebraically infer whether `target == base + d` (for a shared constant `0 < d <= MAX_ABS_STRIDE`)
/// holds simultaneously in both `back_ctx` and `snap_ctx`.
fn infer_shared_pos_offset(
    h_dag: &mut SymDag,
    snap_ctx: &mut ProofCtx,
    back_dag: &mut SymDag,
    back_ctx: &mut ProofCtx,
    base_snap: u16,
    base_back: u16,
    target_snap: u16,
    target_back: u16,
) -> Option<u64> {
    let mut cand_deltas: Vec<u64> = Vec::new();
    let push_cand = |cands: &mut Vec<u64>, d: u64| {
        if d > 0 && d <= MAX_ABS_STRIDE && !cands.contains(&d) {
            cands.push(d);
        }
    };

    if let (Some(c0), Some(c1)) = (
        back_dag.eval_ground_u64(base_back),
        back_dag.eval_ground_u64(target_back),
    ) {
        push_cand(&mut cand_deltas, c1.wrapping_sub(c0));
    }

    let (rb_b, db_b) = back_dag.as_base_plus_disp(base_back);
    let (rt_b, dt_b) = back_dag.as_base_plus_disp(target_back);
    if rb_b == rt_b {
        push_cand(&mut cand_deltas, dt_b.wrapping_sub(db_b));
    }

    if cand_deltas.is_empty() {
        let (nb, _) = back_ctx.normalize_node(back_dag, base_back);
        let (nt, _) = back_ctx.normalize_node(back_dag, target_back);
        let (rnb, dnb) = back_dag.as_base_plus_disp(nb);
        let (rnt, dnt) = back_dag.as_base_plus_disp(nt);
        if rnb == rnt {
            push_cand(&mut cand_deltas, dnt.wrapping_sub(dnb));
        }
    }

    for d in cand_deltas {
        let exp_b = back_dag.addr_offset(base_back, d);
        if back_ctx.prove_eq(back_dag, target_back, exp_b).is_some() {
            let exp_s = h_dag.addr_offset(base_snap, d);
            if snap_ctx.prove_eq(h_dag, target_snap, exp_s).is_some() {
                return Some(d);
            }
        }
    }
    None
}

/// If `snap_node` is `(rb + off0) + snap_disp` where `off0` is provably equal to a concrete
/// constant under `ctx` (e.g. `Sub(6, vp1) == 5` at exit of a prologue loop with `vp1 == 1`),
/// collapse it to `AddrOffset(rb, c + snap_disp)` (when `ctx.prove_eq` confirms equality).
fn simplify_snap_base_off(h_dag: &mut SymDag, ctx: &mut ProofCtx, snap_node: u16) -> u16 {
    if let Some((cand, _)) = ctx.simplify_base_off_eq(h_dag, snap_node) {
        return cand;
    }
    snap_node
}

fn build_base_plus_step(
    h_dag: &mut SymDag,
    snap_ctx: &ProofCtx,
    snap_node: u16,
    step_term: u16,
) -> u16 {
    let (raw_base, snap_disp) = match h_dag.nodes[snap_node as usize] {
        SymNode::UnaryVal {
            un_op: UnaryOp::Inc,
            w: Width::W64,
            a: inner,
        } => {
            let (rb, d_in) = h_dag.as_base_plus_disp(inner);
            (rb, d_in.wrapping_add(1))
        }
        _ => h_dag.as_base_plus_disp(snap_node),
    };
    if snap_disp < (1u64 << 62) {
        let off_term = if snap_disp == 0 {
            step_term
        } else {
            h_dag.addr_offset(step_term, snap_disp)
        };
        if let SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: rb0,
            b: off0,
            cf_in: AbsFlagPub::Const(false),
        } = h_dag.nodes[raw_base as usize]
        {
            // Keep `raw_base` intact when it is already a bounded integer sum (`< 2^32`)
            // whose split base `rb0` lacks a constant upper bound (e.g. `pos = cs_bytes + ...`
            // where `Ule(pos, total_rec)` holds on `pos`, not on `cs_bytes`).
            let keep_intact = snap_ctx
                .tight_const_max_of(h_dag, raw_base)
                .is_some_and(|m| m < (1u64 << 32))
                && snap_ctx.tight_const_max_of(h_dag, rb0).is_none();
            if !keep_intact {
                let sum_off = h_dag.alu_val(Width::W64, AluOp::Add, off0, off_term);
                return h_dag.alu_val(Width::W64, AluOp::Add, rb0, sum_off);
            }
        }
        h_dag.alu_val(Width::W64, AluOp::Add, raw_base, off_term)
    } else {
        h_dag.alu_val(Width::W64, AluOp::Add, snap_node, step_term)
    }
}

fn push_unique_constraint(list: &mut Vec<Constraint>, c: Constraint) {
    if !list.iter().any(|existing| constraint_eq_exec(*existing, c)) {
        list.push(c);
    }
}

fn unwrap_zext32_pack_bytes(dag: &SymDag, node: u16) -> u16 {
    match dag.nodes.get(node as usize).copied() {
        Some(SymNode::PackBytes {
            b0:
                AbsBytePub::SymByte {
                    node: x,
                    byte_idx: 0,
                },
            b1:
                AbsBytePub::SymByte {
                    node: n1,
                    byte_idx: 1,
                },
            b2:
                AbsBytePub::SymByte {
                    node: n2,
                    byte_idx: 2,
                },
            b3:
                AbsBytePub::SymByte {
                    node: n3,
                    byte_idx: 3,
                },
            b4: AbsBytePub::Const(0),
            b5: AbsBytePub::Const(0),
            b6: AbsBytePub::Const(0),
            b7: AbsBytePub::Const(0),
        }) if n1 == x && n2 == x && n3 == x => x,
        _ => node,
    }
}

fn collect_sub_bound_candidates(
    h_dag: &mut SymDag,
    back_dag: &mut SymDag,
    outer_num_vars: u16,
    op_b: u16,
    out: &mut Vec<(u16, u16, bool)>,
    from_latch: bool,
) {
    let mut push_pair = |ch: u16, cb: u16, is_latch: bool| {
        if let Some((_, existing_b, existing_l)) = out.iter_mut().find(|(eh, _, _)| *eh == ch) {
            if is_latch {
                *existing_b = cb;
                *existing_l = true;
            }
        } else {
            out.push((ch, cb, is_latch));
        }
    };

    if let Some(lh) = try_import_outer_node(back_dag, op_b, outer_num_vars, h_dag) {
        push_pair(lh, op_b, from_latch);
    }
    if let Some(nd) = back_dag
        .nodes
        .get(unwrap_zext32_pack_bytes(back_dag, op_b) as usize)
        .copied()
    {
        match nd {
            SymNode::Const(c) => {
                let neg_c = 0u64.wrapping_sub(c);
                if neg_c > 1 && neg_c <= MAX_ABS_STRIDE {
                    let ch = h_dag.const_u64(neg_c);
                    let cb = back_dag.const_u64(neg_c);
                    push_pair(ch, cb, from_latch);
                }
            }
            SymNode::UnaryVal {
                un_op: UnaryOp::Neg,
                w: Width::W64,
                a: inner_b,
            } => {
                if let Some(ih) = try_import_outer_node(back_dag, inner_b, outer_num_vars, h_dag) {
                    push_pair(ih, inner_b, from_latch);
                }
            }
            SymNode::MulLo {
                w: Width::W64,
                a: ma,
                b: mb,
                ..
            } => {
                if back_dag.const_of(mb).is_some() {
                    if let Some(qh) = try_import_outer_node(back_dag, ma, outer_num_vars, h_dag) {
                        push_pair(qh, ma, from_latch);
                    }
                } else if back_dag.const_of(ma).is_some() {
                    if let Some(qh) = try_import_outer_node(back_dag, mb, outer_num_vars, h_dag) {
                        push_pair(qh, mb, from_latch);
                    }
                }
            }
            SymNode::AddrVal {
                base: None,
                index: Some(ix),
                scale,
                disp: 0,
                mask: u64::MAX,
            } if scale >= 2 => {
                if let Some(qh) = try_import_outer_node(back_dag, ix, outer_num_vars, h_dag) {
                    push_pair(qh, ix, from_latch);
                }
            }
            SymNode::AluVal {
                bin_op: AluOp::And,
                w: Width::W64 | Width::W32,
                a: aa,
                b: ab,
                cf_in: AbsFlagPub::Const(false),
            } => {
                let xm = match (back_dag.const_of(aa), back_dag.const_of(ab)) {
                    (None, Some(m)) => Some((aa, m)),
                    (Some(m), None) => Some((ab, m)),
                    _ => None,
                };
                if let Some((xb, m)) = xm {
                    let sh = m.trailing_zeros() as u64;
                    if m != 0 && sh >= 1 && sh <= 3 {
                        if let Some(xh) = try_import_outer_node(back_dag, xb, outer_num_vars, h_dag)
                        {
                            let sh_h = h_dag.const_u64(sh);
                            let sh_b = back_dag.const_u64(sh);
                            let qh = h_dag.shift_val(Width::W64, ShiftOp::Shr, xh, sh_h);
                            let qb = back_dag.shift_val(Width::W64, ShiftOp::Shr, xb, sh_b);
                            push_pair(qh, qb, from_latch);
                        }
                    }
                }
            }
            SymNode::UnaryVal {
                un_op: UnaryOp::Inc | UnaryOp::Dec,
                w: Width::W64,
                a: inner_b,
            } if from_latch => {
                collect_sub_bound_candidates(h_dag, back_dag, outer_num_vars, inner_b, out, true);
            }
            SymNode::AddrVal {
                base: Some(ax),
                index: opt_iy,
                scale: 1,
                mask: u64::MAX,
                ..
            } if from_latch => {
                for op in [Some(ax), opt_iy].into_iter().flatten() {
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: sub_a,
                        b: sub_b,
                        cf_in: AbsFlagPub::Const(false),
                    }) = back_dag.nodes.get(op as usize).copied()
                    {
                        if back_dag.const_of(sub_a).is_some() {
                            if let Some(sh) =
                                try_import_outer_node(back_dag, sub_b, outer_num_vars, h_dag)
                            {
                                push_pair(sh, sub_b, true);
                            }
                        }
                    }
                }
            }
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: ax,
                b: ay,
                cf_in: AbsFlagPub::Const(false),
            } if from_latch => {
                for op in [ax, ay] {
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: sub_a,
                        b: sub_b,
                        cf_in: AbsFlagPub::Const(false),
                    }) = back_dag.nodes.get(op as usize).copied()
                    {
                        if back_dag.const_of(sub_a).is_some() {
                            if let Some(sh) =
                                try_import_outer_node(back_dag, sub_b, outer_num_vars, h_dag)
                            {
                                push_pair(sh, sub_b, true);
                            }
                        }
                    }
                }
            }
            SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: end_b,
                b: sub_b,
                cf_in: AbsFlagPub::Const(false),
            } if from_latch => {
                if back_dag.const_of(end_b).is_some() {
                    if let Some(sh) = try_import_outer_node(back_dag, sub_b, outer_num_vars, h_dag)
                    {
                        push_pair(sh, sub_b, true);
                    }
                } else if let Some(eh) =
                    try_import_outer_node(back_dag, end_b, outer_num_vars, h_dag)
                {
                    push_pair(eh, end_b, true);
                }
            }
            _ => {}
        }
    }
}

/// Collect unique comparison operand nodes from the most recent `FlagEq` latch step in `back_ctx`.
pub fn collect_latch_cmp_nodes(back_dag: &SymDag, back_ctx: &ProofCtx) -> Vec<u16> {
    let mut out = Vec::new();
    let mut push_node = |n: u16| {
        if !out.contains(&n) {
            out.push(n);
        }
    };
    let mut inspect_flag = |fn_id: u16| match back_dag.nodes.get(fn_id as usize).copied() {
        Some(SymNode::AluFlag { a, b, .. }) => {
            push_node(a);
            push_node(b);
        }
        Some(SymNode::UnaryFlag { a, .. }) => {
            push_node(a);
        }
        _ => {}
    };
    for step in back_ctx.steps.iter().rev() {
        if let Constraint::FlagEq { flag_node, .. } = step.out {
            match back_dag.nodes.get(flag_node as usize).copied() {
                Some(SymNode::AluFlag { .. }) | Some(SymNode::UnaryFlag { .. }) => {
                    inspect_flag(flag_node);
                }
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
            break;
        }
    }
    out
}

/// Select the primary induction GPR for `synthesize_loop_header`, prioritizing
/// affine GPRs that directly drive the loop latch comparison over boolean flags.
pub fn select_primary_affine_gpr(
    h_dag: &SymDag,
    back_dag: &SymDag,
    back_ctx: &ProofCtx,
    affine_gprs: &[(ChangedGpr, AffineStride)],
) -> Option<(ChangedGpr, AffineStride, u64)> {
    let latch_nodes = collect_latch_cmp_nodes(back_dag, back_ctx);
    let matches_direct = |cg: ChangedGpr| -> bool {
        let bn_gv = back_dag.eval_ground_u64(cg.back_node);
        latch_nodes.iter().any(|&ln| {
            ln == cg.back_node || (bn_gv.is_some() && back_dag.eval_ground_u64(ln) == bn_gv)
        })
    };
    let matches_next_step = |cg: ChangedGpr, st: AffineStride| -> bool {
        let AffineStride::Pos(s) = st else {
            return false;
        };
        if let Some(bv) = back_dag.eval_ground_u64(cg.back_node) {
            let next_v = bv.wrapping_add(s);
            latch_nodes
                .iter()
                .any(|&ln| back_dag.eval_ground_u64(ln) == Some(next_v))
        } else {
            let (bb, bd) = back_dag.as_base_plus_disp(cg.back_node);
            latch_nodes.iter().any(|&ln| {
                let (lb, ld) = back_dag.as_base_plus_disp(ln);
                lb == bb && ld == bd.wrapping_add(s)
            })
        }
    };
    let any_direct = affine_gprs
        .iter()
        .any(|&(cg, _)| cg.reg != 4 && matches_direct(cg));
    let any_next = !any_direct
        && affine_gprs
            .iter()
            .any(|&(cg, st)| cg.reg != 4 && matches_next_step(cg, st));

    let mut best: Option<(ChangedGpr, AffineStride, u64)> = None;
    for &(cg, st) in affine_gprs {
        if cg.reg == 4 {
            continue;
        }
        if (any_direct && !matches_direct(cg)) || (any_next && !matches_next_step(cg, st)) {
            continue;
        }
        let Some(c0) = h_dag.eval_ground_u64(cg.snap_node) else {
            continue;
        };
        if c0 >= (1u64 << 32) {
            continue;
        }
        match (st, best) {
            (AffineStride::Pos(1), None)
            | (AffineStride::Pos(1), Some((_, AffineStride::Neg(_), _))) => {
                best = Some((cg, st, c0));
            }
            (AffineStride::Neg(1), None) if c0 > 0 => best = Some((cg, st, c0)),
            _ => {}
        }
    }
    best
}

/// Synthesize a general inductive loop header block entry state at `snap.rip` by
/// comparing `snap` (first entry to `snap.rip` in the current loop scope) against
/// `back_*` (the back-edge state + branch hypothesis jumping back to `snap.rip`).
pub fn synthesize_loop_header(
    num_func_vars: u16,
    min_outer_vars: u16,
    prune_dead_assumps: bool,
    regions: &[MemRegionSpec],
    snap: &BlockEntrySnap,
    back_dag: &mut SymDag,
    back_ctx: &mut ProofCtx,
    back_core: &SymCoreState,
    back_ovs: &[TrackedMemByte],
    last_flag_consts: &[u64],
) -> Result<SynthesizedHeader, String> {
    synthesize_loop_header_with_killed(
        num_func_vars,
        min_outer_vars,
        prune_dead_assumps,
        regions,
        snap,
        back_dag,
        back_ctx,
        back_core,
        back_ovs,
        last_flag_consts,
        &[false; 16],
    )
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_loop_header_with_killed(
    num_func_vars: u16,
    min_outer_vars: u16,
    prune_dead_assumps: bool,
    regions: &[MemRegionSpec],
    snap: &BlockEntrySnap,
    back_dag: &mut SymDag,
    back_ctx: &mut ProofCtx,
    back_core: &SymCoreState,
    back_ovs: &[TrackedMemByte],
    last_flag_consts: &[u64],
    killed_regs: &[bool; 16],
) -> Result<SynthesizedHeader, String> {
    synthesize_loop_header_with_guards(
        num_func_vars,
        min_outer_vars,
        prune_dead_assumps,
        regions,
        snap,
        back_dag,
        back_ctx,
        back_core,
        back_ovs,
        &[],
        last_flag_consts,
        killed_regs,
        &[],
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_loop_header_with_guards(
    num_func_vars: u16,
    min_outer_vars: u16,
    prune_dead_assumps: bool,
    regions: &[MemRegionSpec],
    snap: &BlockEntrySnap,
    back_dag: &mut SymDag,
    back_ctx: &mut ProofCtx,
    back_core: &SymCoreState,
    back_ovs: &[TrackedMemByte],
    back_prs: &[uws_x86_ct::symbolic::cert::PubMemRange],
    last_flag_consts: &[u64],
    killed_regs: &[bool; 16],
    body_cmp_guards: &[(u8, u64)],
    is_m3: bool,
) -> Result<SynthesizedHeader, String> {
    let outer_num_vars = snap.dag.num_vars;
    if back_dag.num_vars < outer_num_vars {
        return Err(format!(
            "loop back-edge num_vars ({}) < header snap num_vars ({outer_num_vars})",
            back_dag.num_vars
        ));
    }
    let mut h_dag = snap.dag.clone();
    let mut snap_ctx = ProofCtx::with_existing_steps(snap.assumptions.clone(), snap.steps.clone());
    let mut h_assumptions = snap.assumptions.clone();
    let mut h_prs = snap.prs.clone();

    // 1. Preserve memory overrides identical in `snap` and `back` over `outer_num_vars`.
    let mut h_ovs = Vec::new();
    for ov in &snap.ovs {
        let back_v =
            lookup_override_local(back_ovs, ov.region_idx, ov.off).unwrap_or(AbsByte::Secret);
        if abs_bytes_match_outer(
            ov.val,
            back_v,
            back_dag,
            outer_num_vars,
            &mut h_dag,
            &mut snap_ctx,
        ) {
            h_ovs.push(*ov);
        }
    }

    // 2. Preserve unchanged registers and classify changed 64-bit public GPRs.
    let mut h_regs = [AbsByte::Secret; 128];
    let mut unchanged_gprs: Vec<(u8, u16, u16)> = Vec::new(); // `(reg, h_node, back_node)`
    let mut changed_gprs: Vec<ChangedGpr> = Vec::new();

    for reg in 0u8..16u8 {
        if killed_regs[reg as usize] && reg != super::dag::REG_RSP {
            continue;
        }
        let base = (reg as usize) * 8;
        let mut all_bytes_same = true;
        for k in 0..8 {
            if !abs_bytes_match_outer(
                snap.core.regs[base + k],
                back_core.regs[base + k],
                back_dag,
                outer_num_vars,
                &mut h_dag,
                &mut snap_ctx,
            ) {
                all_bytes_same = false;
                break;
            }
        }
        if all_bytes_same {
            for k in 0..8 {
                h_regs[base + k] = snap.core.regs[base + k];
            }
            if let Some(sn) = raw_word_node_w64(&mut h_dag, &snap.core.regs, reg) {
                if let Some(sn_b) = try_import_outer_node(&h_dag, sn, outer_num_vars, back_dag) {
                    unchanged_gprs.push((reg, sn, sn_b));
                }
            }
            continue;
        }

        let sn_opt = raw_word_node_w64(&mut h_dag, &snap.core.regs, reg);
        let bn_opt = raw_word_node_w64(back_dag, &back_core.regs, reg);
        if let (Some(sn), Some(bn)) = (sn_opt, bn_opt) {
            if let Some(bn_h) = try_import_outer_node(back_dag, bn, outer_num_vars, &mut h_dag) {
                if sn == bn_h || snap_ctx.prove_eq(&mut h_dag, sn, bn_h).is_some() {
                    write_reg_local(&mut h_regs, reg, Width::W64, true, abs_word_from_node(sn));
                    if let Some(sn_b) = try_import_outer_node(&h_dag, sn, outer_num_vars, back_dag)
                    {
                        unchanged_gprs.push((reg, sn, sn_b));
                    }
                    continue;
                }
            }
            if let Some(sn_b) = try_import_outer_node(&h_dag, sn, outer_num_vars, back_dag) {
                changed_gprs.push(ChangedGpr {
                    reg,
                    snap_node: sn,
                    snap_in_back: sn_b,
                    back_node: bn,
                });
                continue;
            }
        }

        for k in 0..8 {
            if abs_bytes_match_outer(
                snap.core.regs[base + k],
                back_core.regs[base + k],
                back_dag,
                outer_num_vars,
                &mut h_dag,
                &mut snap_ctx,
            ) {
                h_regs[base + k] = snap.core.regs[base + k];
            }
        }
    }

    let h_flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: match (snap.core.flags.df, back_core.flags.df) {
            (AbsFlag::Const(b1), AbsFlag::Const(b2)) if b1 == b2 => AbsFlag::Const(b1),
            _ => AbsFlag::Const(false),
        },
        if_flag: match (snap.core.flags.if_flag, back_core.flags.if_flag) {
            (AbsFlag::Const(b1), AbsFlag::Const(b2)) if b1 == b2 => AbsFlag::Const(b1),
            _ => AbsFlag::Secret,
        },
    };

    // 3. Classify each changed public GPR into affine constant-stride vs general public `RegVal`.
    let mut affine_gprs: Vec<(ChangedGpr, AffineStride)> = Vec::new();
    let mut non_affine_gprs: Vec<ChangedGpr> = Vec::new();
    for &cg in &changed_gprs {
        if let Some(st) = infer_affine_stride(&h_dag, back_dag, back_ctx, cg) {
            affine_gprs.push((cg, st));
        } else {
            non_affine_gprs.push(cg);
        }
    }

    let mut header_vars: Vec<HeaderVarKind> = Vec::new();
    let mut v_iter_opt: Option<u16> = None;
    let mut affine_gen_nodes: Vec<(ChangedGpr, AffineStride, u16, u16)> = Vec::new();

    // Primary induction register: a non-`rsp` GPR with a ground start `c0` and unit stride,
    // preferring registers that participate directly in the loop latch comparison.
    let primary = select_primary_affine_gpr(&h_dag, back_dag, back_ctx, &affine_gprs);

    if let Some((pcg, pst, pc0)) = primary {
        let vp = h_dag.alloc_var();
        header_vars.push(HeaderVarKind::RegVal { reg: pcg.reg });
        let vp_n = h_dag.var(vp);
        let pc0_h = h_dag.const_u64(pc0);
        let d_n = match pst {
            AffineStride::Pos(_) => {
                if pc0 == 0 {
                    vp_n
                } else {
                    h_dag.alu_val(Width::W64, AluOp::Sub, vp_n, pc0_h)
                }
            }
            AffineStride::Neg(_) => {
                if pc0 == 0 {
                    h_dag.unary_val(Width::W64, UnaryOp::Neg, vp_n)
                } else {
                    h_dag.alu_val(Width::W64, AluOp::Sub, pc0_h, vp_n)
                }
            }
        };
        v_iter_opt = Some(d_n);
        match pst {
            AffineStride::Pos(_) => {
                if pc0 > 0 {
                    push_unique_constraint(
                        &mut h_assumptions,
                        Constraint::Ule { a: pc0_h, b: vp_n },
                    );
                }
            }
            AffineStride::Neg(_) => {
                push_unique_constraint(&mut h_assumptions, Constraint::Ule { a: vp_n, b: pc0_h });
            }
        }
        for &(cg, st) in &affine_gprs {
            let (gen_n, step_term) = if cg.reg == pcg.reg {
                (vp_n, d_n)
            } else {
                match st {
                    AffineStride::Pos(s) => {
                        let snap_c = h_dag.eval_ground_u64(cg.snap_node);
                        if s == 1 && matches!(pst, AffineStride::Pos(_)) {
                            // `gen = snap + s * (vp - c0)`, folded as `base + (s*vp + (disp - s*c0))`
                            // so bounds on `vp` itself (`Ult(vp, lim)`) bound the offset directly.
                            let (raw_base, snap_disp) = match snap_c {
                                Some(c) => (None, c),
                                None => {
                                    let (rb, ds) = h_dag.as_base_plus_disp(cg.snap_node);
                                    (Some(rb), ds)
                                }
                            };
                            let rem = snap_disp.wrapping_sub(pc0.wrapping_mul(s));
                            let step_v = if s == 1 {
                                vp_n
                            } else {
                                let sn = h_dag.const_u64(s);
                                h_dag.mul_lo(Width::W64, false, vp_n, sn)
                            };
                            let step_term = if s == 1 {
                                d_n
                            } else {
                                let sn = h_dag.const_u64(s);
                                h_dag.mul_lo(Width::W64, false, d_n, sn)
                            };
                            let gn = if rem < (1u64 << 62) {
                                let off = if rem == 0 {
                                    step_v
                                } else {
                                    h_dag.addr_offset(step_v, rem)
                                };
                                match raw_base {
                                    None => off,
                                    Some(rb) => {
                                        if let SymNode::AluVal {
                                            bin_op: AluOp::Add,
                                            w: Width::W64,
                                            a: rb0,
                                            b: off0,
                                            cf_in: AbsFlagPub::Const(false),
                                        } = h_dag.nodes[rb as usize]
                                        {
                                            let so =
                                                h_dag.alu_val(Width::W64, AluOp::Add, off0, off);
                                            h_dag.alu_val(Width::W64, AluOp::Add, rb0, so)
                                        } else {
                                            h_dag.alu_val(Width::W64, AluOp::Add, rb, off)
                                        }
                                    }
                                }
                            } else {
                                h_dag.alu_val(Width::W64, AluOp::Add, cg.snap_node, step_term)
                            };
                            (gn, step_term)
                        } else {
                            let step_term = if s == 1 {
                                d_n
                            } else {
                                let sn = h_dag.const_u64(s);
                                h_dag.mul_lo(Width::W64, false, d_n, sn)
                            };
                            let gn = match snap_c {
                                Some(0) => step_term,
                                Some(c) => h_dag.addr_offset(step_term, c),
                                None => build_base_plus_step(
                                    &mut h_dag,
                                    &snap_ctx,
                                    cg.snap_node,
                                    step_term,
                                ),
                            };
                            (gn, step_term)
                        }
                    }
                    AffineStride::Neg(s) => {
                        let step_term = if s == 1 {
                            d_n
                        } else {
                            let sn = h_dag.const_u64(s);
                            h_dag.mul_lo(Width::W64, false, d_n, sn)
                        };
                        let gn = if s == 1 && h_dag.eval_ground_u64(cg.snap_node) == Some(0) {
                            h_dag.unary_val(Width::W64, UnaryOp::Neg, d_n)
                        } else if let Some(SymNode::AddrVal {
                            base: Some(rb),
                            index: None,
                            disp: c0,
                            mask: u64::MAX,
                            ..
                        }) = h_dag.nodes.get(cg.snap_node as usize).copied()
                        {
                            if c0 > 0 && c0 < (1u64 << 32) {
                                let c0_n = h_dag.const_u64(c0);
                                let off_n = h_dag.alu_val(Width::W64, AluOp::Sub, c0_n, step_term);
                                h_dag.alu_val(Width::W64, AluOp::Add, rb, off_n)
                            } else {
                                h_dag.alu_val(Width::W64, AluOp::Sub, cg.snap_node, step_term)
                            }
                        } else {
                            h_dag.alu_val(Width::W64, AluOp::Sub, cg.snap_node, step_term)
                        };
                        (gn, step_term)
                    }
                }
            };
            write_reg_local(
                &mut h_regs,
                cg.reg,
                Width::W64,
                true,
                abs_word_from_node(gen_n),
            );
            affine_gen_nodes.push((cg, st, gen_n, step_term));
        }
    } else if !affine_gprs.is_empty() {
        let v_iter = h_dag.alloc_var();
        header_vars.push(HeaderVarKind::IterCount);
        let v_iter_n = h_dag.var(v_iter);
        v_iter_opt = Some(v_iter_n);

        let extract_div4_bound = |dag: &mut SymDag, ctx: &ProofCtx, n: u16| -> Option<u16> {
            match dag.nodes.get(n as usize).copied() {
                Some(SymNode::AddrVal {
                    base: None,
                    index: Some(q),
                    scale: 4,
                    disp: 0,
                    mask: u64::MAX,
                }) => Some(q),
                Some(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shl,
                    w: Width::W64,
                    a: q,
                    cnt,
                }) if dag.const_of(cnt) == Some(2) => Some(q),
                Some(SymNode::MulLo {
                    w: Width::W64,
                    a: q,
                    b: k_n,
                    ..
                }) if dag.const_of(k_n) == Some(4) => Some(q),
                Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64 | Width::W32,
                    a: ax,
                    b: m_n,
                    cf_in: AbsFlagPub::Const(false),
                }) if dag
                    .const_of(m_n)
                    .is_some_and(|cm| cm == !3u64 || cm == 0xffff_fffcu64) =>
                {
                    let c2 = dag.const_u64(2);
                    Some(dag.shift_val(Width::W64, ShiftOp::Shr, ax, c2))
                }
                _ => {
                    let c3 = dag.find(SymNode::Const(3))?;
                    let c0 = dag.find(SymNode::Const(0))?;
                    let and3 = dag.find(SymNode::AluVal {
                        bin_op: AluOp::And,
                        w: Width::W64,
                        a: n,
                        b: c3,
                        cf_in: AbsFlagPub::Const(false),
                    })?;
                    ctx.find_step(&Constraint::Eq { a: and3, b: c0 })?;
                    let c2 = dag.const_u64(2);
                    Some(dag.shift_val(Width::W64, ShiftOp::Shr, n, c2))
                }
            }
        };
        let is_8_aligned = |dag: &SymDag, ctx: &ProofCtx, n: u16| -> bool {
            match dag.nodes.get(n as usize).copied() {
                Some(SymNode::AddrVal {
                    base: None,
                    index: Some(_),
                    scale: 8,
                    disp: 0,
                    mask: u64::MAX,
                }) => true,
                Some(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shl,
                    w: Width::W64,
                    cnt,
                    ..
                }) if dag.const_of(cnt) == Some(3) => true,
                Some(SymNode::MulLo {
                    w: Width::W64,
                    b: k_n,
                    ..
                }) if dag.const_of(k_n) == Some(8) => true,
                Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64 | Width::W32,
                    b: m_n,
                    cf_in: AbsFlagPub::Const(false),
                    ..
                }) if dag.const_of(m_n).is_some_and(|cm| (cm & 7) == 0) => true,
                _ => {
                    if let (Some(c7), Some(c0)) =
                        (dag.find(SymNode::Const(7)), dag.find(SymNode::Const(0)))
                    {
                        if let Some(and7) = dag.find(SymNode::AluVal {
                            bin_op: AluOp::And,
                            w: Width::W64,
                            a: n,
                            b: c7,
                            cf_in: AbsFlagPub::Const(false),
                        }) {
                            return ctx.find_step(&Constraint::Eq { a: and7, b: c0 }).is_some();
                        }
                    }
                    false
                }
            }
        };

        for &(cg, st) in &affine_gprs {
            let (gen_n, step_term) = match st {
                AffineStride::Pos(s) => {
                    let eff_snap = simplify_snap_base_off(&mut h_dag, &mut snap_ctx, cg.snap_node);
                    // For 2x/3x unrolled 4-byte-element loops (`s in {8, 12}`, `c0 == 0`) with a
                    // 4-aligned (non-8-aligned when `s == 8`) limit `L == q * 4` (e.g. RSA limb
                    // loops `rsa_sub_raw`/`rsa_add_raw`/`rsa_mont_mul`), factor the closed form
                    // as `MulLo(MulLo(v_iter, s / 4), 4)` so `MulDistribConst` + `MulNeContrapos`
                    // prove mid-loop exits `r != 4*q - 4` / `r != 4*q - 8` and latch `r + s != 4*q`.
                    let factored_div4 =
                        if (s == 8 || s == 12) && h_dag.eval_ground_u64(eff_snap) == Some(0) {
                            let m = s / 4;
                            let z_h = h_dag.const_u64(0);
                            let m_b = back_dag.const_u64(m);
                            unchanged_gprs.iter().any(|&(ur, uh, ub)| {
                                if ur == 4 || (s == 8 && is_8_aligned(&h_dag, &snap_ctx, uh)) {
                                    return false;
                                }
                                let (Some(qh), Some(qb)) = (
                                    extract_div4_bound(&mut h_dag, &snap_ctx, uh),
                                    extract_div4_bound(back_dag, back_ctx, ub),
                                ) else {
                                    return false;
                                };
                                snap_ctx.prove_ult(&mut h_dag, z_h, qh).is_some()
                                    && back_ctx.prove_ult(back_dag, m_b, qb).is_some()
                            })
                        } else {
                            false
                        };
                    let step_term = if s == 1 {
                        v_iter_n
                    } else if factored_div4 {
                        let m_n = h_dag.const_u64(s / 4);
                        let c4_n = h_dag.const_u64(4);
                        let m_iter = h_dag.mul_lo(Width::W64, false, v_iter_n, m_n);
                        h_dag.mul_lo(Width::W64, false, m_iter, c4_n)
                    } else {
                        let sn = h_dag.const_u64(s);
                        h_dag.mul_lo(Width::W64, false, v_iter_n, sn)
                    };
                    let gn = if h_dag.eval_ground_u64(eff_snap) == Some(0) {
                        step_term
                    } else if let Some(c0) = h_dag.eval_ground_u64(eff_snap) {
                        h_dag.addr_offset(step_term, c0)
                    } else {
                        build_base_plus_step(&mut h_dag, &snap_ctx, eff_snap, step_term)
                    };
                    (gn, step_term)
                }
                AffineStride::Neg(s) => {
                    let step_term = if s == 1 {
                        v_iter_n
                    } else {
                        let sn = h_dag.const_u64(s);
                        h_dag.mul_lo(Width::W64, false, v_iter_n, sn)
                    };
                    let gn = if s == 1 && h_dag.eval_ground_u64(cg.snap_node) == Some(0) {
                        h_dag.unary_val(Width::W64, UnaryOp::Neg, v_iter_n)
                    } else if let Some(SymNode::AddrVal {
                        base: Some(rb),
                        index: None,
                        disp: c0,
                        mask: u64::MAX,
                        ..
                    }) = h_dag.nodes.get(cg.snap_node as usize).copied()
                    {
                        if c0 > 0 && c0 < (1u64 << 32) {
                            let c0_n = h_dag.const_u64(c0);
                            let off_n = h_dag.alu_val(Width::W64, AluOp::Sub, c0_n, step_term);
                            h_dag.alu_val(Width::W64, AluOp::Add, rb, off_n)
                        } else {
                            h_dag.alu_val(Width::W64, AluOp::Sub, cg.snap_node, step_term)
                        }
                    } else {
                        h_dag.alu_val(Width::W64, AluOp::Sub, cg.snap_node, step_term)
                    };
                    (gn, step_term)
                }
            };
            write_reg_local(
                &mut h_regs,
                cg.reg,
                Width::W64,
                true,
                abs_word_from_node(gen_n),
            );
            affine_gen_nodes.push((cg, st, gen_n, step_term));
        }
    }

    // 3b. Scan 8-byte aligned stack slots (`region_idx == 0`) that changed between `snap` and
    // `back` and hold a 64-bit public value in both states. Preserve exact spills of affine IVs
    // immediately; collect remaining changed slots for non-affine matching / offset coupling.
    struct ChangedStackSlot {
        off: u32,
        sq: u16, // in `h_dag`
        bq: u16, // in `back_dag`
    }
    let mut changed_stack_slots: Vec<ChangedStackSlot> = Vec::new();
    let mut stack_slot_iv_nodes: Vec<(u16, u16, u16)> = Vec::new(); // `(snap_q, back_q, vp_n)`
    {
        let word_node_w64_from_bytes = |dag: &mut SymDag, bytes: &[AbsByte; 8]| -> Option<u16> {
            if is_m3 {
                return raw_word_node_w64_from_word(dag, AbsWord { bytes: *bytes });
            }
            if let AbsByte::PubExpr {
                node: n,
                byte_idx: 0,
            } = bytes[0]
            {
                if (1..8).all(|i| {
                    bytes[i]
                        == AbsByte::PubExpr {
                            node: n,
                            byte_idx: i as u8,
                        }
                }) {
                    return Some(n);
                }
            }
            let mut packed = 0u64;
            for i in 0..8 {
                if let AbsByte::Const(b) = bytes[i] {
                    packed |= (b as u64) << (8 * i);
                } else {
                    return None;
                }
            }
            Some(dag.const_u64(packed))
        };
        let mut snap_slot_starts: Vec<(u8, u32)> = snap
            .ovs
            .iter()
            .filter(|ov| ov.region_idx == 0 && ov.off % 8 == 0)
            .map(|ov| (ov.region_idx, ov.off))
            .collect();
        snap_slot_starts.sort_unstable();
        snap_slot_starts.dedup();
        for (r_idx, off) in snap_slot_starts {
            if (0..8u32).any(|k| lookup_override_local(&h_ovs, r_idx, off + k).is_some()) {
                continue;
            }
            let mut snap_bytes = [AbsByte::Secret; 8];
            let mut back_bytes = [AbsByte::Secret; 8];
            let mut all_ok = true;
            for k in 0..8usize {
                match (
                    lookup_override_local(&snap.ovs, r_idx, off + (k as u32)),
                    lookup_override_local(back_ovs, r_idx, off + (k as u32)),
                ) {
                    (Some(sb), Some(bb)) => {
                        snap_bytes[k] = sb;
                        back_bytes[k] = bb;
                    }
                    _ => {
                        all_ok = false;
                        break;
                    }
                }
            }
            if !all_ok {
                continue;
            }
            let snap_q = word_node_w64_from_bytes(&mut h_dag, &snap_bytes);
            let back_q = word_node_w64_from_bytes(back_dag, &back_bytes);
            if let (Some(sq), Some(bq)) = (snap_q, back_q) {
                let matched_gen = affine_gen_nodes.iter().find_map(|&(cg, _st, gen_n, _)| {
                    let s_eq = sq == cg.snap_node
                        || snap_ctx.prove_eq(&mut h_dag, sq, cg.snap_node).is_some();
                    if !s_eq {
                        return None;
                    }
                    let b_eq = bq == cg.back_node
                        || back_ctx.prove_eq(back_dag, bq, cg.back_node).is_some();
                    if b_eq { Some(gen_n) } else { None }
                });
                if let Some(gen_n) = matched_gen {
                    if std::env::var("M1_FILTER").is_ok() {
                        eprintln!(
                            "[DBG LOOP OV] rip=0x{:x} PRESERVED stack spill off=0x{off:x} -> gen_n={gen_n}",
                            snap.rip
                        );
                    }
                    let aw = abs_word_from_node(gen_n);
                    for k in 0..8usize {
                        h_ovs.push(TrackedMemByte {
                            region_idx: r_idx,
                            off: off + (k as u32),
                            val: aw.bytes[k],
                        });
                    }
                } else {
                    changed_stack_slots.push(ChangedStackSlot { off, sq, bq });
                }
            }
        }
    }

    // 3c. Synthesize non-affine changed GPRs and couple any GPRs or stack slots that satisfy a
    // shared constant offset (`target == base + d`, `0 <= d <= MAX_ABS_STRIDE`) on both `snap`
    // and `back` (e.g. loop cursor `pos` in a stack slot or GPR paired with `data_start = pos + 4`).
    let mut non_affine_gen_nodes: Vec<(ChangedGpr, u16)> = Vec::new();
    let mut slot_gen: Vec<Option<u16>> = vec![None; changed_stack_slots.len()];
    {
        let ng = non_affine_gprs.len();
        let mut gpr_parent: Vec<Option<(usize, u64)>> = vec![None; ng];
        for j in 0..ng {
            let cgj = non_affine_gprs[j];
            if cgj.reg == 4 {
                continue;
            }
            for i in 0..ng {
                if i == j {
                    continue;
                }
                let cgi = non_affine_gprs[i];
                if cgi.reg == 4 {
                    continue;
                }
                // Guard against cycles in `gpr_parent`.
                let mut anc = Some(i);
                let mut creates_cycle = false;
                for _ in 0..ng {
                    match anc {
                        Some(k) if k == j => {
                            creates_cycle = true;
                            break;
                        }
                        Some(k) => anc = gpr_parent[k].map(|(p, _)| p),
                        None => break,
                    }
                }
                if creates_cycle {
                    continue;
                }
                if i < j {
                    let s_eq = cgj.snap_node == cgi.snap_node
                        || snap_ctx
                            .prove_eq(&mut h_dag, cgj.snap_node, cgi.snap_node)
                            .is_some();
                    if s_eq
                        && (cgj.back_node == cgi.back_node
                            || back_ctx
                                .prove_eq(back_dag, cgj.back_node, cgi.back_node)
                                .is_some())
                    {
                        gpr_parent[j] = Some((i, 0));
                        break;
                    }
                }
                if let Some(d) = infer_shared_pos_offset(
                    &mut h_dag,
                    &mut snap_ctx,
                    back_dag,
                    back_ctx,
                    cgi.snap_node,
                    cgi.back_node,
                    cgj.snap_node,
                    cgj.back_node,
                ) {
                    gpr_parent[j] = Some((i, d));
                    break;
                }
            }
        }

        // Also detect difference-coupled GPRs `cgj == Sub(end, cgi)` where `end` is either
        // loop-invariant (an outer-DAG expression, e.g. LLVM-rotated `while end - pos >= 4`
        // keeping `%r9 = hs_len - m_off` live across the loop header alongside `%r14 = m_off`)
        // or another non-affine GPR `cgk` (e.g. `%rbp = cur_e - cur_s` in
        // `verify_tls13_cert_chain`'s rotated loop header `0x140053a0d`).
        #[derive(Clone, Copy)]
        enum GprSubEnd {
            Outer(u16),
            NonAffine(usize),
        }
        let mut gpr_sub_parent: Vec<Option<(usize, GprSubEnd)>> = vec![None; ng];
        for j in 0..ng {
            if gpr_parent[j].is_some()
                || gpr_parent
                    .iter()
                    .any(|p| matches!(p, Some((pi, _)) if *pi == j))
                || gpr_sub_parent.iter().any(|sp| {
                    matches!(
                        sp,
                        Some((pi, _)) if *pi == j
                    ) || matches!(sp, Some((_, GprSubEnd::NonAffine(ki))) if *ki == j)
                })
            {
                continue;
            }
            let cgj = non_affine_gprs[j];
            if cgj.reg == 4 {
                continue;
            }
            let Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: end_b,
                b: cur_b,
                cf_in: AbsFlagPub::Const(false),
            }) = back_dag.nodes.get(cgj.back_node as usize).copied()
            else {
                continue;
            };
            let end_cand: Option<(GprSubEnd, u16)> = if let Some(end_h) =
                try_import_outer_node(back_dag, end_b, outer_num_vars, &mut h_dag)
            {
                Some((GprSubEnd::Outer(end_h), end_h))
            } else {
                (0..ng).find_map(|k| {
                    if k == j || gpr_sub_parent[k].is_some() {
                        return None;
                    }
                    let cgk = non_affine_gprs[k];
                    if cgk.reg == 4 {
                        return None;
                    }
                    let back_end_eq = end_b == cgk.back_node
                        || back_ctx.prove_eq(back_dag, end_b, cgk.back_node).is_some();
                    back_end_eq.then_some((GprSubEnd::NonAffine(k), cgk.snap_node))
                })
            };
            let Some((end_kind, end_snap_h)) = end_cand else {
                continue;
            };
            for i in 0..ng {
                if i == j || gpr_sub_parent[i].is_some() {
                    continue;
                }
                if matches!(end_kind, GprSubEnd::NonAffine(k) if k == i) {
                    continue;
                }
                let cgi = non_affine_gprs[i];
                if cgi.reg == 4 {
                    continue;
                }
                let back_cur_eq = cur_b == cgi.back_node
                    || back_ctx.prove_eq(back_dag, cur_b, cgi.back_node).is_some();
                if !back_cur_eq {
                    continue;
                }
                let expected_snap =
                    h_dag.alu_val(Width::W64, AluOp::Sub, end_snap_h, cgi.snap_node);
                let snap_eq = cgj.snap_node == expected_snap
                    || snap_ctx
                        .prove_eq(&mut h_dag, cgj.snap_node, expected_snap)
                        .is_some();
                if snap_eq {
                    gpr_sub_parent[j] = Some((i, end_kind));
                    break;
                }
            }
        }

        // For each GPR root, check if a changed stack slot is its smaller base cursor (`gpr == slot + d`).
        let mut gpr_root_base: Vec<Option<(u16, u64)>> = vec![None; ng];
        for i in 0..ng {
            if gpr_parent[i].is_some() || gpr_sub_parent[i].is_some() {
                continue;
            }
            let cg = non_affine_gprs[i];
            if cg.reg != 4 {
                for (s_idx, slot) in changed_stack_slots.iter().enumerate() {
                    if let Some(d) = infer_shared_pos_offset(
                        &mut h_dag,
                        &mut snap_ctx,
                        back_dag,
                        back_ctx,
                        slot.sq,
                        slot.bq,
                        cg.snap_node,
                        cg.back_node,
                    ) {
                        let vp_n = if let Some(existing) = slot_gen[s_idx] {
                            existing
                        } else {
                            let vp = h_dag.alloc_var();
                            header_vars.push(HeaderVarKind::StackSlot { off: slot.off });
                            let vp_n = h_dag.var(vp);
                            let aw = abs_word_from_node(vp_n);
                            for k in 0..8usize {
                                h_ovs.push(TrackedMemByte {
                                    region_idx: 0,
                                    off: slot.off + (k as u32),
                                    val: aw.bytes[k],
                                });
                            }
                            stack_slot_iv_nodes.push((slot.sq, slot.bq, vp_n));
                            slot_gen[s_idx] = Some(vp_n);
                            vp_n
                        };
                        gpr_root_base[i] = Some((vp_n, d));
                        break;
                    }
                }
            }
            if gpr_root_base[i].is_none() {
                let vp = h_dag.alloc_var();
                header_vars.push(HeaderVarKind::RegVal { reg: cg.reg });
                let vp_n = h_dag.var(vp);
                gpr_root_base[i] = Some((vp_n, 0));
            }
        }

        let resolve_chain = |start: usize, h_dag: &mut SymDag| -> u16 {
            let mut cur = start;
            let mut d_total = 0u64;
            for _ in 0..ng {
                if let Some((p, d)) = gpr_parent[cur] {
                    d_total = d_total.wrapping_add(d);
                    cur = p;
                } else {
                    break;
                }
            }
            let (base_n, base_d) = gpr_root_base[cur].expect("root non-affine GPR initialized");
            let total = base_d.wrapping_add(d_total);
            if total == 0 {
                base_n
            } else {
                h_dag.addr_offset(base_n, total)
            }
        };
        for i in 0..ng {
            let cg = non_affine_gprs[i];
            let gen_n = if let Some((p, end_kind)) = gpr_sub_parent[i] {
                let p_gen_n = resolve_chain(p, &mut h_dag);
                let end_gen_n = match end_kind {
                    GprSubEnd::Outer(end_h) => end_h,
                    GprSubEnd::NonAffine(k) => resolve_chain(k, &mut h_dag),
                };
                h_dag.alu_val(Width::W64, AluOp::Sub, end_gen_n, p_gen_n)
            } else {
                resolve_chain(i, &mut h_dag)
            };
            write_reg_local(
                &mut h_regs,
                cg.reg,
                Width::W64,
                true,
                abs_word_from_node(gen_n),
            );
            non_affine_gen_nodes.push((cg, gen_n));
        }
    }

    if is_m3 {
        for reg in 0u8..16u8 {
            if reg == super::dag::REG_RSP || killed_regs[reg as usize] {
                continue;
            }
            let base = (reg as usize) * 8;
            let already_bound = header_vars.iter().any(|k| {
                matches!(
                    k,
                    HeaderVarKind::RegVal { reg: r }
                        | HeaderVarKind::RegVal32 { reg: r }
                        | HeaderVarKind::RegVal8 { reg: r }
                        if *r == reg
                )
            });
            if !already_bound
                && matches!(h_regs[base], AbsByte::Secret)
                && matches!(
                    snap.core.regs[base],
                    AbsByte::Const(_) | AbsByte::PubExpr { .. }
                )
                && matches!(
                    back_core.regs[base],
                    AbsByte::Const(_) | AbsByte::PubExpr { .. }
                )
            {
                let vp = h_dag.alloc_var();
                header_vars.push(HeaderVarKind::RegVal8 { reg });
                let vp_n = h_dag.var(vp);
                h_regs[base] = AbsByte::PubExpr {
                    node: vp_n,
                    byte_idx: 0,
                };
            }
        }
    }

    // Preserve changed stack slots that mirror a synthesized non-affine GPR (`d == 0` or `slot == gpr + d`),
    // or promote ground-constant increasing stack-only IVs into `HeaderVarKind::StackSlot { off }`.
    for (s_idx, slot) in changed_stack_slots.iter().enumerate() {
        if slot_gen[s_idx].is_some() {
            continue;
        }
        let matched_non_affine = non_affine_gen_nodes.iter().find_map(|&(cg, gen_n)| {
            let s_eq = slot.sq == cg.snap_node
                || snap_ctx
                    .prove_eq(&mut h_dag, slot.sq, cg.snap_node)
                    .is_some();
            if s_eq
                && (slot.bq == cg.back_node
                    || back_ctx.prove_eq(back_dag, slot.bq, cg.back_node).is_some())
            {
                return Some(gen_n);
            }
            if let Some(d) = infer_shared_pos_offset(
                &mut h_dag,
                &mut snap_ctx,
                back_dag,
                back_ctx,
                cg.snap_node,
                cg.back_node,
                slot.sq,
                slot.bq,
            ) {
                return Some(h_dag.addr_offset(gen_n, d));
            }
            None
        });
        if let Some(gen_n) = matched_non_affine {
            if std::env::var("M1_FILTER").is_ok() {
                eprintln!(
                    "[DBG LOOP OV] rip=0x{:x} PRESERVED non-affine stack spill off=0x{:x} -> gen_n={gen_n}",
                    snap.rip, slot.off
                );
            }
            let aw = abs_word_from_node(gen_n);
            for k in 0..8usize {
                h_ovs.push(TrackedMemByte {
                    region_idx: 0,
                    off: slot.off + (k as u32),
                    val: aw.bytes[k],
                });
            }
            slot_gen[s_idx] = Some(gen_n);
        } else if let (Some(sc), Some(bc)) = (
            h_dag.eval_ground_u64(slot.sq),
            back_dag.eval_ground_u64(slot.bq),
        ) {
            if sc < (1u64 << 32) && bc > sc && (bc - sc) <= MAX_ABS_STRIDE {
                let vp = h_dag.alloc_var();
                header_vars.push(HeaderVarKind::StackSlot { off: slot.off });
                let vp_n = h_dag.var(vp);
                if sc > 0 {
                    let sc_h = h_dag.const_u64(sc);
                    push_unique_constraint(
                        &mut h_assumptions,
                        Constraint::Ule { a: sc_h, b: vp_n },
                    );
                }
                let aw = abs_word_from_node(vp_n);
                for k in 0..8usize {
                    h_ovs.push(TrackedMemByte {
                        region_idx: 0,
                        off: slot.off + (k as u32),
                        val: aw.bytes[k],
                    });
                }
                stack_slot_iv_nodes.push((slot.sq, slot.bq, vp_n));
                slot_gen[s_idx] = Some(vp_n);
            }
        }
    }

    // 4. Collect outer bound candidates `(cand_h, cand_b, is_from_latch_or_flag)`.
    let mut counter_back_nodes: Vec<u16> = affine_gprs.iter().map(|(cg, _)| cg.back_node).collect();
    let mut counter_back_vals: Vec<u64> = affine_gprs
        .iter()
        .filter_map(|(cg, _)| back_dag.eval_ground_u64(cg.back_node))
        .collect();
    for &(_, bq, _) in &stack_slot_iv_nodes {
        counter_back_nodes.push(bq);
        if let Some(v) = back_dag.eval_ground_u64(bq) {
            counter_back_vals.push(v);
        }
    }
    let is_counter_back = |n: u16, back_dag: &SymDag| -> bool {
        counter_back_nodes.contains(&n)
            || back_dag
                .eval_ground_u64(n)
                .is_some_and(|v| counter_back_vals.contains(&v))
    };
    let mut bound_cands: Vec<(u16, u16, bool)> = Vec::new();
    let mut latch_sub_slacks: Vec<(u16, u16, u16, u64)> = Vec::new();
    let collect_latch_sub_slack =
        |h_dag: &mut SymDag,
         back_dag: &SymDag,
         fa: u16,
         fb: u16,
         out: &mut Vec<(u16, u16, u16, u64)>| {
            for (sub_op, imm_op) in [(fa, fb), (fb, fa)] {
                let Some(imm) = back_dag
                    .eval_ground_u64(imm_op)
                    .filter(|&v| (1..=64).contains(&v))
                else {
                    continue;
                };
                if let Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: end_b,
                    b: cur_b,
                    cf_in: AbsFlagPub::Const(false),
                }) = back_dag.nodes.get(sub_op as usize).copied()
                {
                    if let Some(end_h) =
                        try_import_outer_node(back_dag, end_b, outer_num_vars, h_dag)
                    {
                        let entry = (cur_b, end_h, end_b, imm);
                        if !out.contains(&entry) {
                            out.push(entry);
                        }
                    }
                }
            }
        };
    let mut had_sym_latch = false;
    for step in back_ctx.steps.iter().rev() {
        if let Constraint::FlagEq { flag_node, .. } = step.out {
            had_sym_latch = true;
            match back_dag.nodes.get(flag_node as usize).copied() {
                Some(SymNode::AluFlag { a: fa, b: fb, .. }) => {
                    collect_latch_sub_slack(&mut h_dag, back_dag, fa, fb, &mut latch_sub_slacks);
                    if !is_counter_back(fa, back_dag) {
                        collect_sub_bound_candidates(
                            &mut h_dag,
                            back_dag,
                            outer_num_vars,
                            fa,
                            &mut bound_cands,
                            true,
                        );
                    }
                    if !is_counter_back(fb, back_dag) {
                        collect_sub_bound_candidates(
                            &mut h_dag,
                            back_dag,
                            outer_num_vars,
                            fb,
                            &mut bound_cands,
                            true,
                        );
                    }
                }
                Some(SymNode::CondCode {
                    cf, pf, zf, sf, of, ..
                }) => {
                    for f in [cf, pf, zf, sf, of] {
                        if let AbsFlag::Sym(fn_id) = f {
                            if let Some(SymNode::AluFlag { a: fa, b: fb, .. }) =
                                back_dag.nodes.get(fn_id as usize).copied()
                            {
                                collect_latch_sub_slack(
                                    &mut h_dag,
                                    back_dag,
                                    fa,
                                    fb,
                                    &mut latch_sub_slacks,
                                );
                                if !is_counter_back(fa, back_dag) {
                                    collect_sub_bound_candidates(
                                        &mut h_dag,
                                        back_dag,
                                        outer_num_vars,
                                        fa,
                                        &mut bound_cands,
                                        true,
                                    );
                                }
                                if !is_counter_back(fb, back_dag) {
                                    collect_sub_bound_candidates(
                                        &mut h_dag,
                                        back_dag,
                                        outer_num_vars,
                                        fb,
                                        &mut bound_cands,
                                        true,
                                    );
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            break;
        }
    }
    // Also collect counter-exit `Cmp` bounds from earlier `FlagEq` assumptions inside rotated
    // loops whose actual back-edge branch is a different guard (e.g. `verify_tls13_cert_chain`'s
    // `cmp %r15, Dec(n_certs); je` followed later by `sub %r13, %rbp; jae`).
    if !affine_gprs.is_empty() || !stack_slot_iv_nodes.is_empty() {
        let mut counter_snap_vals: Vec<u64> = affine_gprs
            .iter()
            .filter_map(|(cg, _)| h_dag.eval_ground_u64(cg.snap_node))
            .collect();
        for &(sq, _, _) in &stack_slot_iv_nodes {
            if let Some(v) = h_dag.eval_ground_u64(sq) {
                counter_snap_vals.push(v);
            }
        }
        let is_counter_exit_op = |n: u16, back_dag: &SymDag| -> bool {
            is_counter_back(n, back_dag)
                || back_dag
                    .eval_ground_u64(n)
                    .is_some_and(|v| counter_snap_vals.contains(&v))
        };
        let mut try_counter_exit_cmp =
            |fa: u16, fb: u16, h_dag: &mut SymDag, back_dag: &mut SymDag| {
                for (c_op, b_op) in [(fa, fb), (fb, fa)] {
                    if is_counter_exit_op(c_op, back_dag)
                        && back_dag.const_of(b_op).is_none()
                        && !is_counter_back(b_op, back_dag)
                        && back_ctx
                            .tight_const_max_of(back_dag, b_op)
                            .is_some_and(|m| m <= 65536)
                    {
                        collect_sub_bound_candidates(
                            h_dag,
                            back_dag,
                            outer_num_vars,
                            b_op,
                            &mut bound_cands,
                            true,
                        );
                    }
                }
            };
        for &c in back_ctx.assumptions.iter().rev() {
            if let Constraint::FlagEq { flag_node, .. } = c {
                match back_dag.nodes.get(flag_node as usize).copied() {
                    Some(SymNode::AluFlag {
                        bin_op: AluOp::Cmp,
                        a: fa,
                        b: fb,
                        ..
                    }) => {
                        try_counter_exit_cmp(fa, fb, &mut h_dag, back_dag);
                    }
                    Some(SymNode::CondCode {
                        cf, pf, zf, sf, of, ..
                    }) => {
                        for f in [cf, pf, zf, sf, of] {
                            if let AbsFlag::Sym(fn_id) = f {
                                if let Some(SymNode::AluFlag {
                                    bin_op: AluOp::Cmp,
                                    a: fa,
                                    b: fb,
                                    ..
                                }) = back_dag.nodes.get(fn_id as usize).copied()
                                {
                                    try_counter_exit_cmp(fa, fb, &mut h_dag, back_dag);
                                    break;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    {
        let all_flag_consts_match_back_or_zero = last_flag_consts.len() >= 2
            && last_flag_consts
                .iter()
                .all(|&c| c == 0 || counter_back_vals.contains(&c));
        for &imm in last_flag_consts {
            if counter_back_vals.contains(&imm) {
                let held_in_unchanged_gpr = all_flag_consts_match_back_or_zero
                    && imm > 0
                    && imm <= MAX_ABS_STRIDE
                    && unchanged_gprs
                        .iter()
                        .any(|&(ur, uh, _)| ur != 4 && h_dag.eval_ground_u64(uh) == Some(imm));
                if !held_in_unchanged_gpr {
                    continue;
                }
            }
            if imm > 0 && imm <= MAX_ABS_STRIDE {
                let ch = h_dag.const_u64(imm);
                let cb = back_dag.const_u64(imm);
                if !bound_cands.iter().any(|&(eh, _, _)| eh == ch) {
                    bound_cands.push((ch, cb, true));
                }
                if imm < MAX_ABS_STRIDE {
                    let ch1 = h_dag.const_u64(imm + 1);
                    let cb1 = back_dag.const_u64(imm + 1);
                    if !bound_cands.iter().any(|&(eh, _, _)| eh == ch1) {
                        bound_cands.push((ch1, cb1, true));
                    }
                }
            } else {
                let neg_imm = 0u64.wrapping_sub(imm);
                if neg_imm > 1 && neg_imm <= MAX_ABS_STRIDE {
                    let ch = h_dag.const_u64(neg_imm);
                    let cb = back_dag.const_u64(neg_imm);
                    if !bound_cands.iter().any(|&(eh, _, _)| eh == ch) {
                        bound_cands.push((ch, cb, true));
                    }
                }
            }
        }
    }

    for &(ur, uh, ub) in &unchanged_gprs {
        if ur == 4 {
            // Skip `rsp` (`REG_RSP == 4`) as a scalar count bound candidate.
            continue;
        }
        if let Some(gv) = h_dag.eval_ground_u64(uh) {
            if gv <= 1 || gv > MAX_ABS_STRIDE || had_sym_latch {
                continue;
            }
        }
        collect_sub_bound_candidates(
            &mut h_dag,
            back_dag,
            outer_num_vars,
            ub,
            &mut bound_cands,
            false,
        );
    }

    // 4b. Promote any remaining non-ground 64-bit public changed stack slots that have at least
    // one proven upper bound against `bound_cands` into `HeaderVarKind::StackSlot { off }`.
    for (s_idx, slot) in changed_stack_slots.iter().enumerate() {
        if slot_gen[s_idx].is_some() {
            continue;
        }
        if !is_m3
            && h_dag.eval_ground_u64(slot.sq).is_some()
            && back_dag.eval_ground_u64(slot.bq).is_some()
        {
            continue;
        }
        let has_bound = bound_cands.iter().any(|&(cand_h, cand_b, is_latch)| {
            if cand_h == slot.sq || cand_b == slot.bq {
                return false;
            }
            (snap_ctx.prove_ult(&mut h_dag, slot.sq, cand_h).is_some()
                && back_ctx.prove_ult(back_dag, slot.bq, cand_b).is_some())
                || (is_latch
                    && snap_ctx.prove_ule(&mut h_dag, slot.sq, cand_h).is_some()
                    && back_ctx.prove_ule(back_dag, slot.bq, cand_b).is_some())
        });
        let tight_eq_ub_opt = {
            let ms_opt = snap_ctx.tight_const_max_of(&h_dag, slot.sq);
            let mut found: Option<u16> = None;
            // First try preserving an existing tight constant cap from `snap` (e.g. a
            // `HeaderVarKind::StackSlot` bounded by `<= 12288` in an enclosing outer loop),
            // even if `tight_const_max_of(back)` is looser or `None` on a compound `Add`.
            if let Some(ms) = ms_opt {
                if ms > 0 && ms <= MAX_ABS_STRIDE {
                    let mh = h_dag.const_u64(ms);
                    let mb_n = back_dag.const_u64(ms);
                    if snap_ctx.prove_ule(&mut h_dag, slot.sq, mh).is_some()
                        && back_ctx.prove_ule(back_dag, slot.bq, mb_n).is_some()
                    {
                        found = Some(mh);
                    }
                }
            }
            // Otherwise, if `back` has a tight constant cap `1 < mb <= MAX_ABS_STRIDE`
            // (e.g. `snap = 0` or `snap <= 262` and `back <= 12288` as in
            // `verify_tls13_server_cert_and_cv`'s `cur_s` stack spill), adopt `mb` when both
            // `snap <= mb` and `back <= mb`.
            if found.is_none() && back_dag.eval_ground_u64(slot.bq).is_none() {
                if let Some(mb) = back_ctx.tight_const_max_of(back_dag, slot.bq) {
                    if mb > 1 && mb <= MAX_ABS_STRIDE && ms_opt.is_none_or(|ms| ms <= mb) {
                        let mh = h_dag.const_u64(mb);
                        let mb_n = back_dag.const_u64(mb);
                        if snap_ctx.prove_ule(&mut h_dag, slot.sq, mh).is_some()
                            && back_ctx.prove_ule(back_dag, slot.bq, mb_n).is_some()
                        {
                            found = Some(mh);
                        }
                    }
                }
            }
            found
        };
        if has_bound || tight_eq_ub_opt.is_some() || is_m3 {
            let vp = h_dag.alloc_var();
            header_vars.push(HeaderVarKind::StackSlot { off: slot.off });
            let vp_n = h_dag.var(vp);
            if let Some(mh) = tight_eq_ub_opt {
                push_unique_constraint(&mut h_assumptions, Constraint::Ule { a: vp_n, b: mh });
            }
            let aw = abs_word_from_node(vp_n);
            for k in 0..8usize {
                h_ovs.push(TrackedMemByte {
                    region_idx: 0,
                    off: slot.off + (k as u32),
                    val: aw.bytes[k],
                });
            }
            stack_slot_iv_nodes.push((slot.sq, slot.bq, vp_n));
            slot_gen[s_idx] = Some(vp_n);
        }
    }
    if is_m3 {
        let mut dword_offs: Vec<u32> = snap
            .ovs
            .iter()
            .filter(|ov| ov.region_idx == 0 && (ov.off % 4) == 0)
            .map(|ov| ov.off)
            .collect();
        dword_offs.sort_unstable();
        dword_offs.dedup();
        for off in dword_offs {
            if (0..4u32).any(|k| lookup_override_local(&h_ovs, 0, off + k).is_some()) {
                continue;
            }
            let all_pub_4 = (0..4u32).all(|k| {
                matches!(
                    lookup_override_local(&snap.ovs, 0, off + k),
                    Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                ) && matches!(
                    lookup_override_local(back_ovs, 0, off + k),
                    Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                )
            });
            if !all_pub_4 {
                continue;
            }
            let vp = h_dag.alloc_var();
            header_vars.push(HeaderVarKind::StackSlotBytes { off, width: 4 });
            let vp_n = h_dag.var(vp);
            for k in 0..4u32 {
                h_ovs.push(TrackedMemByte {
                    region_idx: 0,
                    off: off + k,
                    val: AbsByte::PubExpr {
                        node: vp_n,
                        byte_idx: k as u8,
                    },
                });
            }
        }
        let mut sub_offs: Vec<u32> = snap
            .ovs
            .iter()
            .filter(|ov| ov.region_idx == 0 && (ov.off % 8) == 0)
            .map(|ov| ov.off)
            .collect();
        sub_offs.sort_unstable();
        sub_offs.dedup();
        let byte_le1 = |dag: &SymDag, b: AbsByte| -> bool {
            match b {
                AbsByte::Const(c) => c <= 1,
                AbsByte::PubExpr { node, byte_idx } => dag
                    .eval_ground_u64(node)
                    .is_some_and(|v| ((v >> (8 * (byte_idx as usize))) & 0xff) <= 1),
                _ => false,
            }
        };
        for off in sub_offs {
            if lookup_override_local(&h_ovs, 0, off).is_some() {
                continue;
            }
            let Some(sb) = lookup_override_local(&snap.ovs, 0, off) else {
                continue;
            };
            let Some(bb) = lookup_override_local(back_ovs, 0, off) else {
                continue;
            };
            if !matches!(sb, AbsByte::Const(_) | AbsByte::PubExpr { .. })
                || !matches!(bb, AbsByte::Const(_) | AbsByte::PubExpr { .. })
            {
                continue;
            }
            let vp = h_dag.alloc_var();
            header_vars.push(HeaderVarKind::StackSlotBytes { off, width: 1 });
            let vp_n = h_dag.var(vp);
            h_ovs.push(TrackedMemByte {
                region_idx: 0,
                off,
                val: AbsByte::PubExpr {
                    node: vp_n,
                    byte_idx: 0,
                },
            });
            if byte_le1(&h_dag, sb) && byte_le1(back_dag, bb) {
                let c1_h = h_dag.const_u64(1);
                push_unique_constraint(&mut h_assumptions, Constraint::Ule { a: vp_n, b: c1_h });
            }
        }
    }

    // 5. Emit proven inductive candidate bounds (`snap` && `back`).
    let zero_h = h_dag.const_u64(0);
    let one_h = h_dag.const_u64(1);
    let one_b = back_dag.const_u64(1);

    if let Some(v_iter_n) = v_iter_opt {
        for &(cand_h, cand_b, is_latch) in &bound_cands {
            if snap_ctx.prove_ult(&mut h_dag, zero_h, cand_h).is_some()
                && back_ctx.prove_ult(back_dag, one_b, cand_b).is_some()
            {
                push_unique_constraint(
                    &mut h_assumptions,
                    Constraint::Ult {
                        a: v_iter_n,
                        b: cand_h,
                    },
                );
            } else if is_latch
                && snap_ctx.prove_ule(&mut h_dag, zero_h, cand_h).is_some()
                && back_ctx.prove_ule(back_dag, one_b, cand_b).is_some()
            {
                push_unique_constraint(
                    &mut h_assumptions,
                    Constraint::Ule {
                        a: v_iter_n,
                        b: cand_h,
                    },
                );
            }
        }
    }
    {
        let v_iter_skip = v_iter_opt.unwrap_or(u16::MAX);
        for &(cg, st, gen_n, step_term) in &affine_gen_nodes {
            match st {
                AffineStride::Pos(s) => {
                    if gen_n == v_iter_skip {
                        continue;
                    }
                    // Skip pointer-offset GPRs (`ptr + off`) for scalar `0..lim` upper-bound checks
                    // unless `cand` is directly in the latch condition!
                    let (rb, _) = h_dag.as_base_plus_disp(cg.snap_node);
                    let is_zero_based = h_dag.eval_ground_u64(cg.snap_node).is_some();
                    for &(cand_h, cand_b, is_latch) in &bound_cands {
                        if !is_zero_based && !is_latch && rb != cand_h {
                            continue;
                        }
                        if snap_ctx
                            .prove_ult(&mut h_dag, cg.snap_node, cand_h)
                            .is_some()
                            && back_ctx.prove_ult(back_dag, cg.back_node, cand_b).is_some()
                        {
                            push_unique_constraint(
                                &mut h_assumptions,
                                Constraint::Ult {
                                    a: gen_n,
                                    b: cand_h,
                                },
                            );
                            if s >= 2 && is_latch {
                                let snap_plus_s = h_dag.addr_offset(cg.snap_node, s);
                                let back_plus_s = back_dag.addr_offset(cg.back_node, s);
                                if snap_ctx
                                    .prove_ule(&mut h_dag, snap_plus_s, cand_h)
                                    .is_some()
                                    && back_ctx.prove_ule(back_dag, back_plus_s, cand_b).is_some()
                                {
                                    let gen_plus_s = h_dag.addr_offset(gen_n, s);
                                    push_unique_constraint(
                                        &mut h_assumptions,
                                        Constraint::Ule {
                                            a: gen_plus_s,
                                            b: cand_h,
                                        },
                                    );
                                }
                            }
                            // For stride `s >= 1` with ground start/limit OR same-base pointer
                            // offsets `base + d0` .. `base + dlim`, tighten `v_iter` directly to
                            // `(lim - c0).div_ceil(s)`.
                            if s >= 1 {
                                if let Some(v_iter_n) = v_iter_opt {
                                    let span_opt = match (
                                        h_dag.eval_ground_u64(cg.snap_node),
                                        h_dag.eval_ground_u64(cand_h),
                                    ) {
                                        (Some(c0), Some(lim)) if c0 < lim => Some(lim - c0),
                                        _ => {
                                            let extract_base_off =
                                                |dag: &mut SymDag, ctx: &mut ProofCtx, n: u16| -> (u16, u64) {
                                                    let simp = simplify_snap_base_off(dag, ctx, n);
                                                    let (nn, _) = ctx.normalize_node(dag, simp);
                                                    dag.as_base_plus_disp(nn)
                                                };
                                            let (rb_s, d_s) = extract_base_off(
                                                &mut h_dag,
                                                &mut snap_ctx,
                                                cg.snap_node,
                                            );
                                            let (rb_l, d_l) =
                                                extract_base_off(&mut h_dag, &mut snap_ctx, cand_h);
                                            if rb_s == rb_l
                                                && d_s < (1u64 << 32)
                                                && d_l < (1u64 << 32)
                                                && d_s < d_l
                                            {
                                                Some(d_l - d_s)
                                            } else {
                                                None
                                            }
                                        }
                                    };
                                    if let Some(span) = span_opt {
                                        let max_iters = span.div_ceil(s);
                                        if max_iters > 1 {
                                            let mi_h = h_dag.const_u64(max_iters);
                                            push_unique_constraint(
                                                &mut h_assumptions,
                                                Constraint::Ult {
                                                    a: v_iter_n,
                                                    b: mi_h,
                                                },
                                            );
                                        }
                                    } else if s > 1
                                        && h_dag.eval_ground_u64(cg.snap_node) == Some(0)
                                    {
                                        // Symbolic scaled limit: `gen_n = v_iter * s < lim_x * s` ==> `v_iter < lim_x`.
                                        let lim_x_opt = match h_dag
                                            .nodes
                                            .get(unwrap_zext32_pack_bytes(&h_dag, cand_h) as usize)
                                            .copied()
                                        {
                                            Some(SymNode::AddrVal {
                                                base: None,
                                                index: Some(ix),
                                                scale,
                                                disp: 0,
                                                mask: u64::MAX,
                                            }) if (scale as u64) == s => Some(ix),
                                            Some(SymNode::MulLo {
                                                w: Width::W64,
                                                a: mx,
                                                b: kn,
                                                ..
                                            }) if h_dag.const_of(kn) == Some(s) => Some(mx),
                                            Some(SymNode::ShiftVal {
                                                sh_op: ShiftOp::Shl,
                                                w: Width::W64,
                                                a: sx,
                                                cnt,
                                            }) if h_dag
                                                .const_of(cnt)
                                                .is_some_and(|sh| sh < 64 && (1u64 << sh) == s) =>
                                            {
                                                Some(sx)
                                            }
                                            Some(SymNode::AluVal {
                                                bin_op: AluOp::And,
                                                w: Width::W64 | Width::W32,
                                                a: ax,
                                                b: cm_n,
                                                cf_in: AbsFlagPub::Const(false),
                                            }) if s.is_power_of_two()
                                                && h_dag
                                                    .const_of(cm_n)
                                                    .is_some_and(|cm| (cm & (s - 1)) == 0) =>
                                            {
                                                let sh = s.trailing_zeros() as u64;
                                                let sh_n = h_dag.const_u64(sh);
                                                Some(h_dag.shift_val(
                                                    Width::W64,
                                                    ShiftOp::Shr,
                                                    ax,
                                                    sh_n,
                                                ))
                                            }
                                            _ => None,
                                        };
                                        // Also handle aligned symbolic limits (`Eq(And(cand, s - 1), 0)`
                                        // proved on both `snap` and `back`, e.g. `mod_len % 4 == 0`
                                        // in 4x unrolled `be_slice_lt` of `rsa_modexp_u65537`):
                                        // emit `Ult(v_iter, Shr(cand_h, log2(s)))` when both `0 < shr`
                                        // on `snap` and `1 < shr` on `back` hold.
                                        let lim_x_opt = lim_x_opt.or_else(|| {
                                            if !(s.is_power_of_two() && (2..=64).contains(&s)) {
                                                return None;
                                            }
                                            let mask_h = h_dag.const_u64(s - 1);
                                            let mask_b = back_dag.const_u64(s - 1);
                                            let and_h = h_dag.alu_val(
                                                Width::W64,
                                                AluOp::And,
                                                cand_h,
                                                mask_h,
                                            );
                                            let and_b = back_dag.alu_val(
                                                Width::W64,
                                                AluOp::And,
                                                cand_b,
                                                mask_b,
                                            );
                                            let zero_b = back_dag.const_u64(0);
                                            if snap_ctx
                                                .find_step(&Constraint::Eq {
                                                    a: and_h,
                                                    b: zero_h,
                                                })
                                                .is_none()
                                                || back_ctx
                                                    .find_step(&Constraint::Eq {
                                                        a: and_b,
                                                        b: zero_b,
                                                    })
                                                    .is_none()
                                            {
                                                return None;
                                            }
                                            let sh = s.trailing_zeros() as u64;
                                            let sh_h = h_dag.const_u64(sh);
                                            let sh_b = back_dag.const_u64(sh);
                                            let shr_h = h_dag.shift_val(
                                                Width::W64,
                                                ShiftOp::Shr,
                                                cand_h,
                                                sh_h,
                                            );
                                            let shr_b = back_dag.shift_val(
                                                Width::W64,
                                                ShiftOp::Shr,
                                                cand_b,
                                                sh_b,
                                            );
                                            if snap_ctx
                                                .prove_ult(&mut h_dag, zero_h, shr_h)
                                                .is_some()
                                                && back_ctx
                                                    .prove_ult(back_dag, one_b, shr_b)
                                                    .is_some()
                                            {
                                                Some(shr_h)
                                            } else {
                                                None
                                            }
                                        });
                                        if let Some(lim_x) = lim_x_opt {
                                            push_unique_constraint(
                                                &mut h_assumptions,
                                                Constraint::Ult {
                                                    a: v_iter_n,
                                                    b: lim_x,
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                        } else if is_latch
                            && snap_ctx
                                .prove_ule(&mut h_dag, cg.snap_node, cand_h)
                                .is_some()
                            && back_ctx.prove_ule(back_dag, cg.back_node, cand_b).is_some()
                        {
                            push_unique_constraint(
                                &mut h_assumptions,
                                Constraint::Ule {
                                    a: gen_n,
                                    b: cand_h,
                                },
                            );
                        }
                        // For factored `step_term = MulLo(MulLo(v_iter, m), 4)` (`m = s / 4`),
                        // emit `Ult(m_iter, q)` directly against any 4-aligned bound `cand == 4 * q`
                        // even when `prove_ult(Const(s), AddrVal(None, Some(q), 4, 0))` was not proved.
                        if let Some(v_iter_n) = v_iter_opt {
                            if let Some(SymNode::MulLo {
                                w: Width::W64,
                                a: m_iter,
                                b: c4_n,
                                ..
                            }) = h_dag.nodes.get(step_term as usize).copied()
                            {
                                if h_dag.const_of(c4_n) == Some(4) {
                                    if let Some(SymNode::MulLo {
                                        w: Width::W64,
                                        a: vi,
                                        b: m_n,
                                        ..
                                    }) = h_dag.nodes.get(m_iter as usize).copied()
                                    {
                                        if vi == v_iter_n {
                                            if let Some(m_val) = h_dag.const_of(m_n) {
                                                let div4_of =
                                                    |dag: &mut SymDag, ctx: &ProofCtx, n: u16| -> Option<u16> {
                                                        match dag.nodes.get(n as usize).copied() {
                                                            Some(SymNode::AddrVal {
                                                                base: None,
                                                                index: Some(q),
                                                                scale: 4,
                                                                disp: 0,
                                                                mask: u64::MAX,
                                                            }) => Some(q),
                                                            Some(SymNode::ShiftVal {
                                                                sh_op: ShiftOp::Shl,
                                                                w: Width::W64,
                                                                a: q,
                                                                cnt,
                                                            }) if dag.const_of(cnt) == Some(2) => {
                                                                Some(q)
                                                            }
                                                            Some(SymNode::MulLo {
                                                                w: Width::W64,
                                                                a: q,
                                                                b: k_n,
                                                                ..
                                                            }) if dag.const_of(k_n) == Some(4) => {
                                                                Some(q)
                                                            }
                                                            Some(SymNode::AluVal {
                                                                bin_op: AluOp::And,
                                                                w: Width::W64 | Width::W32,
                                                                a: ax,
                                                                b: m_n,
                                                                cf_in: AbsFlagPub::Const(false),
                                                            }) if dag.const_of(m_n).is_some_and(|cm| {
                                                                cm == !3u64 || cm == 0xffff_fffcu64
                                                            }) =>
                                                            {
                                                                let c2 = dag.const_u64(2);
                                                                Some(dag.shift_val(
                                                                    Width::W64,
                                                                    ShiftOp::Shr,
                                                                    ax,
                                                                    c2,
                                                                ))
                                                            }
                                                            _ => {
                                                                let c3 =
                                                                    dag.find(SymNode::Const(3))?;
                                                                let c0 =
                                                                    dag.find(SymNode::Const(0))?;
                                                                let and3 =
                                                                    dag.find(SymNode::AluVal {
                                                                        bin_op: AluOp::And,
                                                                        w: Width::W64,
                                                                        a: n,
                                                                        b: c3,
                                                                        cf_in: AbsFlagPub::Const(
                                                                            false,
                                                                        ),
                                                                    })?;
                                                                ctx.find_step(&Constraint::Eq {
                                                                    a: and3,
                                                                    b: c0,
                                                                })?;
                                                                let c2 = dag.const_u64(2);
                                                                Some(dag.shift_val(
                                                                    Width::W64,
                                                                    ShiftOp::Shr,
                                                                    n,
                                                                    c2,
                                                                ))
                                                            }
                                                        }
                                                    };
                                                if let (Some(qh), Some(qb)) = (
                                                    div4_of(&mut h_dag, &snap_ctx, cand_h),
                                                    div4_of(back_dag, back_ctx, cand_b),
                                                ) {
                                                    let m_b = back_dag.const_u64(m_val);
                                                    if snap_ctx
                                                        .prove_ult(&mut h_dag, zero_h, qh)
                                                        .is_some()
                                                        && back_ctx
                                                            .prove_ult(back_dag, m_b, qb)
                                                            .is_some()
                                                    {
                                                        push_unique_constraint(
                                                            &mut h_assumptions,
                                                            Constraint::Ult { a: m_iter, b: qh },
                                                        );
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if s > 1 && gen_n != step_term {
                            let s_b = back_dag.const_u64(s);
                            if snap_ctx.prove_ult(&mut h_dag, zero_h, cand_h).is_some()
                                && back_ctx.prove_ult(back_dag, s_b, cand_b).is_some()
                            {
                                push_unique_constraint(
                                    &mut h_assumptions,
                                    Constraint::Ult {
                                        a: step_term,
                                        b: cand_h,
                                    },
                                );
                            }
                        }
                    }
                }
                AffineStride::Neg(s) => {
                    if s == 1 && h_dag.eval_ground_u64(cg.snap_node) == Some(0) {
                        continue;
                    }
                    let s_h = h_dag.const_u64(s);
                    let s_b = back_dag.const_u64(s);
                    if snap_ctx
                        .prove_ule(&mut h_dag, zero_h, cg.snap_node)
                        .is_some()
                        && back_ctx.prove_ule(back_dag, s_b, cg.snap_in_back).is_some()
                    {
                        push_unique_constraint(
                            &mut h_assumptions,
                            Constraint::Ule {
                                a: step_term,
                                b: cg.snap_node,
                            },
                        );
                    }
                    // Reverse-scan loop starting at `Dec(x)` (`x - 1`) with exit `cmp $-1, r; je`:
                    // when `x >= 1`, `step_term <= x` holds on both entry (`0 <= x`) and back-edge (`1 <= x`),
                    // even when `x == 1` (`Dec(x) == 0`, so `1 <= Dec(x)` does not hold!).
                    if s == 1 {
                        let unwrap_dec1 = |dag: &SymDag, n: u16| -> Option<u16> {
                            match dag.nodes.get(n as usize).copied() {
                                Some(SymNode::UnaryVal {
                                    un_op: UnaryOp::Dec,
                                    w: Width::W64,
                                    a: bx,
                                }) => Some(bx),
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: bx,
                                    b: c1,
                                    cf_in: AbsFlagPub::Const(false),
                                }) if dag.const_of(c1) == Some(1) => Some(bx),
                                Some(SymNode::AddrVal {
                                    base: Some(bx),
                                    index: None,
                                    disp: u64::MAX,
                                    mask: u64::MAX,
                                    ..
                                }) => Some(bx),
                                _ => None,
                            }
                        };
                        if let (Some(dec_base_h), Some(dec_base_b)) = (
                            unwrap_dec1(&h_dag, cg.snap_node),
                            unwrap_dec1(back_dag, cg.snap_in_back),
                        ) {
                            if snap_ctx.prove_ule(&mut h_dag, one_h, dec_base_h).is_some()
                                && back_ctx.prove_ule(back_dag, one_b, dec_base_b).is_some()
                            {
                                push_unique_constraint(
                                    &mut h_assumptions,
                                    Constraint::Ule {
                                        a: step_term,
                                        b: dec_base_h,
                                    },
                                );
                            }
                        }
                    }
                    if snap_ctx.prove_ule(&mut h_dag, s_h, cg.snap_node).is_some()
                        && back_ctx.prove_ule(back_dag, s_b, cg.back_node).is_some()
                    {
                        push_unique_constraint(
                            &mut h_assumptions,
                            Constraint::Ule { a: s_h, b: gen_n },
                        );
                        if s == 1 {
                            push_unique_constraint(
                                &mut h_assumptions,
                                Constraint::Ult {
                                    a: step_term,
                                    b: cg.snap_node,
                                },
                            );
                        }
                    }
                    for &(cand_h, cand_b, is_latch) in &bound_cands {
                        if !is_latch {
                            continue;
                        }
                        if snap_ctx
                            .prove_ult(&mut h_dag, cand_h, cg.snap_node)
                            .is_some()
                            && back_ctx.prove_ult(back_dag, cand_b, cg.back_node).is_some()
                        {
                            push_unique_constraint(
                                &mut h_assumptions,
                                Constraint::Ult {
                                    a: cand_h,
                                    b: gen_n,
                                },
                            );
                        } else if snap_ctx
                            .prove_ule(&mut h_dag, cand_h, cg.snap_node)
                            .is_some()
                            && back_ctx.prove_ule(back_dag, cand_b, cg.back_node).is_some()
                        {
                            push_unique_constraint(
                                &mut h_assumptions,
                                Constraint::Ule {
                                    a: cand_h,
                                    b: gen_n,
                                },
                            );
                        }
                    }
                    if let (Some(v_iter_n), Some(c0)) =
                        (v_iter_opt, h_dag.eval_ground_u64(cg.snap_node))
                    {
                        if s > 1 {
                            for &(cand_h, cand_b, is_latch) in &bound_cands {
                                if !is_latch {
                                    continue;
                                }
                                if let Some(lim) = h_dag.eval_ground_u64(cand_h) {
                                    if lim < c0
                                        && snap_ctx
                                            .prove_ult(&mut h_dag, cand_h, cg.snap_node)
                                            .is_some()
                                        && back_ctx
                                            .prove_ult(back_dag, cand_b, cg.back_node)
                                            .is_some()
                                    {
                                        let max_iters = (c0 - lim).div_ceil(s);
                                        if max_iters > 1 {
                                            let mi_h = h_dag.const_u64(max_iters);
                                            push_unique_constraint(
                                                &mut h_assumptions,
                                                Constraint::Ult {
                                                    a: v_iter_n,
                                                    b: mi_h,
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Preserve pairwise inductive ordering between non-affine GPRs (e.g. `cur_s <= cur_e`
    // across `verify_tls13_cert_chain`'s rotated loop header `0x140053a0d`).
    for (i, &(cgi, vi)) in non_affine_gen_nodes.iter().enumerate() {
        if cgi.reg == 4 {
            continue;
        }
        for (k, &(cgk, vk)) in non_affine_gen_nodes.iter().enumerate() {
            if i == k || cgk.reg == 4 || vi == vk {
                continue;
            }
            if snap_ctx
                .prove_ult(&mut h_dag, cgi.snap_node, cgk.snap_node)
                .is_some()
                && back_ctx
                    .prove_ult(back_dag, cgi.back_node, cgk.back_node)
                    .is_some()
            {
                push_unique_constraint(&mut h_assumptions, Constraint::Ult { a: vi, b: vk });
            } else if snap_ctx
                .prove_ule(&mut h_dag, cgi.snap_node, cgk.snap_node)
                .is_some()
                && back_ctx
                    .prove_ule(back_dag, cgi.back_node, cgk.back_node)
                    .is_some()
            {
                push_unique_constraint(&mut h_assumptions, Constraint::Ule { a: vi, b: vk });
            }
        }
    }

    for &(cg, vp_n) in &non_affine_gen_nodes {
        let mut emitted_sub_lb = false;
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: sub_end_h,
            cf_in: AbsFlagPub::Const(false),
            ..
        }) = h_dag.nodes.get(vp_n as usize).copied()
        {
            for &(_, end_h, _, imm) in &latch_sub_slacks {
                if end_h != sub_end_h {
                    continue;
                }
                for k in [imm + 1, imm] {
                    if !(2..=64).contains(&k) {
                        continue;
                    }
                    let kh = h_dag.const_u64(k);
                    let kb = back_dag.const_u64(k);
                    if snap_ctx.prove_ule(&mut h_dag, kh, cg.snap_node).is_some()
                        && back_ctx.prove_ule(back_dag, kb, cg.back_node).is_some()
                    {
                        push_unique_constraint(
                            &mut h_assumptions,
                            Constraint::Ule { a: kh, b: vp_n },
                        );
                        emitted_sub_lb = true;
                        break;
                    }
                }
                if emitted_sub_lb {
                    break;
                }
            }
        }
        if !emitted_sub_lb
            && snap_ctx
                .prove_ule(&mut h_dag, one_h, cg.snap_node)
                .is_some()
            && back_ctx.prove_ule(back_dag, one_b, cg.back_node).is_some()
        {
            push_unique_constraint(&mut h_assumptions, Constraint::Ule { a: one_h, b: vp_n });
        }
        for &(cand_h, cand_b, _is_latch) in &bound_cands {
            if snap_ctx
                .prove_ult(&mut h_dag, cg.snap_node, cand_h)
                .is_some()
                && back_ctx.prove_ult(back_dag, cg.back_node, cand_b).is_some()
            {
                push_unique_constraint(&mut h_assumptions, Constraint::Ult { a: vp_n, b: cand_h });
            } else if snap_ctx
                .prove_ule(&mut h_dag, cg.snap_node, cand_h)
                .is_some()
                && back_ctx.prove_ule(back_dag, cg.back_node, cand_b).is_some()
            {
                push_unique_constraint(&mut h_assumptions, Constraint::Ule { a: vp_n, b: cand_h });
            }
        }
        // For `while end - pos >= k` loops (`Sub(end, pos) > imm` / `>= imm`), synthesize
        // `Ule(AddrVal(pos, k), end)` (plus `Ult(pos, end)` when `NoOverflowAdd(pos, k)` holds).
        for &(cur_b, end_h, end_b, imm) in &latch_sub_slacks {
            if cg.back_node != cur_b {
                continue;
            }
            for k in [imm + 1, imm] {
                if !(2..=64).contains(&k) {
                    continue;
                }
                let snap_plus_k = h_dag.addr_offset(cg.snap_node, k);
                let back_plus_k = back_dag.addr_offset(cg.back_node, k);
                if snap_ctx.prove_ule(&mut h_dag, snap_plus_k, end_h).is_some()
                    && back_ctx.prove_ule(back_dag, back_plus_k, end_b).is_some()
                {
                    let vp_plus_k = h_dag.addr_offset(vp_n, k);
                    push_unique_constraint(
                        &mut h_assumptions,
                        Constraint::Ule {
                            a: vp_plus_k,
                            b: end_h,
                        },
                    );
                    let kh = h_dag.const_u64(k);
                    let kb = back_dag.const_u64(k);
                    if snap_ctx
                        .prove_no_overflow_add(&mut h_dag, cg.snap_node, kh)
                        .is_some()
                        && back_ctx
                            .prove_no_overflow_add(back_dag, cg.back_node, kb)
                            .is_some()
                    {
                        push_unique_constraint(
                            &mut h_assumptions,
                            Constraint::Ult { a: vp_n, b: end_h },
                        );
                    }
                    break;
                }
            }
        }
        // When `had_sym_latch` skipped constant unchanged GPRs (e.g. `rdx = out_body.len() = 4096`
        // in `http_copy_body_from_desc`), still test them as `Ule` capacity bounds for non-affine
        // accumulators like `out_pos` (`0 <= out_pos <= out_body.len()`).
        if had_sym_latch {
            for &(ur, uh, _ub) in &unchanged_gprs {
                if ur == 4 {
                    continue;
                }
                if let Some(gv) = h_dag.eval_ground_u64(uh) {
                    if gv > 1 && gv <= MAX_ABS_STRIDE {
                        let ch = h_dag.const_u64(gv);
                        let cb = back_dag.const_u64(gv);
                        if !bound_cands.iter().any(|&(eh, _, _)| eh == ch)
                            && snap_ctx.prove_ule(&mut h_dag, cg.snap_node, ch).is_some()
                            && back_ctx.prove_ule(back_dag, cg.back_node, cb).is_some()
                        {
                            push_unique_constraint(
                                &mut h_assumptions,
                                Constraint::Ule { a: vp_n, b: ch },
                            );
                        }
                    }
                }
            }
        }
        // Mirror `widen_header_slot`'s constant-cap inheritance: when a non-affine GPR
        // accumulator starts at a small constant (e.g. `hs_len = 0`) or shares a tight
        // constant upper bound with its symbolic back-edge value (e.g. `hs_len + plen <= 12288`),
        // emit `Ule(vp_n, Const(ub))` when provable on both `snap` and `back`.
        if back_dag.eval_ground_u64(cg.back_node).is_none() {
            if let Some(ub) = back_ctx.tight_const_max_of(back_dag, cg.back_node) {
                if ub > 1 && ub <= MAX_ABS_STRIDE {
                    let ch = h_dag.const_u64(ub);
                    let cb = back_dag.const_u64(ub);
                    if snap_ctx.prove_ule(&mut h_dag, cg.snap_node, ch).is_some()
                        && back_ctx.prove_ule(back_dag, cg.back_node, cb).is_some()
                    {
                        push_unique_constraint(
                            &mut h_assumptions,
                            Constraint::Ule { a: vp_n, b: ch },
                        );
                    }
                }
            }
        }
    }

    // Static loop-body capacity guards (`cmp $imm, %r; je/jae/ja ...`): emit `Ule(gen_n, imm)`
    // (NOT `Ult`, since `r == imm` is checked inside the loop body before incrementing `r`).
    if !body_cmp_guards.is_empty() {
        for &(cg, st, gen_n, _) in &affine_gen_nodes {
            let AffineStride::Pos(stride) = st else {
                continue;
            };
            for &(gr, imm) in body_cmp_guards {
                if gr == cg.reg && imm > 0 && imm <= MAX_ABS_STRIDE {
                    let imm_h = h_dag.const_u64(imm);
                    let imm_b = back_dag.const_u64(imm);
                    if snap_ctx
                        .prove_ule(&mut h_dag, cg.snap_node, imm_h)
                        .is_some()
                        && back_ctx.prove_ule(back_dag, cg.back_node, imm_b).is_some()
                    {
                        push_unique_constraint(
                            &mut h_assumptions,
                            Constraint::Ule { a: gen_n, b: imm_h },
                        );
                        // For strided unrolled counters (`gen_n = c0 + stride * v_iter`, e.g.
                        // `cmp $0x60, %rcx; je` with stride `+2`), also emit `Ule(v_iter, q)`
                        // where `q = (imm - c0) / stride` so `MulNeContrapos` (`Ne(v_iter, q)`)
                        // proves `Ult(v_iter, q) ==> Ule(v_iter + 1, q)` on the inductive back-edge!
                        if stride > 1 {
                            if let (Some(v_iter_n), Some(c0)) =
                                (v_iter_opt, h_dag.eval_ground_u64(cg.snap_node))
                            {
                                if imm >= c0 && (imm - c0) % stride == 0 {
                                    let q = (imm - c0) / stride;
                                    if q >= 1 {
                                        let q_h = h_dag.const_u64(q);
                                        push_unique_constraint(
                                            &mut h_assumptions,
                                            Constraint::Ule {
                                                a: v_iter_n,
                                                b: q_h,
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        for &(cg, vp_n) in &non_affine_gen_nodes {
            for &(gr, imm) in body_cmp_guards {
                if gr == cg.reg && imm > 0 && imm <= MAX_ABS_STRIDE {
                    let imm_h = h_dag.const_u64(imm);
                    let imm_b = back_dag.const_u64(imm);
                    if snap_ctx
                        .prove_ule(&mut h_dag, cg.snap_node, imm_h)
                        .is_some()
                        && back_ctx.prove_ule(back_dag, cg.back_node, imm_b).is_some()
                    {
                        push_unique_constraint(
                            &mut h_assumptions,
                            Constraint::Ule { a: vp_n, b: imm_h },
                        );
                    }
                }
            }
        }
    }

    for &(sq, bq, vp_n) in &stack_slot_iv_nodes {
        let non_ground =
            h_dag.eval_ground_u64(sq).is_none() || back_dag.eval_ground_u64(bq).is_none();
        for &(cand_h, cand_b, is_latch) in &bound_cands {
            if cand_h == sq || cand_b == bq {
                continue;
            }
            if snap_ctx.prove_ult(&mut h_dag, sq, cand_h).is_some()
                && back_ctx.prove_ult(back_dag, bq, cand_b).is_some()
            {
                push_unique_constraint(&mut h_assumptions, Constraint::Ult { a: vp_n, b: cand_h });
            } else if (is_latch || non_ground)
                && snap_ctx.prove_ule(&mut h_dag, sq, cand_h).is_some()
                && back_ctx.prove_ule(back_dag, bq, cand_b).is_some()
            {
                push_unique_constraint(&mut h_assumptions, Constraint::Ule { a: vp_n, b: cand_h });
            }
            if is_m3
                && (is_latch
                    || h_dag
                        .const_of(cand_h)
                        .is_some_and(|v| v > 4 && v <= MAX_ABS_STRIDE))
            {
                let sn0 = h_dag.nodes.len();
                let ss0 = snap_ctx.steps.len();
                let bn0 = back_dag.nodes.len();
                let bs0 = back_ctx.steps.len();
                let sq4 = h_dag.addr_offset(sq, 4);
                let bq4 = back_dag.addr_offset(bq, 4);
                if snap_ctx.prove_ule(&mut h_dag, sq4, cand_h).is_some()
                    && back_ctx.prove_ule(back_dag, bq4, cand_b).is_some()
                {
                    let vp4 = h_dag.addr_offset(vp_n, 4);
                    push_unique_constraint(
                        &mut h_assumptions,
                        Constraint::Ule { a: vp4, b: cand_h },
                    );
                } else {
                    snap_ctx.rollback_to(&mut h_dag, ss0, sn0);
                    back_ctx.rollback_to(back_dag, bs0, bn0);
                }
            }
        }
    }

    // 5b. Synthesize inductive `PubMemRange`s (`Case B1`, `Case B2`, `Case A`) for `back_prs` over
    // non-DMA non-`PubUnknown` regions. `widen_header_slot` monotonically drops any non-inductive range.
    if !back_prs.is_empty() {
        let mut iv_triples: Vec<(u16, u16, u16)> = Vec::with_capacity(
            affine_gen_nodes.len() + non_affine_gen_nodes.len() + stack_slot_iv_nodes.len(),
        );
        for &(cg, _, gen_n, _) in &affine_gen_nodes {
            iv_triples.push((cg.snap_node, cg.back_node, gen_n));
        }
        for &(cg, gen_n) in &non_affine_gen_nodes {
            iv_triples.push((cg.snap_node, cg.back_node, gen_n));
        }
        for &(sq, bq, vp_n) in &stack_slot_iv_nodes {
            iv_triples.push((sq, bq, vp_n));
        }
        for &dpr in back_prs {
            let Some(&reg) = regions.get(dpr.region_idx as usize) else {
                continue;
            };
            if !uws_x86_ct::symbolic::domain::region_uses_overrides_exec(reg.kind)
                || reg.is_dma
                || matches!(
                    reg.default_class,
                    uws_x86_ct::symbolic::domain::RegionDefault::PubUnknown
                )
            {
                continue;
            }
            let Some(off_h) =
                try_import_outer_node(back_dag, dpr.off_node, outer_num_vars, &mut h_dag)
            else {
                continue;
            };
            let existing_idx = h_prs.iter().position(|spr| {
                spr.region_idx == dpr.region_idx
                    && (spr.off_node == off_h
                        || snap_ctx.prove_eq(&mut h_dag, spr.off_node, off_h).is_some())
            });
            let mut ind_len_opt: Option<u16> = None;
            // Case B1: direct IV length (`dpr.len_node == bn` and `snap_len == sn` or `sn == 0`).
            for &(sn, bn, gn) in &iv_triples {
                let back_len_eq =
                    dpr.len_node == bn || back_ctx.prove_eq(back_dag, dpr.len_node, bn).is_some();
                if !back_len_eq {
                    continue;
                }
                let snap_ok = if let Some(ei) = existing_idx {
                    let sl = h_prs[ei].len_node;
                    sl == sn || snap_ctx.prove_eq(&mut h_dag, sl, sn).is_some()
                } else {
                    h_dag.eval_ground_u64(sn) == Some(0)
                };
                if snap_ok {
                    ind_len_opt = Some(gn);
                    break;
                }
            }
            // Case B2: offset-based cursor (`pos == off_b + len`).
            if ind_len_opt.is_none() {
                if let Some(off_b) = back_dag.eval_ground_u64(dpr.off_node) {
                    if off_b > 0 {
                        let end_b = back_dag.addr_offset(dpr.len_node, off_b);
                        for &(sn, bn, gn) in &iv_triples {
                            let back_end_eq =
                                bn == end_b || back_ctx.prove_eq(back_dag, bn, end_b).is_some();
                            if !back_end_eq {
                                continue;
                            }
                            let snap_ok = if let Some(ei) = existing_idx {
                                let exp_sn = h_dag.addr_offset(h_prs[ei].len_node, off_b);
                                sn == exp_sn || snap_ctx.prove_eq(&mut h_dag, sn, exp_sn).is_some()
                            } else {
                                sn == off_h || snap_ctx.prove_eq(&mut h_dag, sn, off_h).is_some()
                            };
                            if snap_ok {
                                ind_len_opt =
                                    Some(h_dag.alu_val(Width::W64, AluOp::Sub, gn, off_h));
                                break;
                            }
                        }
                    }
                }
            }
            // Case A: constant-stride `v_iter` growth (`len0 + stride * v_iter`).
            let mut case_a_len0_opt: Option<u64> = None;
            if ind_len_opt.is_none() {
                if let Some(v_iter_n) = v_iter_opt {
                    if let Some(len1) = back_dag.eval_ground_u64(dpr.len_node) {
                        let len0_ok = match existing_idx {
                            Some(ei) => h_dag.eval_ground_u64(h_prs[ei].len_node),
                            None => Some(0),
                        };
                        if let Some(len0) = len0_ok {
                            if len1 > len0 && (len1 - len0) <= 64 {
                                let stride = len1 - len0;
                                let step = if stride == 1 {
                                    v_iter_n
                                } else {
                                    let sn = h_dag.const_u64(stride);
                                    h_dag.mul_lo(Width::W64, false, v_iter_n, sn)
                                };
                                let ind_len = if len0 == 0 {
                                    step
                                } else {
                                    h_dag.addr_offset(step, len0)
                                };
                                case_a_len0_opt = Some(len0);
                                ind_len_opt = Some(ind_len);
                            }
                        }
                    } else if let Some(ei) = existing_idx {
                        let len0_h = h_prs[ei].len_node;
                        if let Some(len0_b) =
                            try_import_outer_node(&h_dag, len0_h, outer_num_vars, back_dag)
                        {
                            let mut stride_opt: Option<u64> = None;
                            let len_node_val = back_dag.nodes[dpr.len_node as usize];
                            match len_node_val {
                                SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a,
                                    b,
                                    cf_in: AbsFlagPub::Const(false),
                                } => {
                                    if let Some(s) = back_dag.eval_ground_u64(b) {
                                        if (1..=64).contains(&s)
                                            && (a == len0_b
                                                || back_ctx.prove_eq(back_dag, a, len0_b).is_some())
                                        {
                                            stride_opt = Some(s);
                                        }
                                    }
                                    if stride_opt.is_none() {
                                        if let Some(s) = back_dag.eval_ground_u64(a) {
                                            if (1..=64).contains(&s)
                                                && (b == len0_b
                                                    || back_ctx
                                                        .prove_eq(back_dag, b, len0_b)
                                                        .is_some())
                                            {
                                                stride_opt = Some(s);
                                            }
                                        }
                                    }
                                }
                                SymNode::AddrVal {
                                    base: Some(a),
                                    index: None,
                                    disp,
                                    mask: u64::MAX,
                                    ..
                                } if (1..=64).contains(&disp) => {
                                    if a == len0_b
                                        || back_ctx.prove_eq(back_dag, a, len0_b).is_some()
                                    {
                                        stride_opt = Some(disp);
                                    }
                                }
                                _ => {}
                            }
                            if let Some(stride) = stride_opt {
                                let step = if stride == 1 {
                                    v_iter_n
                                } else {
                                    let sn = h_dag.const_u64(stride);
                                    h_dag.mul_lo(Width::W64, false, v_iter_n, sn)
                                };
                                ind_len_opt =
                                    Some(h_dag.alu_val(Width::W64, AluOp::Add, len0_h, step));
                            }
                        }
                    }
                }
            }
            // Case C: loop-carried invariant `PubMemRange` from peeled iteration 0 / `back_prs`
            // that is not already backed by `back_ovs` (e.g. cleared across `call memcpy` / `rep`,
            // while skipping ranges redundantly promoted from `dest_ovs` by B4b).
            if is_m3
                && ind_len_opt.is_none()
                && existing_idx.is_none_or(|ei| {
                    matches!(
                        (
                            back_dag.eval_ground_u64(dpr.len_node),
                            h_dag.eval_ground_u64(h_prs[ei].len_node),
                        ),
                        (Some(dl), Some(hl)) if dl > hl
                    )
                })
                && secrecy_back_pr_has_uncovered_ov(back_dag, back_ovs, dpr)
            {
                if let Some(len_h) =
                    try_import_outer_node(back_dag, dpr.len_node, outer_num_vars, &mut h_dag)
                {
                    let already_covered =
                        match (h_dag.eval_ground_u64(off_h), h_dag.eval_ground_u64(len_h)) {
                            (Some(po), Some(pl)) => po.checked_add(pl).is_some_and(|pe| {
                                h_prs.iter().enumerate().any(|(si, spr)| {
                                    existing_idx != Some(si)
                                        && spr.region_idx == dpr.region_idx
                                        && match (
                                            h_dag.eval_ground_u64(spr.off_node),
                                            h_dag.eval_ground_u64(spr.len_node),
                                        ) {
                                            (Some(spo), Some(spl)) => spo
                                                .checked_add(spl)
                                                .is_some_and(|spe| spo <= po && pe <= spe),
                                            _ => false,
                                        }
                                })
                            }),
                            _ => false,
                        };
                    if !already_covered {
                        ind_len_opt = Some(len_h);
                    }
                }
            }
            if let Some(ind_len) = ind_len_opt {
                let mut updated = false;
                if let Some(ei) = existing_idx {
                    let old_len_n = h_prs[ei].len_node;
                    if old_len_n != ind_len {
                        let novf_ok = back_ctx
                            .prove_no_overflow_add(back_dag, dpr.off_node, dpr.len_node)
                            .is_some()
                            && (case_a_len0_opt == Some(0)
                                || snap_ctx
                                    .prove_no_overflow_add(&mut h_dag, off_h, old_len_n)
                                    .is_some());
                        h_prs[ei].len_node = ind_len;
                        if novf_ok {
                            push_unique_constraint(
                                &mut h_assumptions,
                                Constraint::NoOverflowAdd {
                                    a: off_h,
                                    b: ind_len,
                                },
                            );
                        }
                        updated = true;
                    }
                } else if h_prs.len() < uws_x86_ct::symbolic::cert::MAX_PUB_RANGES {
                    h_prs.push(uws_x86_ct::symbolic::cert::PubMemRange {
                        region_idx: dpr.region_idx,
                        off_node: off_h,
                        len_node: ind_len,
                    });
                    if back_ctx
                        .prove_no_overflow_add(back_dag, dpr.off_node, dpr.len_node)
                        .is_some()
                    {
                        push_unique_constraint(
                            &mut h_assumptions,
                            Constraint::NoOverflowAdd {
                                a: off_h,
                                b: ind_len,
                            },
                        );
                    }
                    updated = true;
                }
                let _ = updated;
            }
        }
    }

    if is_m3 {
        prune_secrecy_pr_covered_ovs(&h_dag, num_func_vars, regions, &h_prs, &mut h_ovs, 384, 512);
    }

    // Prune dead pre-loop assumptions over variables unreachable from live state (`regions`,
    // `h_regs`, `h_flags`, `h_ovs`, `h_prs`, `header_vars`, `0..num_func_vars`) and compact `outer_vars`
    // so sibling pre-loop branches (e.g. `GET`/`HEAD`, `HTTP/1.1`/`1.0`) directly subsume into
    // the same loop header without re-exploring the loop body.
    let mut final_outer_vars = outer_num_vars;
    {
        let n = h_dag.nodes.len();
        let mut live_node = vec![false; n];
        let mark_idx = |idx: u16, live: &mut [bool]| {
            if (idx as usize) < live.len() {
                live[idx as usize] = true;
            }
        };
        let mark_byte = |b: AbsByte, live: &mut [bool]| {
            if let AbsByte::PubExpr { node, .. } = b {
                mark_idx(node, live);
            }
        };
        let mark_byte_pub = |b: AbsBytePub, live: &mut [bool]| {
            if let AbsBytePub::SymByte { node, .. } = b {
                mark_idx(node, live);
            }
        };
        let mark_flag = |f: AbsFlag, live: &mut [bool]| {
            if let AbsFlag::Sym(node) = f {
                mark_idx(node, live);
            }
        };
        let mark_flag_pub = |f: AbsFlagPub, live: &mut [bool]| {
            if let AbsFlagPub::Sym(node) = f {
                mark_idx(node, live);
            }
        };
        for r in regions {
            mark_idx(r.base_node, &mut live_node);
            mark_idx(r.len_node, &mut live_node);
        }
        for &b in &h_regs {
            mark_byte(b, &mut live_node);
        }
        for f in [
            h_flags.cf,
            h_flags.pf,
            h_flags.af,
            h_flags.zf,
            h_flags.sf,
            h_flags.of,
            h_flags.df,
            h_flags.if_flag,
        ] {
            mark_flag(f, &mut live_node);
        }
        for ov in &h_ovs {
            mark_byte(ov.val, &mut live_node);
        }
        for pr in &h_prs {
            mark_idx(pr.off_node, &mut live_node);
            mark_idx(pr.len_node, &mut live_node);
        }
        for i in (0..n).rev() {
            if !live_node[i] {
                continue;
            }
            match h_dag.nodes[i] {
                SymNode::Const(_) | SymNode::Var(_) => {}
                SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
                    mark_idx(a, &mut live_node);
                    mark_idx(b, &mut live_node);
                    mark_flag_pub(cf_in, &mut live_node);
                }
                SymNode::UnaryVal { a, .. }
                | SymNode::SignExt { a, .. }
                | SymNode::CqoVal { a, .. }
                | SymNode::LoadPub { addr: a, .. }
                | SymNode::UnaryFlag { a, .. } => {
                    mark_idx(a, &mut live_node);
                }
                SymNode::ShiftVal { a, cnt, .. }
                | SymNode::ShiftFlag { a, cnt, .. }
                | SymNode::BitSetVal {
                    a, bit_off: cnt, ..
                }
                | SymNode::BtCf {
                    a, bit_off: cnt, ..
                } => {
                    mark_idx(a, &mut live_node);
                    mark_idx(cnt, &mut live_node);
                }
                SymNode::DoubleShiftVal { dst, src, cnt, .. }
                | SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
                    mark_idx(dst, &mut live_node);
                    mark_idx(src, &mut live_node);
                    mark_idx(cnt, &mut live_node);
                }
                SymNode::AddrVal { base, index, .. } => {
                    if let Some(b) = base {
                        mark_idx(b, &mut live_node);
                    }
                    if let Some(ix) = index {
                        mark_idx(ix, &mut live_node);
                    }
                }
                SymNode::MulLo { a, b, .. }
                | SymNode::MulHi { a, b, .. }
                | SymNode::MulOvf { a, b, .. } => {
                    mark_idx(a, &mut live_node);
                    mark_idx(b, &mut live_node);
                }
                SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
                    mark_idx(lo, &mut live_node);
                    mark_idx(hi, &mut live_node);
                    mark_idx(div, &mut live_node);
                }
                SymNode::Ite { cond, t_val, f_val } => {
                    mark_flag_pub(cond, &mut live_node);
                    mark_idx(t_val, &mut live_node);
                    mark_idx(f_val, &mut live_node);
                }
                SymNode::SetccVal { cond } => {
                    mark_flag_pub(cond, &mut live_node);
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
                    for bp in [b0, b1, b2, b3, b4, b5, b6, b7] {
                        mark_byte_pub(bp, &mut live_node);
                    }
                }
                SymNode::CondCode {
                    cf, pf, zf, sf, of, ..
                } => {
                    for f in [cf, pf, zf, sf, of] {
                        mark_flag(f, &mut live_node);
                    }
                }
            }
        }
        let mut live_var = vec![false; h_dag.num_vars as usize];
        for v in 0..(num_func_vars as usize).min(live_var.len()) {
            live_var[v] = true;
        }
        for v in (outer_num_vars as usize)..live_var.len() {
            live_var[v] = true;
        }
        for i in 0..n {
            if live_node[i] {
                if let SymNode::Var(v) = h_dag.nodes[i] {
                    if (v as usize) < live_var.len() {
                        live_var[v as usize] = true;
                    }
                }
            }
        }
        let any_dead_outer = (0..outer_num_vars as usize).any(|v| !live_var[v]);
        let has_dead_outer = prune_dead_assumps && snap.assumptions.len() > 64 && any_dead_outer;
        if any_dead_outer {
            let mut node_ok = vec![false; n];
            let flag_pub_ok = |f: AbsFlagPub, ok: &[bool]| match f {
                AbsFlagPub::Const(_) => true,
                AbsFlagPub::Sym(idx) => (idx as usize) < ok.len() && ok[idx as usize],
            };
            let flag_ok = |f: AbsFlag, ok: &[bool]| match f {
                AbsFlag::Const(_) | AbsFlag::Secret => true,
                AbsFlag::Sym(idx) => (idx as usize) < ok.len() && ok[idx as usize],
            };
            let byte_pub_ok = |b: AbsBytePub, ok: &[bool]| match b {
                AbsBytePub::Const(_) => true,
                AbsBytePub::SymByte { node, .. } => (node as usize) < ok.len() && ok[node as usize],
            };
            for i in 0..n {
                node_ok[i] = match h_dag.nodes[i] {
                    SymNode::Const(_) => true,
                    SymNode::Var(v) => (v as usize) < live_var.len() && live_var[v as usize],
                    SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
                        node_ok[a as usize] && node_ok[b as usize] && flag_pub_ok(cf_in, &node_ok)
                    }
                    SymNode::UnaryVal { a, .. }
                    | SymNode::SignExt { a, .. }
                    | SymNode::CqoVal { a, .. }
                    | SymNode::LoadPub { addr: a, .. }
                    | SymNode::UnaryFlag { a, .. } => node_ok[a as usize],
                    SymNode::ShiftVal { a, cnt, .. }
                    | SymNode::ShiftFlag { a, cnt, .. }
                    | SymNode::BitSetVal {
                        a, bit_off: cnt, ..
                    }
                    | SymNode::BtCf {
                        a, bit_off: cnt, ..
                    } => node_ok[a as usize] && node_ok[cnt as usize],
                    SymNode::DoubleShiftVal { dst, src, cnt, .. }
                    | SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
                        node_ok[dst as usize] && node_ok[src as usize] && node_ok[cnt as usize]
                    }
                    SymNode::AddrVal { base, index, .. } => {
                        base.is_none_or(|b| node_ok[b as usize])
                            && index.is_none_or(|ix| node_ok[ix as usize])
                    }
                    SymNode::MulLo { a, b, .. }
                    | SymNode::MulHi { a, b, .. }
                    | SymNode::MulOvf { a, b, .. } => node_ok[a as usize] && node_ok[b as usize],
                    SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
                        node_ok[lo as usize] && node_ok[hi as usize] && node_ok[div as usize]
                    }
                    SymNode::Ite { cond, t_val, f_val } => {
                        flag_pub_ok(cond, &node_ok)
                            && node_ok[t_val as usize]
                            && node_ok[f_val as usize]
                    }
                    SymNode::SetccVal { cond } => flag_pub_ok(cond, &node_ok),
                    SymNode::PackBytes {
                        b0,
                        b1,
                        b2,
                        b3,
                        b4,
                        b5,
                        b6,
                        b7,
                    } => [b0, b1, b2, b3, b4, b5, b6, b7]
                        .into_iter()
                        .all(|bp| byte_pub_ok(bp, &node_ok)),
                    SymNode::CondCode {
                        cf, pf, zf, sf, of, ..
                    } => [cf, pf, zf, sf, of]
                        .into_iter()
                        .all(|f| flag_ok(f, &node_ok)),
                };
            }
            if !has_dead_outer {
                // Even on inner loops, drop dead-variable `W8` byte-comparison `FlagEq`s
                // (e.g. `byte != 'c'`), which never constrain 64-bit pointer/length bounds.
                // Never drop `W8` boolean combinations of `SetccVal`s (e.g.
                // `dec %rax; cmp $0x800, %rax; setb %al; test %al, %bl; je`), which encode
                // 64-bit range guards on live length variables.
                fn node_has_setcc(nodes: &[SymNode], idx: u16, depth: u8) -> bool {
                    if depth == 0 {
                        return false;
                    }
                    match nodes.get(idx as usize).copied() {
                        Some(SymNode::SetccVal { .. }) => true,
                        Some(SymNode::PackBytes {
                            b0,
                            b1,
                            b2,
                            b3,
                            b4,
                            b5,
                            b6,
                            b7,
                        }) => [b0, b1, b2, b3, b4, b5, b6, b7].into_iter().any(|bp| {
                            matches!(
                                bp,
                                AbsBytePub::SymByte { node, .. }
                                    if node_has_setcc(nodes, node, depth - 1)
                            )
                        }),
                        Some(SymNode::AluVal { a, b, .. }) => {
                            node_has_setcc(nodes, a, depth - 1)
                                || node_has_setcc(nodes, b, depth - 1)
                        }
                        Some(SymNode::UnaryVal { a, .. }) => node_has_setcc(nodes, a, depth - 1),
                        _ => false,
                    }
                }
                let is_pure_w8_alu_flag = |fi: u16| -> bool {
                    matches!(
                        h_dag.nodes.get(fi as usize).copied(),
                        Some(SymNode::AluFlag { w: Width::W8, a, b, .. })
                            if !node_has_setcc(&h_dag.nodes, a, 4)
                                && !node_has_setcc(&h_dag.nodes, b, 4)
                    )
                };
                let is_w8_flag = |fn_idx: u16| -> bool {
                    match h_dag.nodes.get(fn_idx as usize).copied() {
                        Some(SymNode::AluFlag { w: Width::W8, .. }) => is_pure_w8_alu_flag(fn_idx),
                        Some(SymNode::CondCode { cc, cf, zf, .. }) => {
                            let active_f = match cc & 0xfe {
                                0x2 | 0x6 => cf,
                                0x4 => zf,
                                _ => AbsFlag::Secret,
                            };
                            match active_f {
                                AbsFlag::Sym(fi) => is_pure_w8_alu_flag(fi),
                                _ => false,
                            }
                        }
                        _ => false,
                    }
                };
                // On outer loops (`prune_dead_assumps`), also drop dead-variable `FlagEq`s that
                // are completely disconnected from every live variable in the constraint graph
                // (e.g. an unrelated prologue branch `http_rx_len == 0`), while preserving any
                // dead-var chain that transitively constrains a live variable (e.g.
                // `r13 <= min(rx_len, 2048)` where `rx_len` itself is dead).
                let mut uncoupled_drop = vec![false; h_assumptions.len()];
                if prune_dead_assumps {
                    let mut coupled_var = live_var.clone();
                    let mut seen_stamp = vec![0u32; n];
                    let mut stamp = 0u32;
                    let mut stack: Vec<u16> = Vec::new();
                    let mut c_vars: Vec<Vec<u16>> = Vec::with_capacity(h_assumptions.len());
                    for c in &h_assumptions {
                        stamp += 1;
                        stack.clear();
                        match *c {
                            Constraint::FlagEq { flag_node, .. } => stack.push(flag_node),
                            Constraint::Eq { a, b }
                            | Constraint::Ne { a, b }
                            | Constraint::Ult { a, b }
                            | Constraint::Ule { a, b }
                            | Constraint::NoOverflowAdd { a, b }
                            | Constraint::RegionValid { base: a, len: b } => {
                                stack.push(a);
                                stack.push(b);
                            }
                            Constraint::Disjoint { b1, l1, b2, l2 } => {
                                stack.extend_from_slice(&[b1, l1, b2, l2]);
                            }
                            Constraint::DivValid { lo, hi, div, .. } => {
                                stack.extend_from_slice(&[lo, hi, div]);
                            }
                        }
                        let mut vs = Vec::new();
                        while let Some(idx) = stack.pop() {
                            let iu = idx as usize;
                            if iu >= n || seen_stamp[iu] == stamp {
                                continue;
                            }
                            seen_stamp[iu] = stamp;
                            let push_fp = |f: AbsFlagPub, st: &mut Vec<u16>| {
                                if let AbsFlagPub::Sym(fi) = f {
                                    st.push(fi);
                                }
                            };
                            let push_f = |f: AbsFlag, st: &mut Vec<u16>| {
                                if let AbsFlag::Sym(fi) = f {
                                    st.push(fi);
                                }
                            };
                            match h_dag.nodes[iu] {
                                SymNode::Const(_) => {}
                                SymNode::Var(v) => {
                                    if (v as usize) < coupled_var.len() {
                                        vs.push(v);
                                    }
                                }
                                SymNode::AluVal { a, b, cf_in, .. }
                                | SymNode::AluFlag { a, b, cf_in, .. } => {
                                    stack.push(a);
                                    stack.push(b);
                                    push_fp(cf_in, &mut stack);
                                }
                                SymNode::UnaryVal { a, .. }
                                | SymNode::SignExt { a, .. }
                                | SymNode::CqoVal { a, .. }
                                | SymNode::LoadPub { addr: a, .. }
                                | SymNode::UnaryFlag { a, .. } => stack.push(a),
                                SymNode::ShiftVal { a, cnt, .. }
                                | SymNode::ShiftFlag { a, cnt, .. }
                                | SymNode::BitSetVal {
                                    a, bit_off: cnt, ..
                                }
                                | SymNode::BtCf {
                                    a, bit_off: cnt, ..
                                } => {
                                    stack.push(a);
                                    stack.push(cnt);
                                }
                                SymNode::DoubleShiftVal { dst, src, cnt, .. }
                                | SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
                                    stack.extend_from_slice(&[dst, src, cnt]);
                                }
                                SymNode::AddrVal { base, index, .. } => {
                                    if let Some(b) = base {
                                        stack.push(b);
                                    }
                                    if let Some(ix) = index {
                                        stack.push(ix);
                                    }
                                }
                                SymNode::MulLo { a, b, .. }
                                | SymNode::MulHi { a, b, .. }
                                | SymNode::MulOvf { a, b, .. } => {
                                    stack.push(a);
                                    stack.push(b);
                                }
                                SymNode::DivQuot { lo, hi, div, .. }
                                | SymNode::DivRem { lo, hi, div, .. } => {
                                    stack.extend_from_slice(&[lo, hi, div]);
                                }
                                SymNode::Ite { cond, t_val, f_val } => {
                                    push_fp(cond, &mut stack);
                                    stack.push(t_val);
                                    stack.push(f_val);
                                }
                                SymNode::SetccVal { cond } => push_fp(cond, &mut stack),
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
                                    for bp in [b0, b1, b2, b3, b4, b5, b6, b7] {
                                        if let AbsBytePub::SymByte { node, .. } = bp {
                                            stack.push(node);
                                        }
                                    }
                                }
                                SymNode::CondCode {
                                    cf, pf, zf, sf, of, ..
                                } => {
                                    for f in [cf, pf, zf, sf, of] {
                                        push_f(f, &mut stack);
                                    }
                                }
                            }
                        }
                        c_vars.push(vs);
                    }
                    let mut changed = true;
                    while changed {
                        changed = false;
                        for vs in &c_vars {
                            if vs.iter().any(|&v| coupled_var[v as usize]) {
                                for &v in vs {
                                    if !coupled_var[v as usize] {
                                        coupled_var[v as usize] = true;
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    for (ci, vs) in c_vars.iter().enumerate() {
                        if !vs.is_empty() && !vs.iter().any(|&v| coupled_var[v as usize]) {
                            uncoupled_drop[ci] = true;
                        }
                    }
                }
                let mut ci = 0usize;
                h_assumptions.retain(|c| {
                    let drop_uncoupled = uncoupled_drop[ci];
                    ci += 1;
                    !matches!(
                        *c,
                        Constraint::FlagEq { flag_node, .. }
                            if (flag_node as usize) < n
                                && !node_ok[flag_node as usize]
                                && (drop_uncoupled || is_w8_flag(flag_node))
                    )
                });
            }
            if has_dead_outer {
                // Preserve transitive `Ule`/`Ult`/`Eq` facts over live `Var`/`Const` atoms from `snap_ctx`.
                let is_live_atom = |idx: u16| -> bool {
                    (idx as usize) < n
                        && node_ok[idx as usize]
                        && matches!(
                            h_dag.nodes[idx as usize],
                            SymNode::Const(_) | SymNode::Var(_)
                        )
                };
                for st in &snap_ctx.steps {
                    match st.out {
                        Constraint::Ule { a, b } | Constraint::Ult { a, b }
                            if a != b && is_live_atom(a) && is_live_atom(b) =>
                        {
                            let both_const =
                                h_dag.const_of(a).is_some() && h_dag.const_of(b).is_some();
                            let trivial_zero = matches!(st.out, Constraint::Ule { .. })
                                && h_dag.const_of(a) == Some(0);
                            if !both_const && !trivial_zero {
                                push_unique_constraint(&mut h_assumptions, st.out);
                            }
                        }
                        Constraint::Eq { a, b } if a != b && is_live_atom(a) && is_live_atom(b) => {
                            let both_const =
                                h_dag.const_of(a).is_some() && h_dag.const_of(b).is_some();
                            if !both_const {
                                push_unique_constraint(&mut h_assumptions, st.out);
                            }
                        }
                        _ => {}
                    }
                }
                let c_ok = |c: &Constraint| -> bool {
                    match *c {
                        Constraint::Eq { a, b }
                        | Constraint::Ne { a, b }
                        | Constraint::Ult { a, b }
                        | Constraint::Ule { a, b }
                        | Constraint::NoOverflowAdd { a, b }
                        | Constraint::RegionValid { base: a, len: b } => {
                            (a as usize) < n
                                && (b as usize) < n
                                && node_ok[a as usize]
                                && node_ok[b as usize]
                        }
                        Constraint::FlagEq { flag_node, .. } => {
                            (flag_node as usize) < n && node_ok[flag_node as usize]
                        }
                        Constraint::Disjoint { b1, l1, b2, l2 } => [b1, l1, b2, l2]
                            .into_iter()
                            .all(|x| (x as usize) < n && node_ok[x as usize]),
                        Constraint::DivValid { lo, hi, div, .. } => [lo, hi, div]
                            .into_iter()
                            .all(|x| (x as usize) < n && node_ok[x as usize]),
                    }
                };
                h_assumptions.retain(c_ok);

                let min_outer = min_outer_vars.max(num_func_vars);
                let compact_outer = (0..outer_num_vars)
                    .rev()
                    .find(|&v| live_var[v as usize])
                    .map_or(min_outer, |m| (m + 1).max(min_outer));
                if compact_outer < outer_num_vars {
                    for nd in &mut h_dag.nodes {
                        if let SymNode::Var(v) = *nd {
                            if v >= outer_num_vars {
                                *nd = SymNode::Var(v - outer_num_vars + compact_outer);
                            } else if v >= compact_outer {
                                *nd = SymNode::Const(0);
                            }
                        }
                    }
                    h_dag.num_vars = compact_outer + (header_vars.len() as u16);
                    final_outer_vars = compact_outer;
                }
            }
        }
    }

    Ok(SynthesizedHeader {
        outer_vars: final_outer_vars,
        header_vars,
        dag: h_dag,
        assumptions: h_assumptions,
        core: SymCoreState {
            regs: h_regs,
            flags: h_flags,
            rip: snap.rip,
        },
        ovs: h_ovs,
        prs: h_prs,
    })
}

/// Returns `true` iff `dpr` has ground bounds `(po, pl)` with `0 < pl <= 4096` and at least one
/// byte in `[po, po + pl)` is not already covered by a public override in `back_ovs`.
pub fn secrecy_back_pr_has_uncovered_ov(
    back_dag: &SymDag,
    back_ovs: &[TrackedMemByte],
    dpr: uws_x86_ct::symbolic::cert::PubMemRange,
) -> bool {
    let (Some(po), Some(pl)) = (
        back_dag.eval_ground_u64(dpr.off_node),
        back_dag.eval_ground_u64(dpr.len_node),
    ) else {
        return false;
    };
    if pl == 0 || pl > 4096 {
        return false;
    }
    let Some(pe) = po.checked_add(pl) else {
        return false;
    };
    if pe > (u32::MAX as u64) {
        return false;
    }
    let mut covered = vec![false; pl as usize];
    for ov in back_ovs {
        if ov.region_idx == dpr.region_idx {
            let off64 = ov.off as u64;
            if po <= off64 && off64 < pe {
                covered[(off64 - po) as usize] =
                    matches!(ov.val, AbsByte::Const(_) | AbsByte::PubExpr { .. });
            }
        }
    }
    covered.iter().any(|&c| !c)
}

/// Prune M3 overrides on `RegionDefault::Secret` non-DMA regions that are already covered
/// by a constant-bounds `PubMemRange` in `prs`, when `ovs.len() > threshold` and pruning
/// reduces `ovs.len()` to at most `max_after` (e.g. `MAX_M3_STEP_OVS = 512`).
pub fn prune_secrecy_pr_covered_ovs(
    dag: &SymDag,
    num_func_vars: u16,
    regions: &[MemRegionSpec],
    prs: &[uws_x86_ct::symbolic::cert::PubMemRange],
    ovs: &mut Vec<TrackedMemByte>,
    threshold: usize,
    max_after: usize,
) {
    if ovs.len() <= threshold {
        return;
    }
    let mut const_prs: Vec<(u8, u64, u64)> = Vec::new();
    for pr in prs {
        let Some(&reg) = regions.get(pr.region_idx as usize) else {
            continue;
        };
        if !uws_x86_ct::symbolic::domain::region_uses_overrides_exec(reg.kind)
            || reg.is_dma
            || !matches!(
                reg.default_class,
                uws_x86_ct::symbolic::domain::RegionDefault::Secret
            )
            || ovs.iter().any(|ov| {
                ov.region_idx == pr.region_idx
                    && matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
            })
        {
            continue;
        }
        if let (Some(po), Some(pl)) = (dag.const_of(pr.off_node), dag.const_of(pr.len_node)) {
            if !matches!(
                reg.kind,
                uws_x86_ct::symbolic::domain::RegionKind::StackFrame
            ) || pl >= 16
            {
                if let Some(pe) = po.checked_add(pl) {
                    const_prs.push((pr.region_idx, po, pe));
                }
            }
        }
    }
    if const_prs.is_empty() {
        return;
    }
    let mut const_reg_bases: Vec<u64> = regions
        .iter()
        .filter_map(|rg| dag.const_of(rg.base_node))
        .collect();
    const_reg_bases.sort_unstable();
    const_reg_bases.dedup();
    let mut protected_const_offs: std::collections::HashSet<(u8, u32)> =
        std::collections::HashSet::new();
    if !const_reg_bases.is_empty() {
        let mut const_map: std::collections::HashMap<(u8, u32), u8> =
            std::collections::HashMap::new();
        for ov in ovs.iter() {
            if let AbsByte::Const(b) = ov.val {
                let off64 = ov.off as u64;
                if const_prs
                    .iter()
                    .any(|&(r, po, pe)| r == ov.region_idx && po <= off64 && off64 < pe)
                {
                    const_map.insert((ov.region_idx, ov.off), b);
                }
            }
        }
        for &(ridx, base_off) in const_map.keys() {
            if base_off.checked_add(7).is_none() {
                continue;
            }
            let mut bytes = [0u8; 8];
            let mut all_present = true;
            for (k, slot) in bytes.iter_mut().enumerate() {
                if let Some(&b) = const_map.get(&(ridx, base_off + (k as u32))) {
                    *slot = b;
                } else {
                    all_present = false;
                    break;
                }
            }
            if all_present
                && const_reg_bases
                    .binary_search(&u64::from_le_bytes(bytes))
                    .is_ok()
            {
                for k in 0..8u32 {
                    protected_const_offs.insert((ridx, base_off + k));
                }
            }
        }
    }
    let kept: Vec<TrackedMemByte> = ovs
        .iter()
        .copied()
        .filter(|ov| {
            let off64 = ov.off as u64;
            let covered = const_prs
                .iter()
                .any(|&(r, po, pe)| r == ov.region_idx && po <= off64 && off64 < pe);
            if !covered {
                return true;
            }
            match ov.val {
                AbsByte::Param(_) | AbsByte::CallerXmm(_) | AbsByte::Secret => true,
                AbsByte::Const(_) => protected_const_offs.contains(&(ov.region_idx, ov.off)),
                AbsByte::PubExpr { node, .. } => match dag.nodes.get(node as usize) {
                    Some(SymNode::AddrVal { .. }) => true,
                    Some(SymNode::Var(v)) if *v < num_func_vars => true,
                    _ => regions
                        .iter()
                        .any(|rg| rg.base_node == node || rg.len_node == node),
                },
            }
        })
        .collect();
    if kept.len() <= max_after {
        *ovs = kept;
    }
}
