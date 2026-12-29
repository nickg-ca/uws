//! Node embedding, subsumption edge certificates, loop/diamond widening, and exit inference.

use super::state::{
    compact_block_entry_with_pub_ranges, for_each_constraint_root, for_each_sym_node_child,
    prune_dead_assumptions_mask_with_pub_ranges,
};
use super::{
    BlockSlot, DiamondPatch, FailedWidenSig, HeaderBackEdgeFailure, OwnedEdgeCert, OwnedTermCert,
    RetSite, apply_diamond_patch_secrecy_edges,
};
use std::collections::HashSet;
use uws_ct_dag::dag::{
    FxHashMap, ProofCtx, REG_RSP, SymDag, abs_word_from_node, lookup_override_local,
    raw_word_node_w32, raw_word_node_w64, raw_word_node_w64_from_word, write_reg_local,
};

#[inline]
fn build_override_map(ovs: &[TrackedMemByte]) -> FxHashMap<(u8, u32), AbsByte> {
    let mut map = FxHashMap::with_capacity_and_hasher(ovs.len(), Default::default());
    for ov in ovs {
        map.insert((ov.region_idx, ov.off), ov.val);
    }
    map
}

#[inline]
fn lookup_override_abs_fast(
    ovs: &[TrackedMemByte],
    map: Option<&FxHashMap<(u8, u32), AbsByte>>,
    r_idx: u8,
    off: u32,
) -> AbsByte {
    match map {
        Some(m) => m.get(&(r_idx, off)).copied().unwrap_or(AbsByte::Secret),
        None => lookup_override_abs_exec(ovs, ovs.len(), r_idx, off),
    }
}

#[inline]
fn lookup_override_opt_fast(
    ovs: &[TrackedMemByte],
    map: Option<&FxHashMap<(u8, u32), AbsByte>>,
    r_idx: u8,
    off: u32,
) -> Option<AbsByte> {
    match map {
        Some(m) => m.get(&(r_idx, off)).copied(),
        None => lookup_override_local(ovs, r_idx, off),
    }
}
use uws_ct_dag::loops::HeaderVarKind;
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, AbsFlagPub, AbsWord, Constraint, MemRegionSpec, ProofRule, RegionDefault,
    RegionKind, SymFlags, SymNode, TrackedMemByte, abs_byte_eq_exec, abs_flag_eq_exec,
    constraint_eq_exec, lookup_override_abs_exec, map_byte_pub_exec, map_constraint_exec,
    map_flag_exec,
};
use uws_x86_ct::symbolic::step::SymCoreState;

/// Extract a symbolic node representing a `1`/`2`/`4`/`8`-byte public override slice (`Const` or
/// `PubExpr`), padding sub-64-bit slices to 8 bytes with `Const(0)` only when byte layouts mix.
pub(super) fn extract_subword_node(dag: &mut SymDag, bytes: &[AbsByte]) -> Option<u16> {
    if !matches!(bytes.len(), 1 | 2 | 4 | 8)
        || bytes
            .iter()
            .any(|b| matches!(b, AbsByte::Secret | AbsByte::Param(_)))
    {
        return None;
    }
    if bytes.iter().all(|b| matches!(b, AbsByte::Const(_))) {
        let mut val = 0u64;
        for (k, b) in bytes.iter().enumerate() {
            if let AbsByte::Const(c) = *b {
                val |= (c as u64) << (8 * k);
            }
        }
        return Some(dag.const_u64(val));
    }
    if let AbsByte::PubExpr {
        node: n0,
        byte_idx: 0,
    } = bytes[0]
    {
        if bytes.iter().enumerate().all(|(k, b)| {
            matches!(
                *b,
                AbsByte::PubExpr { node, byte_idx } if node == n0 && byte_idx == (k as u8)
            )
        }) {
            return Some(n0);
        }
    }
    let mut padded = [AbsByte::Const(0); 8];
    padded[..bytes.len()].copy_from_slice(bytes);
    raw_word_node_w64_from_word(dag, AbsWord { bytes: padded })
}

/// Embed `dst_nodes[0..dst_len]` into `src_dag` under `var_subst`, returning `node_map`.
pub fn embed_nodes_into_dag(
    dst_nodes: &[SymNode],
    dst_len: usize,
    var_subst: &[u16],
    src_dag: &mut SymDag,
) -> Result<Vec<u16>, String> {
    let mut node_map = Vec::with_capacity(dst_len);
    for i in 0..dst_len {
        let mapped = match dst_nodes[i] {
            SymNode::Var(v) => {
                let sv = *var_subst
                    .get(v as usize)
                    .ok_or_else(|| format!("var_subst missing var {v}"))?;
                sv
            }
            SymNode::Const(c) => src_dag.const_u64(c),
            SymNode::AluVal {
                bin_op,
                w,
                a,
                b,
                cf_in,
            } => {
                let mcf = map_flag_pub_local(cf_in, &node_map);
                src_dag.alu_val_cf(w, bin_op, node_map[a as usize], node_map[b as usize], mcf)
            }
            SymNode::UnaryVal { un_op, w, a } => src_dag.unary_val(w, un_op, node_map[a as usize]),
            SymNode::ShiftVal { sh_op, w, a, cnt } => {
                src_dag.shift_val(w, sh_op, node_map[a as usize], node_map[cnt as usize])
            }
            SymNode::DoubleShiftVal {
                left,
                w,
                dst,
                src,
                cnt,
            } => src_dag.dshift_val(
                left,
                w,
                node_map[dst as usize],
                node_map[src as usize],
                node_map[cnt as usize],
            ),
            SymNode::SignExt { src_w, dst_w, a } => {
                src_dag.sign_ext(src_w, dst_w, node_map[a as usize])
            }
            SymNode::CqoVal { w, a } => src_dag.cqo_val(w, node_map[a as usize]),
            SymNode::MulLo { signed, w, a, b } => {
                src_dag.mul_lo(w, signed, node_map[a as usize], node_map[b as usize])
            }
            SymNode::MulHi { signed, w, a, b } => {
                src_dag.mul_hi(w, signed, node_map[a as usize], node_map[b as usize])
            }
            SymNode::DivQuot {
                signed,
                w,
                lo,
                hi,
                div,
            } => src_dag.div_quot(
                signed,
                w,
                node_map[lo as usize],
                node_map[hi as usize],
                node_map[div as usize],
            ),
            SymNode::DivRem {
                signed,
                w,
                lo,
                hi,
                div,
            } => src_dag.div_rem(
                signed,
                w,
                node_map[lo as usize],
                node_map[hi as usize],
                node_map[div as usize],
            ),
            SymNode::BitSetVal { w, a, bit_off } => {
                src_dag.bit_set_val(w, node_map[a as usize], node_map[bit_off as usize])
            }
            SymNode::SetccVal { cond } => src_dag.setcc_val(map_flag_pub_local(cond, &node_map)),
            SymNode::LoadPub { addr, w } => src_dag.load_pub(node_map[addr as usize], w),
            SymNode::AddrVal {
                base,
                index,
                scale,
                disp,
                mask,
            } => src_dag.addr_val(
                base.map(|b| node_map[b as usize]),
                index.map(|ix| node_map[ix as usize]),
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
            } => src_dag.pack_bytes([
                map_byte_pub_exec(b0, &node_map),
                map_byte_pub_exec(b1, &node_map),
                map_byte_pub_exec(b2, &node_map),
                map_byte_pub_exec(b3, &node_map),
                map_byte_pub_exec(b4, &node_map),
                map_byte_pub_exec(b5, &node_map),
                map_byte_pub_exec(b6, &node_map),
                map_byte_pub_exec(b7, &node_map),
            ]),
            SymNode::Ite { cond, t_val, f_val } => src_dag.ite(
                map_flag_pub_local(cond, &node_map),
                node_map[t_val as usize],
                node_map[f_val as usize],
            ),
            SymNode::AluFlag {
                bin_op,
                w,
                which,
                a,
                b,
                cf_in,
            } => src_dag.alu_flag(
                w,
                bin_op,
                which,
                node_map[a as usize],
                node_map[b as usize],
                map_flag_pub_local(cf_in, &node_map),
            ),
            SymNode::UnaryFlag { un_op, w, which, a } => {
                src_dag.unary_flag(w, un_op, which, node_map[a as usize])
            }
            SymNode::ShiftFlag {
                sh_op,
                w,
                which,
                a,
                cnt,
            } => src_dag.shift_flag(
                w,
                sh_op,
                which,
                node_map[a as usize],
                node_map[cnt as usize],
            ),
            SymNode::DoubleShiftFlag {
                left,
                w,
                which,
                dst,
                src,
                cnt,
            } => src_dag.dshift_flag(
                left,
                w,
                which,
                node_map[dst as usize],
                node_map[src as usize],
                node_map[cnt as usize],
            ),
            SymNode::MulOvf { signed, w, a, b } => {
                src_dag.mul_ovf(signed, w, node_map[a as usize], node_map[b as usize])
            }
            SymNode::BtCf { w, a, bit_off } => {
                src_dag.bt_cf(w, node_map[a as usize], node_map[bit_off as usize])
            }
            SymNode::CondCode {
                cc,
                cf,
                pf,
                zf,
                sf,
                of,
            } => src_dag.intern(SymNode::CondCode {
                cc,
                cf: map_flag_exec(cf, &node_map),
                pf: map_flag_exec(pf, &node_map),
                zf: map_flag_exec(zf, &node_map),
                sf: map_flag_exec(sf, &node_map),
                of: map_flag_exec(of, &node_map),
            }),
        };
        node_map.push(mapped);
    }
    Ok(node_map)
}

pub(super) fn map_flag_pub_local(fp: AbsFlagPub, node_map: &[u16]) -> AbsFlagPub {
    match fp {
        AbsFlagPub::Const(b) => AbsFlagPub::Const(b),
        AbsFlagPub::Sym(n) => AbsFlagPub::Sym(node_map[n as usize]),
    }
}

/// Find or prove a `Constraint::Eq` step equating `sn` to a `SymNode::Const(cv)` whose `si`-th byte equals `c`.
fn prove_pub_expr_byte_const_eq(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    sn: u16,
    si: u8,
    c: u8,
) -> Option<u16> {
    let byte_matches = |cv: u64| ((cv >> (8 * (si as usize))) as u8) == c;
    for (idx, st) in ctx.steps.iter().enumerate() {
        let Constraint::Eq { a, b } = st.out else {
            continue;
        };
        let other = if a == sn {
            b
        } else if b == sn {
            a
        } else {
            continue;
        };
        if let Some(SymNode::Const(cv)) = dag.nodes.get(other as usize).copied() {
            if byte_matches(cv) {
                return u16::try_from(idx).ok();
            }
        }
    }
    if let Some(gv) = dag.eval_ground_u64(sn) {
        if byte_matches(gv) {
            let cn = dag.const_u64(gv);
            if let Some(eq) = ctx.prove_eq(dag, sn, cn) {
                return Some(eq);
            }
        }
    }
    if c == 0 {
        let c0 = dag.const_u64(0);
        if let Some(eq) = ctx.prove_eq(dag, sn, c0) {
            return Some(eq);
        }
        if si > 0 {
            let c1 = dag.const_u64(1);
            if let Some(eq) = ctx.prove_eq(dag, sn, c1) {
                return Some(eq);
            }
        }
    } else if si == 0 {
        let cc = dag.const_u64(c as u64);
        if let Some(eq) = ctx.prove_eq(dag, sn, cc) {
            return Some(eq);
        }
    }
    None
}

/// Prove that `dst_b` (mapped via `node_map`) subsumes `src_b` in `(dag, ctx)`.
pub fn prove_abs_byte_embed_subsumes(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    dst_b: AbsByte,
    node_map: &[u16],
    src_b: AbsByte,
) -> Result<Option<u16>, ()> {
    match dst_b {
        AbsByte::Secret => Ok(None),
        AbsByte::Param(p) => match src_b {
            AbsByte::Param(sp) if p == sp => Ok(None),
            _ => Err(()),
        },
        AbsByte::CallerXmm(p) => match src_b {
            AbsByte::CallerXmm(sp) if p == sp => Ok(None),
            _ => Err(()),
        },
        AbsByte::Const(c) => match src_b {
            AbsByte::Const(sc) if c == sc => Ok(None),
            AbsByte::PubExpr {
                node: sn,
                byte_idx: si,
            } => prove_pub_expr_byte_const_eq(dag, ctx, sn, si, c)
                .map(Some)
                .ok_or(()),
            _ => Err(()),
        },
        AbsByte::PubExpr {
            node: dn,
            byte_idx: di,
        } => {
            let mdn = node_map[dn as usize];
            if let SymNode::PackBytes {
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
            } = dag.nodes[mdn as usize]
            {
                let pb = match di {
                    0 => b0,
                    1 => b1,
                    2 => b2,
                    3 => b3,
                    4 => b4,
                    5 => b5,
                    6 => b6,
                    _ => b7,
                };
                match (pb, src_b) {
                    (uws_x86_ct::symbolic::domain::AbsBytePub::Const(pc), AbsByte::Const(sc))
                        if pc == sc =>
                    {
                        return Ok(None);
                    }
                    (
                        uws_x86_ct::symbolic::domain::AbsBytePub::SymByte {
                            node: bn,
                            byte_idx: bbi,
                        },
                        AbsByte::PubExpr {
                            node: sn,
                            byte_idx: sbi,
                        },
                    ) if bbi == sbi => {
                        if bn == sn {
                            return Ok(None);
                        }
                        if let Some(eq) = ctx.prove_eq(dag, bn, sn) {
                            return Ok(Some(eq));
                        }
                    }
                    _ => {}
                }
            }
            match src_b {
                AbsByte::PubExpr {
                    node: sn,
                    byte_idx: si,
                } if di == si => {
                    if mdn == sn {
                        Ok(None)
                    } else {
                        let eq = ctx.prove_eq(dag, mdn, sn).ok_or(())?;
                        Ok(Some(eq))
                    }
                }
                AbsByte::Const(sc) => {
                    if let Some(gv) = dag.eval_ground_u64(mdn) {
                        if ((gv >> (8 * (di as usize))) as u8) == sc {
                            let cn = dag.const_u64(gv);
                            let eq = ctx.prove_eq(dag, mdn, cn).ok_or(())?;
                            return Ok(Some(eq));
                        }
                    }
                    Err(())
                }
                _ => Err(()),
            }
        }
    }
}

/// Prove that `dst_f` (mapped via `node_map`) subsumes `src_f` in `(dag, ctx)`.
pub fn prove_abs_flag_embed_subsumes(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    dst_f: AbsFlag,
    node_map: &[u16],
    src_f: AbsFlag,
) -> Result<Option<u16>, ()> {
    let mf = map_flag_exec(dst_f, node_map);
    match mf {
        AbsFlag::Secret => Ok(None),
        AbsFlag::Const(b) => match src_f {
            AbsFlag::Const(sb) if b == sb => Ok(None),
            AbsFlag::Sym(sn) => {
                let s = ctx.try_decide_flag(dag, sn, b).ok_or(())?;
                Ok(Some(s))
            }
            _ => Err(()),
        },
        AbsFlag::Sym(mn) => match src_f {
            AbsFlag::Sym(sn) if mn == sn => Ok(None),
            AbsFlag::Const(sb) => {
                let s = ctx.try_decide_flag(dag, mn, sb).ok_or(())?;
                Ok(Some(s))
            }
            _ => Err(()),
        },
    }
}

pub fn prove_constraint_in_ctx(dag: &mut SymDag, ctx: &mut ProofCtx, c: Constraint) -> Option<u16> {
    if let Some(s) = ctx.find_step(&c) {
        return Some(s);
    }
    match c {
        Constraint::Eq { a, b } => ctx.prove_eq(dag, a, b),
        Constraint::Ne { a, b } => ctx.prove_ne(dag, a, b),
        Constraint::Ule { a, b } => ctx.prove_ule(dag, a, b),
        Constraint::Ult { a, b } => ctx.prove_ult(dag, a, b),
        Constraint::NoOverflowAdd { a, b } => ctx.prove_no_overflow_add(dag, a, b),
        Constraint::RegionValid { base, len } => ctx.prove_region_valid(dag, base, len),
        Constraint::Disjoint { b1, l1, b2, l2 } => ctx.prove_disjoint(dag, b1, l1, b2, l2),
        Constraint::FlagEq { flag_node, val } => ctx.try_decide_flag(dag, flag_node, val),
        Constraint::DivValid {
            signed,
            w,
            lo,
            hi,
            div,
        } => {
            if !signed {
                let hi_is_zero = dag.const_of(hi) == Some(0);
                let z0 = dag.const_u64(0);
                if hi_is_zero {
                    if let Some(u_0_div) = ctx.prove_ult(dag, z0, div) {
                        let p2_opt = match w {
                            Width::W64 => Some(None),
                            Width::W32 => {
                                let m = dag.const_u64(0xffff_ffff);
                                ctx.prove_ule(dag, div, m).map(Some)
                            }
                            Width::W16 => {
                                let m = dag.const_u64(0xffff);
                                ctx.prove_ule(dag, div, m).map(Some)
                            }
                            Width::W8 => None,
                        };
                        if let Some(p2) = p2_opt {
                            if let Some(s) = ctx.try_emit(
                                dag,
                                c,
                                ProofRule::BitwiseShiftMul {
                                    p1: Some(u_0_div),
                                    p2,
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
            let eq1 = dag.eval_ground_u64(lo).and_then(|v| {
                let cn = dag.const_u64(v);
                if lo == cn {
                    None
                } else {
                    ctx.prove_eq(dag, lo, cn)
                }
            });
            let eq2 = dag.eval_ground_u64(hi).and_then(|v| {
                let cn = dag.const_u64(v);
                if hi == cn {
                    None
                } else {
                    ctx.prove_eq(dag, hi, cn)
                }
            });
            let eq3 = dag.eval_ground_u64(div).and_then(|v| {
                let cn = dag.const_u64(v);
                if div == cn {
                    None
                } else {
                    ctx.prove_eq(dag, div, cn)
                }
            });
            ctx.try_emit(dag, c, ProofRule::EvalConst { eq1, eq2, eq3 })
        }
    }
}

pub(super) fn build_edge_deduction_ctx(
    src_dag: &mut SymDag,
    src_ctx: &ProofCtx,
    arm_hyp: Option<Constraint>,
) -> (ProofCtx, Vec<Constraint>, Vec<Option<u16>>) {
    build_edge_deduction_ctx_ext(src_dag, src_ctx, arm_hyp, &[])
}

pub(super) fn build_edge_deduction_ctx_ext(
    src_dag: &mut SymDag,
    src_ctx: &ProofCtx,
    arm_hyp: Option<Constraint>,
    extra_hyps: &[Constraint],
) -> (ProofCtx, Vec<Constraint>, Vec<Option<u16>>) {
    let mut edge_hyps = Vec::with_capacity(src_ctx.steps.len() + 1 + extra_hyps.len());
    let mut edge_hyp_sources = Vec::with_capacity(src_ctx.steps.len() + 1 + extra_hyps.len());
    for (si, st) in src_ctx.steps.iter().enumerate() {
        edge_hyps.push(st.out);
        edge_hyp_sources.push(Some(si as u16));
    }
    if let Some(ah) = arm_hyp {
        edge_hyps.push(ah);
        edge_hyp_sources.push(None);
    }
    for &eh in extra_hyps {
        edge_hyps.push(eh);
        edge_hyp_sources.push(None);
    }
    let sat_start = src_ctx.steps.len();
    let mut edge_ctx = ProofCtx::new(edge_hyps.clone());
    edge_ctx.import_premises_and_saturate_from(src_dag, sat_start);
    (edge_ctx, edge_hyps, edge_hyp_sources)
}

fn bind_slot_node_vars(
    slot_nodes: &[SymNode],
    slot_n: u16,
    src_dag: &SymDag,
    src_n: u16,
    num_func_vars: u16,
    limit_vars: u16,
    subst: &mut [Option<u16>],
    depth: u8,
) {
    if depth == 0 {
        return;
    }
    let Some(&sn) = slot_nodes.get(slot_n as usize) else {
        return;
    };
    if let SymNode::Var(v) = sn {
        if v >= num_func_vars && v < limit_vars && subst[v as usize].is_none() {
            subst[v as usize] = Some(src_n);
        }
        return;
    }
    let Some(&dn) = src_dag.nodes.get(src_n as usize) else {
        return;
    };
    match (sn, dn) {
        (
            SymNode::AddrVal {
                base: b1,
                index: i1,
                scale: s1,
                disp: d1,
                ..
            },
            SymNode::AddrVal {
                base: b2,
                index: i2,
                scale: s2,
                disp: d2,
                ..
            },
        ) if s1 == s2 && d1 == d2 => {
            if let (Some(x1), Some(x2)) = (b1, b2) {
                bind_slot_node_vars(
                    slot_nodes,
                    x1,
                    src_dag,
                    x2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            }
            if let (Some(x1), Some(x2)) = (i1, i2) {
                bind_slot_node_vars(
                    slot_nodes,
                    x1,
                    src_dag,
                    x2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            }
        }
        (
            SymNode::AluVal {
                bin_op: op1,
                w: w1,
                a: a1,
                b: b1,
                ..
            },
            SymNode::AluVal {
                bin_op: op2,
                w: w2,
                a: a2,
                b: b2,
                ..
            },
        ) if op1 == op2 && w1 == w2 => {
            bind_slot_node_vars(
                slot_nodes,
                a1,
                src_dag,
                a2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
            bind_slot_node_vars(
                slot_nodes,
                b1,
                src_dag,
                b2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
        }
        (
            SymNode::AluFlag {
                bin_op: op1,
                w: w1,
                a: a1,
                b: b1,
                which: wh1,
                ..
            },
            SymNode::AluFlag {
                bin_op: op2,
                w: w2,
                a: a2,
                b: b2,
                which: wh2,
                ..
            },
        ) if op1 == op2 && w1 == w2 && wh1 == wh2 => {
            bind_slot_node_vars(
                slot_nodes,
                a1,
                src_dag,
                a2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
            bind_slot_node_vars(
                slot_nodes,
                b1,
                src_dag,
                b2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
        }
        (
            SymNode::UnaryVal {
                un_op: op1,
                w: w1,
                a: a1,
            },
            SymNode::UnaryVal {
                un_op: op2,
                w: w2,
                a: a2,
            },
        ) if op1 == op2 && w1 == w2 => {
            bind_slot_node_vars(
                slot_nodes,
                a1,
                src_dag,
                a2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
        }
        (
            SymNode::ShiftVal {
                sh_op: op1,
                w: w1,
                a: a1,
                cnt: c1,
            },
            SymNode::ShiftVal {
                sh_op: op2,
                w: w2,
                a: a2,
                cnt: c2,
            },
        ) if op1 == op2 && w1 == w2 => {
            bind_slot_node_vars(
                slot_nodes,
                a1,
                src_dag,
                a2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
            bind_slot_node_vars(
                slot_nodes,
                c1,
                src_dag,
                c2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
        }
        (
            SymNode::SignExt {
                src_w: f1,
                dst_w: t1,
                a: a1,
            },
            SymNode::SignExt {
                src_w: f2,
                dst_w: t2,
                a: a2,
            },
        ) if f1 == f2 && t1 == t2 => {
            bind_slot_node_vars(
                slot_nodes,
                a1,
                src_dag,
                a2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
        }
        (
            SymNode::Ite {
                cond: c1,
                t_val: t1,
                f_val: f1,
            },
            SymNode::Ite {
                cond: c2,
                t_val: t2,
                f_val: f2,
            },
        ) => {
            if let (AbsFlagPub::Sym(cn1), AbsFlagPub::Sym(cn2)) = (c1, c2) {
                bind_slot_node_vars(
                    slot_nodes,
                    cn1,
                    src_dag,
                    cn2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            }
            bind_slot_node_vars(
                slot_nodes,
                t1,
                src_dag,
                t2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
            bind_slot_node_vars(
                slot_nodes,
                f1,
                src_dag,
                f2,
                num_func_vars,
                limit_vars,
                subst,
                depth - 1,
            );
        }
        (
            SymNode::AddrVal {
                base: Some(b1),
                index: Some(i1),
                scale: 1,
                disp: 0,
                ..
            },
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: a2,
                b: b2,
                ..
            },
        ) => {
            let b1_const = slot_nodes.get(b1 as usize).and_then(|n| match *n {
                SymNode::Const(c) => Some(c),
                _ => None,
            });
            if b1_const.is_some() && src_dag.const_of(b2) == b1_const {
                bind_slot_node_vars(
                    slot_nodes,
                    b1,
                    src_dag,
                    b2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
                bind_slot_node_vars(
                    slot_nodes,
                    i1,
                    src_dag,
                    a2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            } else {
                bind_slot_node_vars(
                    slot_nodes,
                    b1,
                    src_dag,
                    a2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
                bind_slot_node_vars(
                    slot_nodes,
                    i1,
                    src_dag,
                    b2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            }
        }
        (
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: a1,
                b: b1,
                ..
            },
            SymNode::AddrVal {
                base: Some(b2),
                index: Some(i2),
                scale: 1,
                disp: 0,
                ..
            },
        ) => {
            let b1_const = slot_nodes.get(b1 as usize).and_then(|n| match *n {
                SymNode::Const(c) => Some(c),
                _ => None,
            });
            if b1_const.is_some() && src_dag.const_of(b2) == b1_const {
                bind_slot_node_vars(
                    slot_nodes,
                    b1,
                    src_dag,
                    b2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
                bind_slot_node_vars(
                    slot_nodes,
                    a1,
                    src_dag,
                    i2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            } else {
                bind_slot_node_vars(
                    slot_nodes,
                    a1,
                    src_dag,
                    b2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
                bind_slot_node_vars(
                    slot_nodes,
                    b1,
                    src_dag,
                    i2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            }
        }
        (
            SymNode::AddrVal {
                base: Some(b1),
                index: None,
                disp: d1,
                ..
            },
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: a2,
                b: b2,
                ..
            },
        ) if d1 != 0 => {
            if src_dag.const_of(b2) == Some(d1) {
                bind_slot_node_vars(
                    slot_nodes,
                    b1,
                    src_dag,
                    a2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            } else if src_dag.const_of(a2) == Some(d1) {
                bind_slot_node_vars(
                    slot_nodes,
                    b1,
                    src_dag,
                    b2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            }
        }
        (
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: a1,
                b: b1,
                ..
            },
            SymNode::AddrVal {
                base: Some(b2),
                index: None,
                disp: d2,
                ..
            },
        ) if d2 != 0 => {
            if matches!(slot_nodes.get(b1 as usize), Some(SymNode::Const(c)) if *c == d2) {
                bind_slot_node_vars(
                    slot_nodes,
                    a1,
                    src_dag,
                    b2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            } else if matches!(slot_nodes.get(a1 as usize), Some(SymNode::Const(c)) if *c == d2) {
                bind_slot_node_vars(
                    slot_nodes,
                    b1,
                    src_dag,
                    b2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            }
        }
        (SymNode::SetccVal { cond: c1 }, SymNode::SetccVal { cond: c2 }) => {
            if let (AbsFlagPub::Sym(cn1), AbsFlagPub::Sym(cn2)) = (c1, c2) {
                bind_slot_node_vars(
                    slot_nodes,
                    cn1,
                    src_dag,
                    cn2,
                    num_func_vars,
                    limit_vars,
                    subst,
                    depth - 1,
                );
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn infer_slot_var_subst_prefix(
    num_func_vars: u16,
    limit_vars: u16,
    slot: &BlockSlot,
    src_dag: &mut SymDag,
    edge_ctx: &ProofCtx,
    dest_core: &SymCoreState,
    dest_ovs: &[TrackedMemByte],
    killed_regs: &[bool; 16],
    require_non_identity: bool,
) -> Option<Vec<u16>> {
    if num_func_vars > src_dag.num_vars {
        return None;
    }
    let lim = limit_vars as usize;
    let mut subst: Vec<Option<u16>> = vec![None; lim];
    for v in 0..(num_func_vars as usize).min(lim) {
        subst[v] = Some(src_dag.var(v as u16));
    }
    if limit_vars > num_func_vars {
        let match_bytes = |slot_b: &[AbsByte],
                           src_b: &[AbsByte],
                           allow_const_src: bool,
                           src_dag: &mut SymDag,
                           subst: &mut [Option<u16>]| {
            let AbsByte::PubExpr {
                node: sn,
                byte_idx: 0,
            } = slot_b[0]
            else {
                return;
            };
            let mut nb = 1usize;
            while nb < slot_b.len()
                && slot_b[nb]
                    == (AbsByte::PubExpr {
                        node: sn,
                        byte_idx: nb as u8,
                    })
            {
                nb += 1;
            }
            let src_n = match src_b[0] {
                AbsByte::PubExpr {
                    node: dn,
                    byte_idx: 0,
                } if (1..nb).all(|k| {
                    src_b[k]
                        == AbsByte::PubExpr {
                            node: dn,
                            byte_idx: k as u8,
                        }
                }) =>
                {
                    Some(dn)
                }
                AbsByte::Const(_)
                    if allow_const_src
                        && (0..nb).all(|k| matches!(src_b[k], AbsByte::Const(_))) =>
                {
                    let mut val = 0u64;
                    for (k, b) in src_b[..nb].iter().enumerate() {
                        if let AbsByte::Const(c) = *b {
                            val |= (c as u64) << (8 * k);
                        }
                    }
                    Some(src_dag.const_u64(val))
                }
                _ if (nb == 8 || nb == 4)
                    && (0..nb).all(|k| {
                        matches!(src_b[k], AbsByte::Const(_) | AbsByte::PubExpr { .. })
                    })
                    && (allow_const_src
                        || (0..nb).any(|k| matches!(src_b[k], AbsByte::PubExpr { .. }))) =>
                {
                    let mut bytes = [AbsByte::Const(0); 8];
                    bytes[..nb].copy_from_slice(&src_b[..nb]);
                    raw_word_node_w64_from_word(src_dag, AbsWord { bytes })
                }
                _ => None,
            };
            if let Some(dn) = src_n {
                bind_slot_node_vars(
                    &slot.entry_nodes,
                    sn,
                    src_dag,
                    dn,
                    num_func_vars,
                    limit_vars,
                    subst,
                    4,
                );
            }
        };

        // Pass A: bind against symbolic `PubExpr` sources first (skipping dead/killed GPRs)
        // so live symbolic stack/register variables take priority over stale constants.
        // Pass B: fall back to concrete `Const` sources for any still-unbound local vars.
        let slot_ov_map =
            (slot.entry_overrides.len() >= 12).then(|| build_override_map(&slot.entry_overrides));
        let dest_ov_map = (dest_ovs.len() >= 12).then(|| build_override_map(dest_ovs));
        for &allow_const_src in &[false, true] {
            for r in 0..16usize {
                if r == (REG_RSP as usize) || killed_regs[r] {
                    continue;
                }
                let base = r * 8;
                match_bytes(
                    &slot.entry_core.regs[base..base + 8],
                    &dest_core.regs[base..base + 8],
                    allow_const_src,
                    src_dag,
                    &mut subst,
                );
            }

            for ov in &slot.entry_overrides {
                let AbsByte::PubExpr {
                    node: sn,
                    byte_idx: 0,
                } = ov.val
                else {
                    continue;
                };
                let mut slot_b = [AbsByte::Secret; 8];
                let mut src_b = [AbsByte::Secret; 8];
                slot_b[0] = ov.val;
                src_b[0] =
                    lookup_override_abs_fast(dest_ovs, dest_ov_map.as_ref(), ov.region_idx, ov.off);
                let mut nb = 1usize;
                while nb < 8 {
                    let sb = lookup_override_opt_fast(
                        &slot.entry_overrides,
                        slot_ov_map.as_ref(),
                        ov.region_idx,
                        ov.off + (nb as u32),
                    )
                    .unwrap_or(AbsByte::Secret);
                    if sb
                        != (AbsByte::PubExpr {
                            node: sn,
                            byte_idx: nb as u8,
                        })
                    {
                        break;
                    }
                    slot_b[nb] = sb;
                    src_b[nb] = lookup_override_abs_fast(
                        dest_ovs,
                        dest_ov_map.as_ref(),
                        ov.region_idx,
                        ov.off + (nb as u32),
                    );
                    nb += 1;
                }
                match_bytes(
                    &slot_b[..nb],
                    &src_b[..nb],
                    allow_const_src,
                    src_dag,
                    &mut subst,
                );
            }
        }

        let df = slot.entry_core.flags;
        let sf = dest_core.flags;
        for (a, b) in [
            (df.cf, sf.cf),
            (df.pf, sf.pf),
            (df.af, sf.af),
            (df.zf, sf.zf),
            (df.sf, sf.sf),
            (df.of, sf.of),
        ] {
            if let (AbsFlag::Sym(sn), AbsFlag::Sym(dn)) = (a, b) {
                bind_slot_node_vars(
                    &slot.entry_nodes,
                    sn,
                    src_dag,
                    dn,
                    num_func_vars,
                    limit_vars,
                    &mut subst,
                    4,
                );
            }
        }

        // Propagate bindings into assumption-only existential variables (e.g. `etag_off` in
        // `Eq(etag_ptr, base + etag_off)`) by matching `Constraint::Eq` in `slot.assumptions`
        // against proven equalities in `edge_ctx`.
        for _ in 0..2 {
            let mut progress = false;
            for &c in &slot.assumptions {
                let Constraint::Eq { a, b } = c else {
                    continue;
                };
                for (lhs, rhs) in [(a, b), (b, a)] {
                    let Some(SymNode::Var(lv)) = slot.entry_nodes.get(lhs as usize).copied() else {
                        continue;
                    };
                    let Some(Some(src_lhs)) = subst.get(lv as usize).copied() else {
                        continue;
                    };
                    let before_none = subst.iter().filter(|o| o.is_none()).count();
                    for &ec in &edge_ctx.assumptions {
                        if let Constraint::Eq { a: ea, b: eb } = ec {
                            if ea == src_lhs {
                                bind_slot_node_vars(
                                    &slot.entry_nodes,
                                    rhs,
                                    src_dag,
                                    eb,
                                    num_func_vars,
                                    limit_vars,
                                    &mut subst,
                                    4,
                                );
                            } else if eb == src_lhs {
                                bind_slot_node_vars(
                                    &slot.entry_nodes,
                                    rhs,
                                    src_dag,
                                    ea,
                                    num_func_vars,
                                    limit_vars,
                                    &mut subst,
                                    4,
                                );
                            }
                        }
                    }
                    for st in &edge_ctx.steps {
                        if let Constraint::Eq { a: ea, b: eb } = st.out {
                            if ea == src_lhs {
                                bind_slot_node_vars(
                                    &slot.entry_nodes,
                                    rhs,
                                    src_dag,
                                    eb,
                                    num_func_vars,
                                    limit_vars,
                                    &mut subst,
                                    4,
                                );
                            } else if eb == src_lhs {
                                bind_slot_node_vars(
                                    &slot.entry_nodes,
                                    rhs,
                                    src_dag,
                                    ea,
                                    num_func_vars,
                                    limit_vars,
                                    &mut subst,
                                    4,
                                );
                            }
                        }
                    }
                    if subst.iter().filter(|o| o.is_none()).count() < before_none {
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }
    }

    // Check whether any local variable (`num_func_vars..limit_vars`) referenced in a LIVE
    // (connected to `0..num_func_vars`, `entry_core`, or `entry_overrides`) assumption remains
    // unbound. Disconnected assumptions on previously dropped registers/overrides are safe to
    // drop during Pass 2 and must not block matching!
    let live_assump_mask = prune_dead_assumptions_mask_with_pub_ranges(
        num_func_vars,
        &slot.entry_nodes,
        slot.num_vars,
        &slot.entry_core,
        &slot.entry_overrides,
        &slot.entry_pub_ranges,
        &slot.assumptions,
    );
    let mut assump_vars = vec![false; lim];
    let mut vis = vec![false; slot.entry_nodes.len()];
    let mut work: Vec<u16> = Vec::new();
    for (ci, &c) in slot.assumptions.iter().enumerate() {
        if !live_assump_mask[ci] {
            continue;
        }
        for_each_constraint_root(c, |root| {
            if let Some(s) = vis.get_mut(root as usize) {
                if !*s {
                    *s = true;
                    work.push(root);
                }
            }
        });
    }
    while let Some(id) = work.pop() {
        if let Some(&nd) = slot.entry_nodes.get(id as usize) {
            if let SymNode::Var(v) = nd {
                if (v as usize) < lim {
                    assump_vars[v as usize] = true;
                }
            } else {
                for_each_sym_node_child(nd, |ch| {
                    if let Some(s) = vis.get_mut(ch as usize) {
                        if !*s {
                            *s = true;
                            work.push(ch);
                        }
                    }
                });
            }
        }
    }
    let has_non_identity = subst.iter().enumerate().any(|(v, opt)| {
        v >= (num_func_vars as usize)
            && opt.is_some_and(|n| {
                !matches!(src_dag.nodes.get(n as usize), Some(SymNode::Var(sv)) if (*sv as usize) == v)
            })
    });
    if require_non_identity && !has_non_identity && limit_vars <= src_dag.num_vars {
        return None;
    }

    let mut out = Vec::with_capacity(lim);
    for (v, opt) in subst.into_iter().enumerate() {
        let n = match opt {
            Some(mapped) => mapped,
            None => {
                if assump_vars[v] && (v as u16) >= src_dag.num_vars {
                    return None;
                }
                if (v as u16) < src_dag.num_vars {
                    src_dag.var(v as u16)
                } else {
                    src_dag.const_u64(0)
                }
            }
        };
        out.push(n);
    }
    Some(out)
}

/// Infer a `var_subst` of length `slot.num_vars` mapping `0..num_func_vars` to identity and
/// matching block-local variables (`v >= num_func_vars`) in `slot` against `dest_core`/`dest_ovs`
/// and `edge_ctx`. Returns `None` if an out-of-range assumption-referenced local variable cannot
/// be bound.
pub fn infer_slot_var_subst(
    num_func_vars: u16,
    slot: &BlockSlot,
    src_dag: &mut SymDag,
    edge_ctx: &ProofCtx,
    dest_core: &SymCoreState,
    dest_ovs: &[TrackedMemByte],
) -> Option<Vec<u16>> {
    infer_slot_var_subst_prefix(
        num_func_vars,
        slot.num_vars,
        slot,
        src_dag,
        edge_ctx,
        dest_core,
        dest_ovs,
        &[false; 16],
        false,
    )
}

/// Infer a non-identity `var_subst` for Pass 1 / Pass 2 block joins, keeping `0..fixed_prefix_vars`
/// fixed as identity and skipping `killed_regs` when binding local variables. Returns `None` if no
/// non-identity remapping was found (and `slot.num_vars <= src_dag.num_vars`) or if an out-of-range
/// assumption-referenced local variable could not be bound.
pub fn infer_slot_var_subst_for_join(
    fixed_prefix_vars: u16,
    slot: &BlockSlot,
    src_dag: &mut SymDag,
    edge_ctx: &ProofCtx,
    dest_core: &SymCoreState,
    dest_ovs: &[TrackedMemByte],
    killed_regs: &[bool; 16],
) -> Option<Vec<u16>> {
    infer_slot_var_subst_prefix(
        fixed_prefix_vars,
        slot.num_vars,
        slot,
        src_dag,
        edge_ctx,
        dest_core,
        dest_ovs,
        killed_regs,
        true,
    )
}

pub fn infer_header_var_subst(
    num_func_vars: u16,
    dst_slot: &BlockSlot,
    src_dag: &mut SymDag,
    edge_ctx: &ProofCtx,
    src_core: &SymCoreState,
    src_ovs: &[TrackedMemByte],
    in_header_scope: bool,
    infer_outer_locals: bool,
) -> Result<Vec<u16>, String> {
    let outer_vars = dst_slot.outer_vars.max(num_func_vars);
    let mut var_subst = if infer_outer_locals && !in_header_scope {
        let mut s = infer_slot_var_subst_prefix(
            num_func_vars,
            outer_vars,
            dst_slot,
            src_dag,
            edge_ctx,
            src_core,
            src_ovs,
            &[false; 16],
            true,
        )
        .ok_or_else(|| "header outer local var_subst inference incomplete".to_string())?;
        s.reserve((dst_slot.num_vars as usize).saturating_sub(outer_vars as usize));
        s
    } else {
        if outer_vars > src_dag.num_vars {
            return Err(format!(
                "header outer_vars ({outer_vars}) exceeds src_dag.num_vars ({})",
                src_dag.num_vars
            ));
        }
        let mut s = Vec::with_capacity(dst_slot.num_vars as usize);
        for v in 0..outer_vars {
            s.push(src_dag.var(v));
        }
        s
    };
    for (idx, &kind) in dst_slot.header_vars.iter().enumerate() {
        let v = outer_vars + (idx as u16);
        let mapped = match kind {
            HeaderVarKind::IterCount => {
                if in_header_scope && v < src_dag.num_vars {
                    let vn = src_dag.var(v);
                    src_dag.addr_offset(vn, 1)
                } else {
                    src_dag.const_u64(1)
                }
            }
            HeaderVarKind::RegVal { reg } => raw_word_node_w64(src_dag, &src_core.regs, reg)
                .unwrap_or_else(|| src_dag.const_u64(0)),
            HeaderVarKind::RegVal32 { reg } => raw_word_node_w32(src_dag, &src_core.regs, reg)
                .or_else(|| raw_word_node_w64(src_dag, &src_core.regs, reg))
                .unwrap_or_else(|| src_dag.const_u64(0)),
            HeaderVarKind::RegVal8 { reg } => {
                let rb = (reg as usize) * 8;
                extract_subword_node(src_dag, &src_core.regs[rb..rb + 1])
                    .unwrap_or_else(|| src_dag.const_u64(0))
            }
            HeaderVarKind::StackSlot { off } => {
                let mut bytes = [AbsByte::Secret; 8];
                let mut ok = true;
                for k in 0..8usize {
                    if let Some(b) = lookup_override_local(src_ovs, 0, off + (k as u32)) {
                        bytes[k] = b;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    raw_word_node_w64_from_word(src_dag, AbsWord { bytes })
                        .unwrap_or_else(|| src_dag.const_u64(0))
                } else {
                    src_dag.const_u64(0)
                }
            }
            HeaderVarKind::StackSlotBytes { off, width } => {
                let w = width as usize;
                let mut bytes = [AbsByte::Secret; 8];
                let mut ok = matches!(w, 1 | 2 | 4);
                for k in 0..w {
                    if let Some(b) = lookup_override_local(src_ovs, 0, off + (k as u32)) {
                        bytes[k] = b;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    extract_subword_node(src_dag, &bytes[..w])
                        .unwrap_or_else(|| src_dag.const_u64(0))
                } else {
                    src_dag.const_u64(0)
                }
            }
        };
        var_subst.push(mapped);
    }
    while var_subst.len() < (dst_slot.num_vars as usize) {
        var_subst.push(src_dag.const_u64(0));
    }
    Ok(var_subst)
}

/// Synthesize a phi-abstracted `BlockSlot` for a direct-predecessor rotated loop latch `L`
/// (e.g. `inc %r14; ...; cmp; ja exit; <fallthrough to header H>`) of an already-converged
/// loop header `h_slot`. Abstracting `h_slot.header_vars` (plus any live-in latch register
/// read by `L` that is `Secret` at `H`) into fresh block-local `Var`s lets every arm inside
/// the loop body collapse into a single Pass-1 slot at `L`, avoiding latch/exit duplication.
#[allow(clippy::too_many_arguments)]
pub(super) fn synthesize_loop_latch_slot(
    num_func_vars: u16,
    func_nodes_len: usize,
    h_slot: &BlockSlot,
    loop_scope: Option<u16>,
    src_dag: &mut SymDag,
    src_assumptions: &[Constraint],
    edge_ctx: &mut ProofCtx,
    dest_core: &SymCoreState,
    dest_ovs: &[TrackedMemByte],
    killed_regs: &[bool; 16],
    killed_reg_bytes: &[u8; 16],
    flags_killed: bool,
    must_pub_bytes: &[u8; 16],
) -> Result<(BlockSlot, Vec<u16>), String> {
    if !h_slot.is_loop_header || h_slot.header_vars.is_empty() || h_slot.num_vars > src_dag.num_vars
    {
        return Err(format!(
            "precond(hdr={}, hvs={}, h_nv={}, src_nv={})",
            h_slot.is_loop_header,
            h_slot.header_vars.len(),
            h_slot.num_vars,
            src_dag.num_vars
        ));
    }
    let h_outer = h_slot.outer_vars.max(num_func_vars);
    let h_len = h_slot.entry_node_len as usize;
    let mut latch_dag = SymDag::from_nodes(h_slot.num_vars, h_slot.entry_nodes[..h_len].to_vec());
    let mut latch_core = h_slot.entry_core;
    latch_core.rip = dest_core.rip;
    let mut latch_ovs = h_slot.entry_overrides.clone();

    let mut init_subst: Vec<u16> = (0..h_slot.num_vars).map(|v| src_dag.var(v)).collect();
    let mut h_to_l_subst: Vec<u16> = (0..h_slot.num_vars).map(|v| latch_dag.var(v)).collect();
    let mut killed_hv_vars = vec![false; h_slot.num_vars as usize];
    let mut abstracted_regs = [false; 16];
    let mut phi_var_pairs: Vec<(u16, u16)> = Vec::new();

    // Drop GPRs (and partial-width killed bytes such as `mov $0x3f8, %dx`) and status flags
    // killed at `L` before they are read.
    for r in 0..16usize {
        if r == (REG_RSP as usize) {
            continue;
        }
        let kb = if killed_regs[r] {
            0xFFu8
        } else {
            killed_reg_bytes[r]
        };
        if kb != 0 {
            let base = r * 8;
            for k in 0..8 {
                if (kb & (1u8 << k)) != 0 {
                    latch_core.regs[base + k] = AbsByte::Secret;
                }
            }
        }
    }
    if flags_killed {
        latch_core.flags.cf = AbsFlag::Secret;
        latch_core.flags.pf = AbsFlag::Secret;
        latch_core.flags.af = AbsFlag::Secret;
        latch_core.flags.zf = AbsFlag::Secret;
        latch_core.flags.sf = AbsFlag::Secret;
        latch_core.flags.of = AbsFlag::Secret;
    }

    let pre_nodes = src_dag.nodes.len();
    let pre_steps = edge_ctx.steps.len();

    // Abstract non-killed `header_vars` of `H` (except `IterCount`, which stays tied to `H`'s
    // induction variable so `inc` directly satisfies `IterCount -> v_iter + 1`).
    for (idx, &kind) in h_slot.header_vars.iter().enumerate() {
        let h_var_id = h_outer + (idx as u16);
        if (h_var_id as usize) >= (h_slot.num_vars as usize) {
            continue;
        }
        match kind {
            HeaderVarKind::IterCount => {}
            HeaderVarKind::RegVal { reg } => {
                if reg == REG_RSP {
                    continue;
                }
                let h_reg_has_secret = (0..8usize)
                    .any(|k| matches!(latch_core.regs[(reg as usize) * 8 + k], AbsByte::Secret));
                if killed_regs[reg as usize] || h_reg_has_secret {
                    killed_hv_vars[h_var_id as usize] = true;
                    continue;
                }
                let Some(arm1_n) = raw_word_node_w64(src_dag, &dest_core.regs, reg) else {
                    edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
                    return Err(format!("RegVal r{reg} non-pub on arm1"));
                };
                let v_new = latch_dag.alloc_var();
                let vp_n = latch_dag.var(v_new);
                write_reg_local(
                    &mut latch_core.regs,
                    reg,
                    Width::W64,
                    true,
                    abs_word_from_node(vp_n),
                );
                init_subst.push(arm1_n);
                h_to_l_subst[h_var_id as usize] = vp_n;
                phi_var_pairs.push((vp_n, arm1_n));
                abstracted_regs[reg as usize] = true;
            }
            HeaderVarKind::RegVal32 { reg } => {
                if reg == REG_RSP {
                    continue;
                }
                let h_reg32_has_secret = (0..4usize)
                    .any(|k| matches!(latch_core.regs[(reg as usize) * 8 + k], AbsByte::Secret));
                if killed_regs[reg as usize] || h_reg32_has_secret {
                    killed_hv_vars[h_var_id as usize] = true;
                    continue;
                }
                let Some(arm1_n) = raw_word_node_w32(src_dag, &dest_core.regs, reg)
                    .or_else(|| raw_word_node_w64(src_dag, &dest_core.regs, reg))
                else {
                    edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
                    return Err(format!("RegVal32 r{reg} non-pub on arm1"));
                };
                let v_new = latch_dag.alloc_var();
                let vp_n = latch_dag.var(v_new);
                write_reg_local(
                    &mut latch_core.regs,
                    reg,
                    Width::W32,
                    false,
                    abs_word_from_node(vp_n),
                );
                init_subst.push(arm1_n);
                h_to_l_subst[h_var_id as usize] = vp_n;
                phi_var_pairs.push((vp_n, arm1_n));
                abstracted_regs[reg as usize] = true;
            }
            HeaderVarKind::RegVal8 { reg } => {
                if reg == REG_RSP {
                    continue;
                }
                let rb = (reg as usize) * 8;
                if killed_regs[reg as usize] || matches!(latch_core.regs[rb], AbsByte::Secret) {
                    killed_hv_vars[h_var_id as usize] = true;
                    continue;
                }
                let Some(arm1_n) = extract_subword_node(src_dag, &dest_core.regs[rb..rb + 1])
                else {
                    edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
                    return Err(format!("RegVal8 r{reg} non-pub on arm1"));
                };
                let v_new = latch_dag.alloc_var();
                let vp_n = latch_dag.var(v_new);
                latch_core.regs[rb] = AbsByte::PubExpr {
                    node: vp_n,
                    byte_idx: 0,
                };
                for k in 1..8 {
                    latch_core.regs[rb + k] = AbsByte::Secret;
                }
                init_subst.push(arm1_n);
                h_to_l_subst[h_var_id as usize] = vp_n;
                phi_var_pairs.push((vp_n, arm1_n));
                abstracted_regs[reg as usize] = true;
            }
            HeaderVarKind::StackSlot { off } => {
                let h_slot_has_secret = (0..8u32).any(|k| {
                    matches!(
                        lookup_override_abs_exec(&latch_ovs, latch_ovs.len(), 0, off + k),
                        AbsByte::Secret
                    )
                });
                if h_slot_has_secret {
                    killed_hv_vars[h_var_id as usize] = true;
                    continue;
                }
                let mut bytes = [AbsByte::Secret; 8];
                for k in 0..8usize {
                    bytes[k] =
                        lookup_override_abs_exec(dest_ovs, dest_ovs.len(), 0, off + (k as u32));
                }
                let Some(arm1_n) = raw_word_node_w64_from_word(src_dag, AbsWord { bytes }) else {
                    edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
                    return Err(format!("StackSlot off=0x{off:x} non-pub on arm1"));
                };
                let v_new = latch_dag.alloc_var();
                let vp_n = latch_dag.var(v_new);
                for k in 0..8u32 {
                    let target_off = off + k;
                    let val = AbsByte::PubExpr {
                        node: vp_n,
                        byte_idx: k as u8,
                    };
                    if let Some(ov) = latch_ovs
                        .iter_mut()
                        .find(|o| o.region_idx == 0 && o.off == target_off)
                    {
                        ov.val = val;
                    } else {
                        latch_ovs.push(TrackedMemByte {
                            region_idx: 0,
                            off: target_off,
                            val,
                        });
                    }
                }
                init_subst.push(arm1_n);
                h_to_l_subst[h_var_id as usize] = vp_n;
                phi_var_pairs.push((vp_n, arm1_n));
            }
            HeaderVarKind::StackSlotBytes { off, width } => {
                let w = width as usize;
                if !matches!(w, 1 | 2 | 4) {
                    killed_hv_vars[h_var_id as usize] = true;
                    continue;
                }
                let h_slot_has_secret = (0..(w as u32)).any(|k| {
                    matches!(
                        lookup_override_abs_exec(&latch_ovs, latch_ovs.len(), 0, off + k),
                        AbsByte::Secret
                    )
                });
                if h_slot_has_secret {
                    killed_hv_vars[h_var_id as usize] = true;
                    continue;
                }
                let mut bytes = [AbsByte::Secret; 8];
                for k in 0..w {
                    bytes[k] =
                        lookup_override_abs_exec(dest_ovs, dest_ovs.len(), 0, off + (k as u32));
                }
                let Some(arm1_n) = extract_subword_node(src_dag, &bytes[..w]) else {
                    edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
                    return Err(format!(
                        "StackSlotBytes off=0x{off:x} w={width} non-pub on arm1"
                    ));
                };
                let v_new = latch_dag.alloc_var();
                let vp_n = latch_dag.var(v_new);
                for k in 0..(w as u32) {
                    let target_off = off + k;
                    let val = AbsByte::PubExpr {
                        node: vp_n,
                        byte_idx: k as u8,
                    };
                    if let Some(ov) = latch_ovs
                        .iter_mut()
                        .find(|o| o.region_idx == 0 && o.off == target_off)
                    {
                        ov.val = val;
                    } else {
                        latch_ovs.push(TrackedMemByte {
                            region_idx: 0,
                            off: target_off,
                            val,
                        });
                    }
                }
                init_subst.push(arm1_n);
                h_to_l_subst[h_var_id as usize] = vp_n;
                phi_var_pairs.push((vp_n, arm1_n));
            }
        }
    }

    // Also abstract any live-in register read by `L` that was `Secret` at `H` (e.g. `%r11`
    // at `0x14002ca2f: lea 4(%r11), %rdi; mov %r11, %rcx`).
    for r in 0..16usize {
        if r == (REG_RSP as usize) || killed_regs[r] || abstracted_regs[r] || must_pub_bytes[r] == 0
        {
            continue;
        }
        let base = r * 8;
        let h_has_secret = (base..base + 8).any(|k| matches!(latch_core.regs[k], AbsByte::Secret));
        if !h_has_secret {
            continue;
        }
        if let Some(arm1_n) = raw_word_node_w64(src_dag, &dest_core.regs, r as u8) {
            let v_new = latch_dag.alloc_var();
            let vp_n = latch_dag.var(v_new);
            write_reg_local(
                &mut latch_core.regs,
                r as u8,
                Width::W64,
                true,
                abs_word_from_node(vp_n),
            );
            init_subst.push(arm1_n);
            phi_var_pairs.push((vp_n, arm1_n));
            abstracted_regs[r] = true;
        }
    }

    // Embed `h_slot` nodes under `h_to_l_subst` to translate `H`'s assumptions onto `L`.
    let Ok(h_to_l_map) =
        embed_nodes_into_dag(&h_slot.entry_nodes, h_len, &h_to_l_subst, &mut latch_dag)
    else {
        edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
        return Err("embed h_to_l failed".to_string());
    };

    // Embed `latch_dag` into `src_dag` under `init_subst` and verify Arm #1 subsumes every
    // remaining non-abstracted register, flag, and override.
    let post_subst_nodes = src_dag.nodes.len();
    let Ok(emb_map) = embed_nodes_into_dag(
        &latch_dag.nodes,
        latch_dag.nodes.len(),
        &init_subst,
        src_dag,
    ) else {
        edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
        return Err("embed latch_dag failed".to_string());
    };

    for i in 0..128usize {
        if matches!(latch_core.regs[i], AbsByte::Secret) {
            continue;
        }
        let s0 = edge_ctx.steps.len();
        let n0 = src_dag.nodes.len();
        if prove_abs_byte_embed_subsumes(
            src_dag,
            edge_ctx,
            latch_core.regs[i],
            &emb_map,
            dest_core.regs[i],
        )
        .is_err()
        {
            edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
            return Err(format!(
                "reg r{} byte {} mismatch (dst={:?}, src={:?})",
                i / 8,
                i % 8,
                latch_core.regs[i],
                dest_core.regs[i]
            ));
        }
        edge_ctx.rollback_to(src_dag, s0, n0);
    }

    let dest_ov_map = (dest_ovs.len() >= 12).then(|| build_override_map(dest_ovs));
    for ov in &latch_ovs {
        if matches!(ov.val, AbsByte::Secret) {
            continue;
        }
        let sb = lookup_override_abs_fast(dest_ovs, dest_ov_map.as_ref(), ov.region_idx, ov.off);
        let s0 = edge_ctx.steps.len();
        let n0 = src_dag.nodes.len();
        if prove_abs_byte_embed_subsumes(src_dag, edge_ctx, ov.val, &emb_map, sb).is_err() {
            edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
            return Err(format!(
                "ov (r={}, off=0x{:x}) mismatch (dst={:?}, src={:?})",
                ov.region_idx, ov.off, ov.val, sb
            ));
        }
        edge_ctx.rollback_to(src_dag, s0, n0);
    }

    // Drop any non-DF flags that do not subsume Arm #1's flags.
    let check_flag = |dag: &mut SymDag, ctx: &mut ProofCtx, df: AbsFlag, sf: AbsFlag| -> bool {
        let s0 = ctx.steps.len();
        let n0 = dag.nodes.len();
        let ok = prove_abs_flag_embed_subsumes(dag, ctx, df, &emb_map, sf).is_ok();
        ctx.rollback_to(dag, s0, n0);
        ok
    };
    if !check_flag(src_dag, edge_ctx, latch_core.flags.df, dest_core.flags.df) {
        edge_ctx.rollback_to(src_dag, pre_steps, pre_nodes);
        return Err("DF mismatch".to_string());
    }
    if !check_flag(src_dag, edge_ctx, latch_core.flags.cf, dest_core.flags.cf) {
        latch_core.flags.cf = AbsFlag::Secret;
    }
    if !check_flag(src_dag, edge_ctx, latch_core.flags.pf, dest_core.flags.pf) {
        latch_core.flags.pf = AbsFlag::Secret;
    }
    if !check_flag(src_dag, edge_ctx, latch_core.flags.af, dest_core.flags.af) {
        latch_core.flags.af = AbsFlag::Secret;
    }
    if !check_flag(src_dag, edge_ctx, latch_core.flags.zf, dest_core.flags.zf) {
        latch_core.flags.zf = AbsFlag::Secret;
    }
    if !check_flag(src_dag, edge_ctx, latch_core.flags.sf, dest_core.flags.sf) {
        latch_core.flags.sf = AbsFlag::Secret;
    }
    if !check_flag(src_dag, edge_ctx, latch_core.flags.of, dest_core.flags.of) {
        latch_core.flags.of = AbsFlag::Secret;
    }
    if !check_flag(
        src_dag,
        edge_ctx,
        latch_core.flags.if_flag,
        dest_core.flags.if_flag,
    ) {
        latch_core.flags.if_flag = AbsFlag::Secret;
    }

    // Mark which nodes in `h_slot.entry_nodes` transitively depend on a killed header var.
    let mut h_node_uses_killed = vec![false; h_len];
    for ni in 0..h_len {
        let nd = h_slot.entry_nodes[ni];
        let uses_k = match nd {
            SymNode::Var(v) => killed_hv_vars.get(v as usize).copied().unwrap_or(false),
            _ => {
                let mut found = false;
                for_each_sym_node_child(nd, |ch| {
                    if h_node_uses_killed
                        .get(ch as usize)
                        .copied()
                        .unwrap_or(false)
                    {
                        found = true;
                    }
                });
                found
            }
        };
        h_node_uses_killed[ni] = uses_k;
    }

    // Translate `H`'s assumptions onto `L`'s phi-vars, keeping those provable on Arm #1
    // (and tightening `Ule(v, b)` to also record `Ult(v, b)` when strict holds on Arm #1,
    // e.g. `seen_cnt < 128` right before `inc %r14`).
    let mut latch_assumps: Vec<Constraint> = Vec::new();
    let push_assump = |list: &mut Vec<Constraint>, c: Constraint| {
        if !list.iter().any(|&ex| constraint_eq_exec(ex, c)) {
            list.push(c);
        }
    };
    for &c in &h_slot.assumptions {
        let mut uses_killed = false;
        for_each_constraint_root(c, |root| {
            if h_node_uses_killed
                .get(root as usize)
                .copied()
                .unwrap_or(false)
            {
                uses_killed = true;
            }
        });
        if uses_killed {
            continue;
        }
        let c_l = map_constraint_exec(c, &h_to_l_map);
        let mc = map_constraint_exec(c_l, &emb_map);
        let s0 = edge_ctx.steps.len();
        let n0 = src_dag.nodes.len();
        let ok = prove_constraint_in_ctx(src_dag, edge_ctx, mc).is_some();
        edge_ctx.rollback_to(src_dag, s0, n0);
        if ok {
            push_assump(&mut latch_assumps, c_l);
            if let Constraint::Ule { a, b } = c_l {
                if matches!(latch_dag.nodes.get(a as usize), Some(SymNode::Var(v)) if *v >= h_outer)
                {
                    let ult_mc = Constraint::Ult {
                        a: emb_map[a as usize],
                        b: emb_map[b as usize],
                    };
                    let s1 = edge_ctx.steps.len();
                    let n1 = src_dag.nodes.len();
                    let ult_ok = prove_constraint_in_ctx(src_dag, edge_ctx, ult_mc).is_some();
                    edge_ctx.rollback_to(src_dag, s1, n1);
                    if ult_ok {
                        push_assump(&mut latch_assumps, Constraint::Ult { a, b });
                    }
                }
            }
        }
    }

    // Also transfer `Ule`/`Ult` bounds from Arm #1's context on abstracted phi-vars (crucial for
    // live-in latch temps like `%r11 <= %rax` at `0x14002ca2f`).
    let map_src_to_latch = |sn: u16, src_dag: &SymDag, latch_dag: &mut SymDag| -> Option<u16> {
        if let Some(cv) = src_dag.const_of(sn) {
            return Some(latch_dag.const_u64(cv));
        }
        if let Some(SymNode::Var(sv)) = src_dag.nodes.get(sn as usize).copied() {
            if sv < h_slot.num_vars && !killed_hv_vars[sv as usize] {
                return Some(h_to_l_subst[sv as usize]);
            }
        }
        for ln in 0..h_len {
            if !h_node_uses_killed[ln] && emb_map[ln] == sn {
                return Some(h_to_l_map[ln]);
            }
        }
        None
    };
    for &(vp_n, arm1_n) in &phi_var_pairs {
        for &c in src_assumptions.iter().chain(edge_ctx.assumptions.iter()) {
            match c {
                Constraint::Ule { a, b } if a == arm1_n => {
                    if let Some(lb) = map_src_to_latch(b, src_dag, &mut latch_dag) {
                        push_assump(&mut latch_assumps, Constraint::Ule { a: vp_n, b: lb });
                    }
                }
                Constraint::Ult { a, b } if a == arm1_n => {
                    if let Some(lb) = map_src_to_latch(b, src_dag, &mut latch_dag) {
                        push_assump(&mut latch_assumps, Constraint::Ult { a: vp_n, b: lb });
                    }
                }
                Constraint::Ule { a, b } if b == arm1_n => {
                    if let Some(la) = map_src_to_latch(a, src_dag, &mut latch_dag) {
                        push_assump(&mut latch_assumps, Constraint::Ule { a: la, b: vp_n });
                    }
                }
                Constraint::Ult { a, b } if b == arm1_n => {
                    if let Some(la) = map_src_to_latch(a, src_dag, &mut latch_dag) {
                        push_assump(&mut latch_assumps, Constraint::Ult { a: la, b: vp_n });
                    }
                }
                _ => {}
            }
        }
    }

    let latch_prs: Vec<uws_x86_ct::symbolic::cert::PubMemRange> = h_slot
        .entry_pub_ranges
        .iter()
        .filter_map(|pr| {
            let off_ok = !h_node_uses_killed
                .get(pr.off_node as usize)
                .copied()
                .unwrap_or(true);
            let len_ok = !h_node_uses_killed
                .get(pr.len_node as usize)
                .copied()
                .unwrap_or(true);
            if off_ok && len_ok {
                Some(uws_x86_ct::symbolic::cert::PubMemRange {
                    region_idx: pr.region_idx,
                    off_node: *h_to_l_map.get(pr.off_node as usize)?,
                    len_node: *h_to_l_map.get(pr.len_node as usize)?,
                })
            } else {
                None
            }
        })
        .collect();

    // Truncate only the temporary `emb_map` nodes from `src_dag`, keeping `init_subst` nodes!
    edge_ctx.rollback_to(src_dag, pre_steps, post_subst_nodes);

    let (comp_nodes, comp_core, comp_ovs, comp_assumps, comp_prs) =
        compact_block_entry_with_pub_ranges(
            func_nodes_len,
            &latch_dag,
            &latch_core,
            &latch_ovs,
            &latch_assumps,
            &latch_prs,
        );
    let entry_node_len = comp_nodes.len() as u16;
    let slot = BlockSlot {
        num_vars: latch_dag.num_vars,
        outer_vars: h_slot.num_vars,
        header_vars: Vec::new(),
        entry_node_len,
        entry_nodes: std::rc::Rc::new(comp_nodes),
        assumptions: comp_assumps,
        entry_core: comp_core,
        entry_overrides: comp_ovs,
        loop_scope,
        parent_loop_scope: loop_scope,
        rep_done_slot: None,
        is_loop_header: false,
        widen_count: 0,
        widen_patches: Vec::new(),
        failed_widens: Vec::new(),
        explored: false,
        entry_pub_ranges: comp_prs,
        entry_ymm: h_slot.entry_ymm.clone(),
        final_block: None,
    };
    Ok((slot, init_subst))
}

pub fn widen_header_slot(
    slot: &mut BlockSlot,
    func_nodes_len: usize,
    regions: &[MemRegionSpec],
    loop_written_rsp_disps: &HashSet<i64>,
    is_m3: bool,
    mut fail: HeaderBackEdgeFailure,
) -> bool {
    let Ok(node_map) = embed_nodes_into_dag(
        &slot.entry_nodes,
        slot.entry_node_len as usize,
        &fail.var_subst,
        &mut fail.back_dag,
    ) else {
        return false;
    };

    let base_nodes = fail.back_dag.nodes.len();
    let base_ctx = fail.back_ctx.clone();
    let base_steps = base_ctx.steps.len();
    let maybe_reset = |dag: &mut SymDag, ctx: &mut ProofCtx, max_dn: usize, max_ds: usize| {
        if dag.nodes.len() > base_nodes + max_dn || ctx.steps.len() > base_steps + max_ds {
            dag.truncate(base_nodes);
            *ctx = base_ctx.clone();
        }
    };

    let mut keep_assump = vec![true; slot.assumptions.len()];
    let mut relax_ult_to_ule = vec![false; slot.assumptions.len()];
    let mut changed = false;
    for (k, c) in slot.assumptions.iter().enumerate() {
        let mc = map_constraint_exec(*c, &node_map);
        maybe_reset(&mut fail.back_dag, &mut fail.back_ctx, 128, 256);
        if prove_constraint_in_ctx(&mut fail.back_dag, &mut fail.back_ctx, mc).is_none() {
            if let Constraint::Ult { a, b } = *c {
                maybe_reset(&mut fail.back_dag, &mut fail.back_ctx, 64, 128);
                let ule_mc = map_constraint_exec(Constraint::Ule { a, b }, &node_map);
                if prove_constraint_in_ctx(&mut fail.back_dag, &mut fail.back_ctx, ule_mc).is_some()
                {
                    if std::env::var("M1_FILTER").is_ok() {
                        eprintln!(
                            "[DBG WIDEN] rip=0x{:x} RELAX {c:?} -> Ule (mc={mc:?} a={:?} b={:?})",
                            slot.entry_core.rip,
                            fail.back_dag.nodes.get(match mc {
                                Constraint::Ult { a, .. } => a as usize,
                                _ => 0,
                            }),
                            fail.back_dag.nodes.get(match mc {
                                Constraint::Ult { b, .. } => b as usize,
                                _ => 0,
                            }),
                        );
                    }
                    relax_ult_to_ule[k] = true;
                    changed = true;
                    continue;
                }
            }
            if std::env::var("M1_FILTER").is_ok() {
                let (ma, mb) = match mc {
                    Constraint::Ult { a, b }
                    | Constraint::Ule { a, b }
                    | Constraint::Eq { a, b }
                    | Constraint::Ne { a, b } => (Some(a), Some(b)),
                    _ => (None, None),
                };
                eprintln!(
                    "[DBG WIDEN] rip=0x{:x} DROP {c:?} (mc={mc:?} a={:?} b={:?})",
                    slot.entry_core.rip,
                    ma.and_then(|x| fail.back_dag.nodes.get(x as usize)),
                    mb.and_then(|x| fail.back_dag.nodes.get(x as usize)),
                );
            }
            keep_assump[k] = false;
            changed = true;
        }
    }

    let mut drop_reg = [false; 128];
    for i in 0..128 {
        maybe_reset(&mut fail.back_dag, &mut fail.back_ctx, 128, 256);
        if prove_abs_byte_embed_subsumes(
            &mut fail.back_dag,
            &mut fail.back_ctx,
            slot.entry_core.regs[i],
            &node_map,
            fail.dest_core.regs[i],
        )
        .is_err()
        {
            drop_reg[i] = true;
            changed = true;
        }
    }
    if drop_reg[32..40].iter().any(|&d| d) {
        // `rsp` (`regs[32..40]`) cannot be widened to `Secret`.
        return false;
    }

    let mut drop_flag = [false; 8];
    let cur_f = slot.entry_core.flags;
    let flag_pairs = [
        (0, cur_f.cf, fail.dest_core.flags.cf),
        (1, cur_f.pf, fail.dest_core.flags.pf),
        (2, cur_f.af, fail.dest_core.flags.af),
        (3, cur_f.zf, fail.dest_core.flags.zf),
        (4, cur_f.sf, fail.dest_core.flags.sf),
        (5, cur_f.of, fail.dest_core.flags.of),
        (6, cur_f.df, fail.dest_core.flags.df),
        (7, cur_f.if_flag, fail.dest_core.flags.if_flag),
    ];
    for (fi, df, sf) in flag_pairs {
        maybe_reset(&mut fail.back_dag, &mut fail.back_ctx, 128, 256);
        if prove_abs_flag_embed_subsumes(&mut fail.back_dag, &mut fail.back_ctx, df, &node_map, sf)
            .is_err()
        {
            if fi == 6 {
                return false;
            }
            drop_flag[fi] = true;
            changed = true;
        }
    }

    let mut keep_ov = vec![true; slot.entry_overrides.len()];
    let mut dropped_const_stack_ov = false;
    for (oi, ov) in slot.entry_overrides.iter().enumerate() {
        maybe_reset(&mut fail.back_dag, &mut fail.back_ctx, 128, 256);
        let sb =
            lookup_override_abs_exec(&fail.dest_ovs, fail.dest_ovs.len(), ov.region_idx, ov.off);
        if prove_abs_byte_embed_subsumes(
            &mut fail.back_dag,
            &mut fail.back_ctx,
            ov.val,
            &node_map,
            sb,
        )
        .is_err()
        {
            if std::env::var("M1_FILTER").is_ok() && (ov.off & 7) == 0 {
                let mn = match ov.val {
                    AbsByte::PubExpr { node, .. } => node_map
                        .get(node as usize)
                        .and_then(|&m| fail.back_dag.nodes.get(m as usize).copied()),
                    _ => None,
                };
                let sn = match sb {
                    AbsByte::PubExpr { node, .. } => {
                        fail.back_dag.nodes.get(node as usize).copied()
                    }
                    _ => None,
                };
                eprintln!(
                    "[DBG WIDEN OV] rip=0x{:x} DROP r={} off=0x{:x} ov={:?} mapped_node={:?} sb={:?}({:?})",
                    slot.entry_core.rip, ov.region_idx, ov.off, ov.val, mn, sb, sn
                );
            }
            if ov.region_idx == 0 && matches!(ov.val, AbsByte::Const(_)) {
                dropped_const_stack_ov = true;
            }
            keep_ov[oi] = false;
            changed = true;
        }
    }
    if dropped_const_stack_ov && !loop_written_rsp_disps.is_empty() {
        let mut tmp_dag = SymDag::from_nodes(slot.num_vars, (*slot.entry_nodes).clone());
        let rsp_off_opt =
            raw_word_node_w64(&mut tmp_dag, &slot.entry_core.regs, REG_RSP).and_then(|rsp_n| {
                let base_n = regions.first()?.base_node;
                let sub_n = tmp_dag.alu_val(Width::W64, AluOp::Sub, rsp_n, base_n);
                tmp_dag.eval_ground_u64(sub_n).or_else(|| {
                    let (b, d) = tmp_dag.as_base_plus_disp(rsp_n);
                    if b == base_n { Some(d) } else { None }
                })
            });
        if let Some(rsp_off) = rsp_off_opt {
            for (oi, ov) in slot.entry_overrides.iter().enumerate() {
                if keep_ov[oi] && ov.region_idx == 0 && matches!(ov.val, AbsByte::Const(_)) {
                    let rel = (ov.off as u64).wrapping_sub(rsp_off) as i64;
                    if loop_written_rsp_disps.contains(&rel) {
                        keep_ov[oi] = false;
                    }
                }
            }
        }
    }
    let mut keep_pr = vec![true; slot.entry_pub_ranges.len()];
    if is_m3 && !slot.entry_pub_ranges.is_empty() {
        maybe_reset(&mut fail.back_dag, &mut fail.back_ctx, 128, 256);
        let (_, kp) = super::secrecy_pub_ranges::filter_join_pub_ranges(
            &mut fail.back_dag,
            &mut fail.back_ctx,
            &node_map,
            &fail.dest_prs,
            &slot.entry_pub_ranges,
        );
        keep_pr = kp;
        if keep_pr.iter().any(|&k| !k) {
            changed = true;
        }
    }
    let mut back_const_prs: Vec<(u8, u64, u64)> = Vec::new();
    if is_m3 && !fail.dest_prs.is_empty() {
        for bpr in &fail.dest_prs {
            if let (Some(po), Some(pl)) = (
                fail.back_dag.const_of(bpr.off_node),
                fail.back_dag.const_of(bpr.len_node),
            ) {
                if pl > 0
                    && pl <= 1024
                    && po.checked_add(pl).is_some_and(|hi| hi <= (u32::MAX as u64))
                {
                    let cand = (bpr.region_idx, po, pl);
                    if !back_const_prs.contains(&cand) {
                        back_const_prs.push(cand);
                    }
                }
            }
        }
    }
    let mut next_entry_ymm = slot.entry_ymm.clone();
    if let (Some(hy), Some(dy)) = (next_entry_ymm.as_deref_mut(), fail.dest_ymm.as_deref()) {
        if crate::explorer::widen_ymm_state(hy, dy, func_nodes_len as u16) {
            changed = true;
        }
    }
    fail.back_dag.truncate(base_nodes);
    fail.back_ctx = base_ctx;

    if !changed {
        return false;
    }

    let mut new_assumps = Vec::new();
    for (k, c) in slot.assumptions.iter().copied().enumerate() {
        if relax_ult_to_ule[k] {
            if let Constraint::Ult { a, b } = c {
                new_assumps.push(Constraint::Ule { a, b });
            }
        } else if keep_assump[k] {
            new_assumps.push(c);
        }
    }
    let mut is_outer_node = vec![false; slot.entry_nodes.len()];
    for (ni, nd) in slot.entry_nodes.iter().copied().enumerate() {
        let ok = match nd {
            SymNode::Const(_) => true,
            SymNode::Var(v) => v < slot.outer_vars,
            SymNode::AluVal { a, b, cf_in, .. } | SymNode::AluFlag { a, b, cf_in, .. } => {
                is_outer_node[a as usize]
                    && is_outer_node[b as usize]
                    && match cf_in {
                        AbsFlagPub::Const(_) => true,
                        AbsFlagPub::Sym(fn_i) => is_outer_node[fn_i as usize],
                    }
            }
            SymNode::UnaryVal { a, .. }
            | SymNode::SignExt { a, .. }
            | SymNode::CqoVal { a, .. }
            | SymNode::LoadPub { addr: a, .. }
            | SymNode::UnaryFlag { a, .. } => is_outer_node[a as usize],
            SymNode::ShiftVal { a, cnt, .. }
            | SymNode::ShiftFlag { a, cnt, .. }
            | SymNode::BitSetVal {
                a, bit_off: cnt, ..
            }
            | SymNode::BtCf {
                a, bit_off: cnt, ..
            } => is_outer_node[a as usize] && is_outer_node[cnt as usize],
            SymNode::DoubleShiftVal { dst, src, cnt, .. }
            | SymNode::DoubleShiftFlag { dst, src, cnt, .. } => {
                is_outer_node[dst as usize]
                    && is_outer_node[src as usize]
                    && is_outer_node[cnt as usize]
            }
            SymNode::AddrVal { base, index, .. } => {
                base.is_none_or(|b| is_outer_node[b as usize])
                    && index.is_none_or(|ix| is_outer_node[ix as usize])
            }
            SymNode::MulLo { a, b, .. }
            | SymNode::MulHi { a, b, .. }
            | SymNode::MulOvf { a, b, .. } => {
                is_outer_node[a as usize] && is_outer_node[b as usize]
            }
            SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
                is_outer_node[lo as usize]
                    && is_outer_node[hi as usize]
                    && is_outer_node[div as usize]
            }
            SymNode::Ite { cond, t_val, f_val } => {
                (match cond {
                    AbsFlagPub::Const(_) => true,
                    AbsFlagPub::Sym(fn_i) => is_outer_node[fn_i as usize],
                }) && is_outer_node[t_val as usize]
                    && is_outer_node[f_val as usize]
            }
            SymNode::SetccVal { cond } => match cond {
                AbsFlagPub::Const(_) => true,
                AbsFlagPub::Sym(fn_i) => is_outer_node[fn_i as usize],
            },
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
                .all(|bp| match bp {
                    uws_x86_ct::symbolic::domain::AbsBytePub::Const(_) => true,
                    uws_x86_ct::symbolic::domain::AbsBytePub::SymByte { node, .. } => {
                        is_outer_node[node as usize]
                    }
                }),
            SymNode::CondCode {
                cf, pf, zf, sf, of, ..
            } => [cf, pf, zf, sf, of].into_iter().all(|f| match f {
                AbsFlag::Secret | AbsFlag::Const(_) => true,
                AbsFlag::Sym(fn_i) => is_outer_node[fn_i as usize],
            }),
        };
        is_outer_node[ni] = ok;
    }

    let mut slot_dag = SymDag::from_nodes(slot.num_vars, (*slot.entry_nodes).clone());
    let mut new_core = slot.entry_core;
    let is_m2_pub_unk = regions
        .first()
        .is_some_and(|rg| matches!(rg.default_class, RegionDefault::PubUnknown));
    let mut promoted_reg_w64: Vec<(u16, u16, u16)> = Vec::new();
    for r in 0u8..16u8 {
        let base = (r as usize) * 8;
        if !drop_reg[base..base + 8].iter().any(|&d| d) {
            continue;
        }
        let old_n_opt = raw_word_node_w64(&mut slot_dag, &slot.entry_core.regs, r);
        let back_n32_opt = raw_word_node_w32(&mut fail.back_dag, &fail.dest_core.regs, r);
        let back_pub32 = back_n32_opt.is_some();
        let back_n_opt = raw_word_node_w64(&mut fail.back_dag, &fail.dest_core.regs, r);
        // In M2 `PubUnknown` mode, a 0/1 boolean flag register updated via `cmov`/`setcc` (`Ite` /
        // `SetccVal`) does not need an unconstrained `RegVal32`/`RegVal` header var; dropping it
        // directly to `Secret` keeps `SingleTracePromote` working while letting the loop header
        // subsume sibling entry paths whose inner loop already widened the flag to `Secret`.
        let drop_m2_bool_ite = is_m2_pub_unk
            && old_n_opt
                .and_then(|n| slot_dag.eval_ground_u64(n))
                .is_some_and(|c| c <= 1)
            && (back_n32_opt.is_some_and(|n| {
                matches!(
                    fail.back_dag.nodes.get(n as usize),
                    Some(SymNode::Ite { .. } | SymNode::SetccVal { .. })
                )
            }) || back_n_opt.is_some_and(|n| {
                matches!(
                    fail.back_dag.nodes.get(n as usize),
                    Some(SymNode::Ite { .. } | SymNode::SetccVal { .. })
                )
            }));
        if r != REG_RSP
            && !drop_m2_bool_ite
            && old_n_opt.is_some()
            && back_pub32
            && !slot
                .header_vars
                .contains(&HeaderVarKind::RegVal32 { reg: r })
        {
            let vp = slot_dag.alloc_var();
            slot.header_vars.push(HeaderVarKind::RegVal32 { reg: r });
            slot.num_vars = slot_dag.num_vars;
            let vp_n = slot_dag.var(vp);
            write_reg_local(
                &mut new_core.regs,
                r,
                Width::W32,
                false,
                abs_word_from_node(vp_n),
            );
        } else if r != REG_RSP
            && !drop_m2_bool_ite
            && old_n_opt.is_some()
            && back_n_opt.is_some()
            && !slot.header_vars.contains(&HeaderVarKind::RegVal { reg: r })
        {
            let old_n = old_n_opt.unwrap();
            let back_n = back_n_opt.unwrap();
            let vp = slot_dag.alloc_var();
            slot.header_vars.push(HeaderVarKind::RegVal { reg: r });
            slot.num_vars = slot_dag.num_vars;
            let vp_n = slot_dag.var(vp);
            write_reg_local(
                &mut new_core.regs,
                r,
                Width::W64,
                true,
                abs_word_from_node(vp_n),
            );
            promoted_reg_w64.push((old_n, back_n, vp_n));
            // Transfer outer-only `Ult`/`Ule` bounds from the old register expression (e.g.
            // affine `16 * v_iter < pt_len` when `%rbp` is demoted to non-affine `RegVal`)
            // whenever the bound is also provable for `back_n` on the failing back-edge.
            for &orig_c in &slot.assumptions {
                match orig_c {
                    Constraint::Ult { a, b }
                        if a == old_n
                            && (b as usize) < node_map.len()
                            && is_outer_node.get(b as usize).copied().unwrap_or(false) =>
                    {
                        let mb = node_map[b as usize];
                        let (s0, n0) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                        if fail
                            .back_ctx
                            .prove_ult(&mut fail.back_dag, back_n, mb)
                            .is_some()
                        {
                            let tc = Constraint::Ult { a: vp_n, b };
                            if !new_assumps.contains(&tc) {
                                new_assumps.push(tc);
                            }
                        } else {
                            fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                            let (s1, n1) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                            if fail
                                .back_ctx
                                .prove_ule(&mut fail.back_dag, back_n, mb)
                                .is_some()
                            {
                                let tc = Constraint::Ule { a: vp_n, b };
                                if !new_assumps.contains(&tc) {
                                    new_assumps.push(tc);
                                }
                            } else {
                                fail.back_ctx.rollback_to(&mut fail.back_dag, s1, n1);
                            }
                        }
                    }
                    Constraint::Ule { a, b }
                        if a == old_n
                            && (b as usize) < node_map.len()
                            && is_outer_node.get(b as usize).copied().unwrap_or(false) =>
                    {
                        let mb = node_map[b as usize];
                        let (s0, n0) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                        if fail
                            .back_ctx
                            .prove_ule(&mut fail.back_dag, back_n, mb)
                            .is_some()
                        {
                            let tc = Constraint::Ule { a: vp_n, b };
                            if !new_assumps.contains(&tc) {
                                new_assumps.push(tc);
                            }
                        } else {
                            fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                        }
                    }
                    Constraint::Ule { a, b }
                        if b == old_n
                            && (a as usize) < node_map.len()
                            && is_outer_node.get(a as usize).copied().unwrap_or(false) =>
                    {
                        let ma = node_map[a as usize];
                        let (s0, n0) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                        if fail
                            .back_ctx
                            .prove_ule(&mut fail.back_dag, ma, back_n)
                            .is_some()
                        {
                            let tc = Constraint::Ule { a, b: vp_n };
                            if !new_assumps.contains(&tc) {
                                new_assumps.push(tc);
                            }
                        } else {
                            fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                        }
                    }
                    Constraint::Ult { a, b }
                        if b == old_n
                            && (a as usize) < node_map.len()
                            && is_outer_node.get(a as usize).copied().unwrap_or(false) =>
                    {
                        let ma = node_map[a as usize];
                        let (s0, n0) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                        if fail
                            .back_ctx
                            .prove_ult(&mut fail.back_dag, ma, back_n)
                            .is_some()
                        {
                            let tc = Constraint::Ult { a, b: vp_n };
                            if !new_assumps.contains(&tc) {
                                new_assumps.push(tc);
                            }
                        } else {
                            fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                        }
                    }
                    _ => {}
                }
            }
            // When promoting a ground-constant GPR (e.g. `out_pos = Const(0)` after a
            // zero-length fast-skip back-edge) to `RegVal`, `slot.assumptions` has no
            // explicit `Ule(Const(0), cap)` to transfer. Inherit any small constant upper
            // bound already proven for a symbolic `back_n` on the failing back-edge, and
            // when `ov == 0`, also inherit `Ule(vp_n, other_reg_var)` against existing
            // public W64 header registers (e.g. `m_off <= hs_len` in `try_complete_client_handshake`).
            if let Some(ov) = slot_dag.eval_ground_u64(old_n) {
                if fail.back_dag.eval_ground_u64(back_n).is_none() {
                    if let Some(ub) = fail.back_ctx.tight_const_max_of(&fail.back_dag, back_n) {
                        if ov <= ub && ub > 1 && ub <= 65536 {
                            let (s0, n0) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                            let c_ub_b = fail.back_dag.const_u64(ub);
                            if fail
                                .back_ctx
                                .prove_ule(&mut fail.back_dag, back_n, c_ub_b)
                                .is_some()
                            {
                                let c_ub_s = slot_dag.const_u64(ub);
                                let tc = Constraint::Ule { a: vp_n, b: c_ub_s };
                                if !new_assumps.contains(&tc) {
                                    new_assumps.push(tc);
                                }
                            } else {
                                fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                            }
                        }
                    }
                    if ov == 0 {
                        for other_r in 0u8..16u8 {
                            if other_r == r || other_r == REG_RSP {
                                continue;
                            }
                            let Some(other_slot_n) =
                                raw_word_node_w64(&mut slot_dag, &slot.entry_core.regs, other_r)
                            else {
                                continue;
                            };
                            if !matches!(
                                slot_dag.nodes.get(other_slot_n as usize),
                                Some(SymNode::Var(_))
                            ) {
                                continue;
                            }
                            let other_base = (other_r as usize) * 8;
                            if drop_reg[other_base..other_base + 8].iter().any(|&d| d) {
                                continue;
                            }
                            let Some(other_back_n) = raw_word_node_w64(
                                &mut fail.back_dag,
                                &fail.dest_core.regs,
                                other_r,
                            ) else {
                                continue;
                            };
                            let (s0, n0) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                            if fail
                                .back_ctx
                                .prove_ule(&mut fail.back_dag, back_n, other_back_n)
                                .is_some()
                            {
                                let tc = Constraint::Ule {
                                    a: vp_n,
                                    b: other_slot_n,
                                };
                                if !new_assumps.contains(&tc) {
                                    new_assumps.push(tc);
                                }
                            } else {
                                fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                            }
                        }
                    }
                }
            }
        } else if is_m3
            && r != REG_RSP
            && !drop_m2_bool_ite
            && drop_reg[base]
            && !matches!(
                slot.entry_core.regs[base],
                AbsByte::Secret | AbsByte::Param(_)
            )
            && !matches!(
                fail.dest_core.regs[base],
                AbsByte::Secret | AbsByte::Param(_)
            )
            && !slot
                .header_vars
                .contains(&HeaderVarKind::RegVal8 { reg: r })
        {
            let existing_pos = slot.header_vars.iter().position(|k| {
                matches!(
                    *k,
                    HeaderVarKind::RegVal { reg: hr } | HeaderVarKind::RegVal32 { reg: hr }
                        if hr == r
                )
            });
            let node_uses_var = |nodes: &[SymNode], root: u16, var_id: u16| -> bool {
                let mut stack = vec![root];
                let mut seen = HashSet::new();
                while let Some(ni) = stack.pop() {
                    if !seen.insert(ni) {
                        continue;
                    }
                    let Some(&nd) = nodes.get(ni as usize) else {
                        continue;
                    };
                    if matches!(nd, SymNode::Var(v) if v == var_id) {
                        return true;
                    }
                    for_each_sym_node_child(nd, |ch| stack.push(ch));
                }
                false
            };
            let can_demote_or_promote = match existing_pos {
                None => Some(None),
                Some(pos) => {
                    let old_var = slot.outer_vars + (pos as u16);
                    let used_elsewhere =
                        (0u8..16u8).any(|or| {
                            or != r
                                && (0..8usize).any(|k| {
                                    let idx = (or as usize) * 8 + k;
                                    !drop_reg[idx]
                                        && matches!(
                                            new_core.regs[idx],
                                            AbsByte::PubExpr { node, .. }
                                                if node_uses_var(&slot_dag.nodes, node, old_var)
                                        )
                                })
                        }) || [
                            (0usize, slot.entry_core.flags.cf),
                            (1, slot.entry_core.flags.pf),
                            (2, slot.entry_core.flags.af),
                            (3, slot.entry_core.flags.zf),
                            (4, slot.entry_core.flags.sf),
                            (5, slot.entry_core.flags.of),
                            (6, slot.entry_core.flags.df),
                            (7, slot.entry_core.flags.if_flag),
                        ]
                        .into_iter()
                        .any(|(fi, fl)| {
                            !drop_flag[fi]
                                && matches!(
                                    fl,
                                    AbsFlag::Sym(node)
                                        if node_uses_var(&slot_dag.nodes, node, old_var)
                                )
                        }) || slot.entry_overrides.iter().enumerate().any(|(oi, ov)| {
                            keep_ov[oi]
                                && matches!(
                                    ov.val,
                                    AbsByte::PubExpr { node, .. }
                                        if node_uses_var(&slot_dag.nodes, node, old_var)
                                )
                        }) || slot.entry_pub_ranges.iter().enumerate().any(|(pi, pr)| {
                            keep_pr[pi]
                                && (node_uses_var(&slot_dag.nodes, pr.off_node, old_var)
                                    || node_uses_var(&slot_dag.nodes, pr.len_node, old_var))
                        });
                    if used_elsewhere {
                        None
                    } else {
                        Some(Some((pos, old_var)))
                    }
                }
            };
            match can_demote_or_promote {
                Some(existing) => {
                    let vp_n = match existing {
                        None => {
                            let vp = slot_dag.alloc_var();
                            slot.header_vars.push(HeaderVarKind::RegVal8 { reg: r });
                            slot.num_vars = slot_dag.num_vars;
                            slot_dag.var(vp)
                        }
                        Some((pos, old_var)) => {
                            new_assumps.retain(|&c| {
                                let mut used = false;
                                for_each_constraint_root(c, |rn| {
                                    if node_uses_var(&slot_dag.nodes, rn, old_var) {
                                        used = true;
                                    }
                                });
                                !used
                            });
                            slot.header_vars[pos] = HeaderVarKind::RegVal8 { reg: r };
                            slot_dag.var(old_var)
                        }
                    };
                    new_core.regs[base] = AbsByte::PubExpr {
                        node: vp_n,
                        byte_idx: 0,
                    };
                    for k in 1..8 {
                        if drop_reg[base + k] {
                            new_core.regs[base + k] = AbsByte::Secret;
                        }
                    }
                }
                None => {
                    for k in 0..8 {
                        if drop_reg[base + k] {
                            new_core.regs[base + k] = AbsByte::Secret;
                        }
                    }
                }
            }
        } else {
            for k in 0..8 {
                if drop_reg[base + k] {
                    new_core.regs[base + k] = AbsByte::Secret;
                }
            }
        }
    }
    if drop_flag[0] {
        new_core.flags.cf = AbsFlag::Secret;
    }
    if drop_flag[1] {
        new_core.flags.pf = AbsFlag::Secret;
    }
    if drop_flag[2] {
        new_core.flags.af = AbsFlag::Secret;
    }
    if drop_flag[3] {
        new_core.flags.zf = AbsFlag::Secret;
    }
    if drop_flag[4] {
        new_core.flags.sf = AbsFlag::Secret;
    }
    if drop_flag[5] {
        new_core.flags.of = AbsFlag::Secret;
    }
    if drop_flag[7] {
        new_core.flags.if_flag = AbsFlag::Secret;
    }
    // Promote dropped 8-byte public stack slots that carry a proven upper bound on both the old
    // header state and the failing back-edge (e.g. `Sha256::buf_len <= 63` in an outer loop whose
    // first iteration skipped `Sha256::update` via `CHANGE_CIPHER_SPEC`) into
    // `HeaderVarKind::StackSlot { off }` instead of dropping them to `PubUnknown`.
    let mut promoted_stack_offs: Vec<(u32, u16)> = Vec::new();
    {
        let mut cand_offs: Vec<u32> = Vec::new();
        for (oi, ov) in slot.entry_overrides.iter().enumerate() {
            if !keep_ov[oi]
                && ov.region_idx == 0
                && ((ov.off & 7) == 0 || matches!(ov.val, AbsByte::PubExpr { byte_idx: 0, .. }))
            {
                let start = if matches!(ov.val, AbsByte::PubExpr { byte_idx: 0, .. }) {
                    ov.off
                } else {
                    ov.off & !7
                };
                if !cand_offs.contains(&start) {
                    cand_offs.push(start);
                }
            }
        }
        cand_offs.sort_unstable();
        let mut last_end = 0u32;
        for off in cand_offs {
            if off < last_end || slot.header_vars.contains(&HeaderVarKind::StackSlot { off }) {
                continue;
            }
            let mut old_bytes = [AbsByte::Secret; 8];
            let mut back_bytes = [AbsByte::Secret; 8];
            let mut all_present = true;
            for k in 0..8usize {
                let target_off = off + (k as u32);
                let Some(ob) = lookup_override_local(&slot.entry_overrides, 0, target_off) else {
                    all_present = false;
                    break;
                };
                let Some(bb) = lookup_override_local(&fail.dest_ovs, 0, target_off) else {
                    all_present = false;
                    break;
                };
                old_bytes[k] = ob;
                back_bytes[k] = bb;
            }
            if !all_present {
                continue;
            }
            let Some(old_n) =
                raw_word_node_w64_from_word(&mut slot_dag, AbsWord { bytes: old_bytes })
            else {
                continue;
            };
            let Some(back_n) =
                raw_word_node_w64_from_word(&mut fail.back_dag, AbsWord { bytes: back_bytes })
            else {
                continue;
            };
            if !is_m3
                && slot_dag.eval_ground_u64(old_n).is_some()
                && fail.back_dag.eval_ground_u64(back_n).is_some()
            {
                continue;
            }
            let mut pending_bounds: Vec<(bool, u16)> = Vec::new(); // (is_ult, rhs_in_slot_dag)
            for &orig_c in &slot.assumptions {
                match orig_c {
                    Constraint::Ult { a, b }
                        if a == old_n
                            && (b as usize) < node_map.len()
                            && is_outer_node.get(b as usize).copied().unwrap_or(false) =>
                    {
                        let mb = node_map[b as usize];
                        let (s0, n0) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                        if fail
                            .back_ctx
                            .prove_ult(&mut fail.back_dag, back_n, mb)
                            .is_some()
                        {
                            pending_bounds.push((true, b));
                        } else {
                            fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                            let (s1, n1) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                            if fail
                                .back_ctx
                                .prove_ule(&mut fail.back_dag, back_n, mb)
                                .is_some()
                            {
                                pending_bounds.push((false, b));
                            } else {
                                fail.back_ctx.rollback_to(&mut fail.back_dag, s1, n1);
                            }
                        }
                    }
                    Constraint::Ule { a, b }
                        if a == old_n
                            && (b as usize) < node_map.len()
                            && is_outer_node.get(b as usize).copied().unwrap_or(false) =>
                    {
                        let mb = node_map[b as usize];
                        let (s0, n0) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                        if fail
                            .back_ctx
                            .prove_ule(&mut fail.back_dag, back_n, mb)
                            .is_some()
                        {
                            pending_bounds.push((false, b));
                        } else {
                            fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                        }
                    }
                    _ => {}
                }
            }
            if pending_bounds.is_empty() {
                if let Some(ov) = slot_dag.eval_ground_u64(old_n) {
                    if fail.back_dag.eval_ground_u64(back_n).is_none() {
                        if let Some(ub) = fail.back_ctx.tight_const_max_of(&fail.back_dag, back_n) {
                            if ov <= ub && ub > 1 && ub <= 65536 {
                                let (s0, n0) =
                                    (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                                let c_ub_b = fail.back_dag.const_u64(ub);
                                if fail
                                    .back_ctx
                                    .prove_ule(&mut fail.back_dag, back_n, c_ub_b)
                                    .is_some()
                                {
                                    let c_ub_s = slot_dag.const_u64(ub);
                                    pending_bounds.push((false, c_ub_s));
                                } else {
                                    fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                                }
                            }
                        }
                    }
                }
            }
            if is_m3 || !pending_bounds.is_empty() {
                let vp = slot_dag.alloc_var();
                slot.header_vars.push(HeaderVarKind::StackSlot { off });
                slot.num_vars = slot_dag.num_vars;
                let vp_n = slot_dag.var(vp);
                for (is_ult, b) in pending_bounds {
                    let tc = if is_ult {
                        Constraint::Ult { a: vp_n, b }
                    } else {
                        Constraint::Ule { a: vp_n, b }
                    };
                    if !new_assumps.contains(&tc) {
                        new_assumps.push(tc);
                    }
                }
                promoted_stack_offs.push((off, vp_n));
                last_end = off.saturating_add(8);
            }
        }
    }
    let mut promoted_sub_stack_offs: Vec<(u32, u8, u16)> = Vec::new();
    if is_m3 {
        let mut sub_offs: Vec<u32> = Vec::new();
        for (oi, ov) in slot.entry_overrides.iter().enumerate() {
            if !keep_ov[oi]
                && ov.region_idx == 0
                && !promoted_stack_offs
                    .iter()
                    .any(|&(po, _)| ov.off >= po && ov.off < po.saturating_add(8))
                && matches!(ov.val, AbsByte::Const(_) | AbsByte::PubExpr { .. })
                && matches!(
                    lookup_override_local(&fail.dest_ovs, 0, ov.off),
                    Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                )
                && !sub_offs.contains(&ov.off)
            {
                sub_offs.push(ov.off);
            }
        }
        sub_offs.sort_unstable();
        let sub_set: HashSet<u32> = sub_offs.iter().copied().collect();
        let mut idx = 0usize;
        while idx < sub_offs.len() {
            let off = sub_offs[idx];
            let has_pub_0_run = |start: u32, w: u32| -> bool {
                let first_zero = matches!(
                    lookup_override_local(&slot.entry_overrides, 0, start),
                    Some(AbsByte::PubExpr { byte_idx: 0, .. })
                ) || matches!(
                    lookup_override_local(&fail.dest_ovs, 0, start),
                    Some(AbsByte::PubExpr { byte_idx: 0, .. })
                );
                first_zero && (0..w).all(|k| sub_set.contains(&(start + k)))
            };
            let mut chosen: Option<(u8, u16, u16, Option<(usize, u16)>)> = None;
            for cand_w in [4u8, 2, 1] {
                let cw32 = cand_w as u32;
                let eligible = match cand_w {
                    4 => {
                        (off.is_multiple_of(4) || has_pub_0_run(off, 4))
                            && (0..4u32).all(|k| sub_set.contains(&(off + k)))
                    }
                    2 => {
                        (off.is_multiple_of(2) || has_pub_0_run(off, 2))
                            && (0..2u32).all(|k| sub_set.contains(&(off + k)))
                    }
                    _ => true,
                };
                if !eligible {
                    continue;
                }
                let mut existing: Option<(usize, u16)> = None;
                let mut bad_overlap = false;
                for (pos, hv) in slot.header_vars.iter().enumerate() {
                    let overlaps = match *hv {
                        HeaderVarKind::StackSlot { off: ho } => {
                            off < ho.saturating_add(8) && off.saturating_add(cw32) > ho
                        }
                        HeaderVarKind::StackSlotBytes { off: ho, width: hw } => {
                            off < ho.saturating_add(hw as u32) && off.saturating_add(cw32) > ho
                        }
                        _ => false,
                    };
                    if !overlaps {
                        continue;
                    }
                    let demotable = match *hv {
                        HeaderVarKind::StackSlot { off: ho } => ho == off && cand_w < 8,
                        HeaderVarKind::StackSlotBytes { off: ho, width: hw } => {
                            ho == off && hw > cand_w
                        }
                        _ => false,
                    };
                    if demotable
                        && existing.is_none()
                        && let Some(old_var) = (pos as u16)
                            .checked_add(slot.outer_vars)
                            .filter(|&v| v < slot.num_vars)
                    {
                        existing = Some((pos, old_var));
                    } else {
                        bad_overlap = true;
                        break;
                    }
                }
                if bad_overlap {
                    continue;
                }
                let mut old_bytes = [AbsByte::Secret; 4];
                let mut back_bytes = [AbsByte::Secret; 4];
                let mut all_present = true;
                for k in 0..(cand_w as usize) {
                    let target_off = off + (k as u32);
                    let Some(ob) = lookup_override_local(&slot.entry_overrides, 0, target_off)
                    else {
                        all_present = false;
                        break;
                    };
                    let Some(bb) = lookup_override_local(&fail.dest_ovs, 0, target_off) else {
                        all_present = false;
                        break;
                    };
                    old_bytes[k] = ob;
                    back_bytes[k] = bb;
                }
                if !all_present {
                    continue;
                }
                let Some(old_n) =
                    extract_subword_node(&mut slot_dag, &old_bytes[..(cand_w as usize)])
                else {
                    continue;
                };
                let Some(back_n) =
                    extract_subword_node(&mut fail.back_dag, &back_bytes[..(cand_w as usize)])
                else {
                    continue;
                };
                chosen = Some((cand_w, old_n, back_n, existing));
                break;
            }
            let Some((w, old_n, back_n, existing)) = chosen else {
                idx += 1;
                continue;
            };
            let w32 = w as u32;
            while idx < sub_offs.len() && sub_offs[idx] < off.saturating_add(w32) {
                idx += 1;
            }
            let mut is_bool_u8 = false;
            if w == 1 {
                let old_le1 = slot_dag.eval_ground_u64(old_n).is_some_and(|v| v <= 1)
                    || slot.assumptions.iter().any(|c| match *c {
                        Constraint::Ule { a, b } if a == old_n => {
                            slot_dag.eval_ground_u64(b).is_some_and(|v| v <= 1)
                        }
                        Constraint::Ult { a, b } if a == old_n => {
                            slot_dag.eval_ground_u64(b).is_some_and(|v| v <= 2)
                        }
                        _ => false,
                    });
                if old_le1 {
                    let (s0, n0) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                    let c1_b = fail.back_dag.const_u64(1);
                    let back_le1 = fail
                        .back_dag
                        .eval_ground_u64(back_n)
                        .is_some_and(|v| v <= 1)
                        || fail
                            .back_ctx
                            .tight_const_max_of(&fail.back_dag, back_n)
                            .is_some_and(|ub| ub <= 1)
                        || fail
                            .back_ctx
                            .prove_ule(&mut fail.back_dag, back_n, c1_b)
                            .is_some();
                    fail.back_ctx.rollback_to(&mut fail.back_dag, s0, n0);
                    is_bool_u8 = back_le1;
                }
            }
            let vp_n = match existing {
                None => {
                    let vp = slot_dag.alloc_var();
                    slot.header_vars
                        .push(HeaderVarKind::StackSlotBytes { off, width: w });
                    slot.num_vars = slot_dag.num_vars;
                    slot_dag.var(vp)
                }
                Some((pos, old_var)) => {
                    let node_uses_var = |nodes: &[SymNode], root: u16, var_id: u16| -> bool {
                        let mut stack = vec![root];
                        let mut seen = HashSet::new();
                        while let Some(ni) = stack.pop() {
                            if !seen.insert(ni) {
                                continue;
                            }
                            let Some(&nd) = nodes.get(ni as usize) else {
                                continue;
                            };
                            if matches!(nd, SymNode::Var(v) if v == var_id) {
                                return true;
                            }
                            for_each_sym_node_child(nd, |ch| stack.push(ch));
                        }
                        false
                    };
                    new_assumps.retain(|&c| {
                        let mut used = false;
                        for_each_constraint_root(c, |rn| {
                            if node_uses_var(&slot_dag.nodes, rn, old_var) {
                                used = true;
                            }
                        });
                        !used
                    });
                    slot.header_vars[pos] = HeaderVarKind::StackSlotBytes { off, width: w };
                    slot_dag.var(old_var)
                }
            };
            if is_bool_u8 {
                let c1_s = slot_dag.const_u64(1);
                let tc = Constraint::Ule { a: vp_n, b: c1_s };
                if !new_assumps.contains(&tc) {
                    new_assumps.push(tc);
                }
            }
            promoted_sub_stack_offs.push((off, w, vp_n));
        }
    }
    let mut new_ovs = Vec::new();
    for (oi, ov) in slot.entry_overrides.iter().copied().enumerate() {
        if keep_ov[oi]
            && !(ov.region_idx == 0
                && (promoted_stack_offs
                    .iter()
                    .any(|&(po, _)| ov.off >= po && ov.off < po.saturating_add(8))
                    || promoted_sub_stack_offs
                        .iter()
                        .any(|&(po, pw, _)| ov.off >= po && ov.off < po.saturating_add(pw as u32))))
        {
            new_ovs.push(ov);
        }
    }
    for (off, vp_n) in promoted_stack_offs {
        let aw = abs_word_from_node(vp_n);
        for k in 0..8usize {
            new_ovs.push(TrackedMemByte {
                region_idx: 0,
                off: off + (k as u32),
                val: aw.bytes[k],
            });
        }
    }
    for (off, w, vp_n) in promoted_sub_stack_offs {
        let aw = abs_word_from_node(vp_n);
        for k in 0..(w as usize) {
            new_ovs.push(TrackedMemByte {
                region_idx: 0,
                off: off + (k as u32),
                val: aw.bytes[k],
            });
        }
    }

    let mut kept_prs: Vec<uws_x86_ct::symbolic::cert::PubMemRange> = slot
        .entry_pub_ranges
        .iter()
        .copied()
        .enumerate()
        .filter_map(|(pi, pr)| keep_pr.get(pi).copied().unwrap_or(true).then_some(pr))
        .collect();
    if is_m3 && !promoted_reg_w64.is_empty() {
        for (pi, &pr) in slot.entry_pub_ranges.iter().enumerate() {
            if keep_pr.get(pi).copied().unwrap_or(true)
                || kept_prs.len() >= uws_x86_ct::symbolic::cert::MAX_PUB_RANGES
            {
                continue;
            }
            let matched_reg = promoted_reg_w64.iter().find_map(|&(old_n, back_n, vp_n)| {
                if pr.len_node == old_n {
                    Some((back_n, vp_n, 0u64))
                } else if let (Some(old_v), Some(pr_len_v)) = (
                    slot_dag.eval_ground_u64(old_n),
                    slot_dag.eval_ground_u64(pr.len_node),
                ) {
                    if old_v > pr_len_v && old_v - pr_len_v <= 64 {
                        Some((back_n, vp_n, old_v - pr_len_v))
                    } else {
                        None
                    }
                } else {
                    None
                }
            });
            let Some((back_n, vp_n, bias)) = matched_reg else {
                continue;
            };
            let Some(po) = slot_dag.eval_ground_u64(pr.off_node) else {
                continue;
            };
            let want_back_n = if bias == 0 {
                back_n
            } else {
                let b_c = fail.back_dag.const_u64(bias);
                fail.back_dag.alu_val(
                    uws_x86_ct::isa::model::Width::W64,
                    uws_x86_ct::isa::model::AluOp::Sub,
                    back_n,
                    b_c,
                )
            };
            let found_back = fail.dest_prs.iter().any(|bpr| {
                if bpr.region_idx != pr.region_idx
                    || fail.back_dag.eval_ground_u64(bpr.off_node) != Some(po)
                {
                    return false;
                }
                if bpr.len_node == want_back_n {
                    return true;
                }
                let (s_b, n_b) = (fail.back_ctx.steps.len(), fail.back_dag.nodes.len());
                let eq = fail
                    .back_ctx
                    .prove_eq(&mut fail.back_dag, bpr.len_node, want_back_n)
                    .is_some();
                fail.back_ctx.rollback_to(&mut fail.back_dag, s_b, n_b);
                eq
            });
            if found_back {
                let new_len_node = if bias == 0 {
                    vp_n
                } else {
                    let b_c = slot_dag.const_u64(bias);
                    slot_dag.alu_val(
                        uws_x86_ct::isa::model::Width::W64,
                        uws_x86_ct::isa::model::AluOp::Sub,
                        vp_n,
                        b_c,
                    )
                };
                let new_pr = uws_x86_ct::symbolic::cert::PubMemRange {
                    region_idx: pr.region_idx,
                    off_node: pr.off_node,
                    len_node: new_len_node,
                };
                if !kept_prs.contains(&new_pr) {
                    kept_prs.push(new_pr);
                }
            }
        }
    }
    if is_m3 && !back_const_prs.is_empty() {
        for (ridx, po, pl) in back_const_prs {
            if kept_prs.len() >= uws_x86_ct::symbolic::cert::MAX_PUB_RANGES {
                break;
            }
            let already_covered = kept_prs.iter().any(|pr| {
                pr.region_idx == ridx
                    && slot_dag
                        .eval_ground_u64(pr.off_node)
                        .zip(slot_dag.eval_ground_u64(pr.len_node))
                        .is_some_and(|(so, sl)| so <= po && po + pl <= so.saturating_add(sl))
            });
            if already_covered {
                continue;
            }
            let hi = po + pl;
            let all_entry_ovs_pub = (po..hi).all(|off| {
                matches!(
                    lookup_override_local(&slot.entry_overrides, ridx, off as u32),
                    Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                )
            });
            let any_dropped = slot.entry_overrides.iter().enumerate().any(|(oi, ov)| {
                ov.region_idx == ridx
                    && (ov.off as u64) >= po
                    && (ov.off as u64) < hi
                    && !keep_ov[oi]
            });
            if all_entry_ovs_pub && any_dropped {
                let off_node = slot_dag.const_u64(po);
                let len_node = slot_dag.const_u64(pl);
                kept_prs.push(uws_x86_ct::symbolic::cert::PubMemRange {
                    region_idx: ridx,
                    off_node,
                    len_node,
                });
            }
        }
    }
    let (comp_nodes, comp_core, comp_ovs, comp_assumps, comp_prs) =
        compact_block_entry_with_pub_ranges(
            func_nodes_len,
            &slot_dag,
            &new_core,
            &new_ovs,
            &new_assumps,
            &kept_prs,
        );
    slot.entry_node_len = comp_nodes.len() as u16;
    slot.entry_nodes = std::rc::Rc::new(comp_nodes);
    slot.entry_core = comp_core;
    slot.entry_overrides = comp_ovs;
    slot.assumptions = comp_assumps;
    slot.entry_pub_ranges = comp_prs;
    slot.entry_ymm = next_entry_ymm;
    slot.widen_count = slot.widen_count.saturating_add(1);
    slot.explored = false;
    slot.final_block = None;
    true
}

#[allow(clippy::too_many_arguments)]
/// Zero-allocation necessary-condition pre-check for `build_edge_cert_to_slot`: rejects
/// impossible `(NonSecret, Secret)` or conflicting concrete `(Const/Param)` mismatches on
/// registers, flags, and entry overrides before cloning `edge_ctx`, embedding DAG nodes, or
/// running assumption proofs.
#[inline]
pub(super) fn edge_can_subsume_fast(
    dst: &BlockSlot,
    src_core: &SymCoreState,
    src_ovs: &[TrackedMemByte],
) -> bool {
    if src_core.rip != dst.entry_core.rip {
        return false;
    }
    let byte_ok = |d: AbsByte, s: AbsByte| -> bool {
        match (d, s) {
            (AbsByte::Secret, _) => true,
            (_, AbsByte::Secret) => false,
            (AbsByte::Const(a), AbsByte::Const(b)) => a == b,
            (AbsByte::Param(a), AbsByte::Param(b)) => a == b,
            _ => true,
        }
    };
    for i in 0..128 {
        if !byte_ok(dst.entry_core.regs[i], src_core.regs[i]) {
            return false;
        }
    }
    let flag_ok = |d: AbsFlag, s: AbsFlag| -> bool {
        match (d, s) {
            (AbsFlag::Secret, _) => true,
            (_, AbsFlag::Secret) => false,
            (AbsFlag::Const(a), AbsFlag::Const(b)) => a == b,
            _ => true,
        }
    };
    let df = dst.entry_core.flags;
    let sf = src_core.flags;
    if !flag_ok(df.cf, sf.cf)
        || !flag_ok(df.pf, sf.pf)
        || !flag_ok(df.af, sf.af)
        || !flag_ok(df.zf, sf.zf)
        || !flag_ok(df.sf, sf.sf)
        || !flag_ok(df.of, sf.of)
        || !flag_ok(df.df, sf.df)
        || !flag_ok(df.if_flag, sf.if_flag)
    {
        return false;
    }
    let src_ov_map = (dst.entry_overrides.len() >= 8 && src_ovs.len() >= 16)
        .then(|| build_override_map(src_ovs));
    for ov in &dst.entry_overrides {
        if matches!(ov.val, AbsByte::Secret) {
            continue;
        }
        let sb = lookup_override_abs_fast(src_ovs, src_ov_map.as_ref(), ov.region_idx, ov.off);
        if !byte_ok(ov.val, sb) {
            return false;
        }
    }
    true
}

pub(super) fn build_edge_cert_to_slot(
    num_func_vars: u16,
    dst: &BlockSlot,
    target_block: u16,
    var_subst: Vec<u16>,
    edge_dag: &mut SymDag,
    edge_ctx: &mut ProofCtx,
    edge_hyps: Vec<Constraint>,
    edge_hyp_sources: Vec<Option<u16>>,
    src_core: &SymCoreState,
    src_ovs: &[TrackedMemByte],
) -> Result<OwnedEdgeCert, String> {
    if src_core.rip != dst.entry_core.rip {
        return Err(format!(
            "RIP mismatch 0x{:x} vs 0x{:x}",
            src_core.rip, dst.entry_core.rip
        ));
    }
    if var_subst.len() != (dst.num_vars as usize) || dst.num_vars < num_func_vars {
        return Err("var_subst length mismatch".to_string());
    }
    if !edge_can_subsume_fast(dst, src_core, src_ovs) {
        return Err("fast reg/flag/override mismatch".to_string());
    }

    let node_map = embed_nodes_into_dag(
        &dst.entry_nodes,
        dst.entry_node_len as usize,
        &var_subst,
        edge_dag,
    )?;

    let mut assumption_proofs = Vec::with_capacity(dst.assumptions.len());
    for c in &dst.assumptions {
        let mc = map_constraint_exec(*c, &node_map);
        let st = prove_constraint_in_ctx(edge_dag, edge_ctx, mc)
            .ok_or_else(|| format!("unproven assumption {c:?} (mapped {mc:?})"))?;
        assumption_proofs.push(st);
    }

    let mut reg_eq_steps = [None; 128];
    for i in 0..128 {
        reg_eq_steps[i] = prove_abs_byte_embed_subsumes(
            edge_dag,
            edge_ctx,
            dst.entry_core.regs[i],
            &node_map,
            src_core.regs[i],
        )
        .map_err(|_| {
            format!(
                "reg byte {i} (r{}) mismatch: dst={:?}, src={:?}",
                i / 8,
                dst.entry_core.regs[i],
                src_core.regs[i]
            )
        })?;
    }

    let flag_eq_steps = [
        prove_abs_flag_embed_subsumes(
            edge_dag,
            edge_ctx,
            dst.entry_core.flags.cf,
            &node_map,
            src_core.flags.cf,
        )
        .map_err(|_| "cf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            edge_dag,
            edge_ctx,
            dst.entry_core.flags.pf,
            &node_map,
            src_core.flags.pf,
        )
        .map_err(|_| "pf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            edge_dag,
            edge_ctx,
            dst.entry_core.flags.af,
            &node_map,
            src_core.flags.af,
        )
        .map_err(|_| "af mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            edge_dag,
            edge_ctx,
            dst.entry_core.flags.zf,
            &node_map,
            src_core.flags.zf,
        )
        .map_err(|_| "zf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            edge_dag,
            edge_ctx,
            dst.entry_core.flags.sf,
            &node_map,
            src_core.flags.sf,
        )
        .map_err(|_| "sf mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            edge_dag,
            edge_ctx,
            dst.entry_core.flags.of,
            &node_map,
            src_core.flags.of,
        )
        .map_err(|_| "of mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            edge_dag,
            edge_ctx,
            dst.entry_core.flags.df,
            &node_map,
            src_core.flags.df,
        )
        .map_err(|_| "df mismatch".to_string())?,
        prove_abs_flag_embed_subsumes(
            edge_dag,
            edge_ctx,
            dst.entry_core.flags.if_flag,
            &node_map,
            src_core.flags.if_flag,
        )
        .map_err(|_| "if_flag mismatch".to_string())?,
    ];

    let src_ov_map = (dst.entry_overrides.len() >= 12 && src_ovs.len() >= 12)
        .then(|| build_override_map(src_ovs));
    let mut ov_eq_steps = Vec::with_capacity(dst.entry_overrides.len());
    for ov in &dst.entry_overrides {
        let sb = lookup_override_abs_fast(src_ovs, src_ov_map.as_ref(), ov.region_idx, ov.off);
        let st = prove_abs_byte_embed_subsumes(edge_dag, edge_ctx, ov.val, &node_map, sb)
            .map_err(|_| format!("override (r={}, off={}) mismatch", ov.region_idx, ov.off))?;
        ov_eq_steps.push(st);
    }

    // Notice `prove_*` may have interned extra intermediate nodes in `edge_dag`!
    // Copy `edge_dag.nodes` back into caller `src_dag`?!
    // WAIT: `check_edge_cert` evaluates `edge_steps`, `var_subst`, and `node_map` in `src_nodes` (`block.nodes`)!
    // So any nodes interned in `edge_dag` MUST also be interned in `src_dag`!
    // Handled cleanly by returning `OwnedEdgeCert` AND syncing `edge_dag` nodes back to `src_dag` in caller — wait:
    // even better, let's pass `src_dag` directly into `build_edge_deduction_ctx` (mutating `src_dag` monotonic-append-only!)!
    let _ = num_func_vars;
    Ok(OwnedEdgeCert {
        target_block,
        var_subst,
        node_map,
        edge_hyps,
        edge_hyp_sources,
        edge_steps: edge_ctx.steps.clone(),
        assumption_proofs,
        reg_eq_steps,
        flag_eq_steps,
        ov_eq_steps,
    })
}

#[allow(dead_code)]
pub enum WidenJoinOutcome {
    Widened(FailedWidenSig),
    SkippedFailed,
    Blocked,
}

/// Widen `slots[c_idx]`'s assumptions, regs, flags, and overrides so `dest_core` / `dest_ovs`
/// subsumes into `slots[c_idx]`, while patching all already-emitted `OwnedEdgeCert`s targeting `c_idx`!
#[allow(clippy::too_many_arguments, dead_code)]
pub fn widen_slot_for_join(
    slots: &mut [BlockSlot],
    c_idx: usize,
    id_subst: &[u16],
    edge_dag: &mut SymDag,
    edge_ctx: &mut ProofCtx,
    dest_core: &SymCoreState,
    dest_ovs: &[TrackedMemByte],
    drop_all_flag_eqs: bool,
    extra_drop_regs: &[bool; 16],
    drop_all_status_flags: bool,
    dead_stack_rsp_off: Option<u32>,
) -> bool {
    matches!(
        widen_slot_for_join_with_sig(
            slots,
            c_idx,
            id_subst,
            edge_dag,
            edge_ctx,
            dest_core,
            dest_ovs,
            drop_all_flag_eqs,
            extra_drop_regs,
            drop_all_status_flags,
            dead_stack_rsp_off,
            &[0u8; 16],
        ),
        WidenJoinOutcome::Widened(_)
    )
}

pub struct WidenSlotPlan {
    keep_assump: Vec<bool>,
    drop_reg: [bool; 128],
    drop_flag: [bool; 8],
    keep_ov: Vec<bool>,
    pub sig: FailedWidenSig,
    pub dropped_live_assump: bool,
}

pub enum WidenPlanOutcome {
    Ready(WidenSlotPlan),
    SkippedFailed,
    Blocked,
}

#[allow(clippy::too_many_arguments, dead_code)]
pub fn plan_widen_slot_for_join(
    slot: &BlockSlot,
    id_subst: &[u16],
    edge_dag: &mut SymDag,
    edge_ctx: &mut ProofCtx,
    dest_core: &SymCoreState,
    dest_ovs: &[TrackedMemByte],
    drop_all_flag_eqs: bool,
    extra_drop_regs: &[bool; 16],
    drop_all_status_flags: bool,
    dead_stack_rsp_off: Option<u32>,
    must_pub_bytes: &[u8; 16],
) -> WidenPlanOutcome {
    plan_widen_slot_for_join_with_prune(
        slot,
        id_subst,
        edge_dag,
        edge_ctx,
        dest_core,
        dest_ovs,
        drop_all_flag_eqs,
        extra_drop_regs,
        drop_all_status_flags,
        dead_stack_rsp_off,
        must_pub_bytes,
        None,
        None,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn plan_widen_slot_for_join_with_prune(
    slot: &BlockSlot,
    id_subst: &[u16],
    edge_dag: &mut SymDag,
    edge_ctx: &mut ProofCtx,
    dest_core: &SymCoreState,
    dest_ovs: &[TrackedMemByte],
    drop_all_flag_eqs: bool,
    extra_drop_regs: &[bool; 16],
    drop_all_status_flags: bool,
    dead_stack_rsp_off: Option<u32>,
    must_pub_bytes: &[u8; 16],
    prune_dead_assump_func_vars: Option<u16>,
    needed_stack_offs: Option<&HashSet<u32>>,
    is_jmp_to_ret: bool,
) -> WidenPlanOutcome {
    let Ok(node_map) = embed_nodes_into_dag(
        &slot.entry_nodes,
        slot.entry_node_len as usize,
        id_subst,
        edge_dag,
    ) else {
        return WidenPlanOutcome::Blocked;
    };

    let mut keep_assump = vec![true; slot.assumptions.len()];
    let mut changed = false;
    for (k, c) in slot.assumptions.iter().enumerate() {
        if drop_all_flag_eqs && matches!(c, Constraint::FlagEq { .. }) {
            keep_assump[k] = false;
            changed = true;
            continue;
        }
        let mc = map_constraint_exec(*c, &node_map);
        if prove_constraint_in_ctx(edge_dag, edge_ctx, mc).is_none() {
            keep_assump[k] = false;
            changed = true;
        }
    }

    let mut drop_reg = [false; 128];
    for i in 0..128 {
        if prove_abs_byte_embed_subsumes(
            edge_dag,
            edge_ctx,
            slot.entry_core.regs[i],
            &node_map,
            dest_core.regs[i],
        )
        .is_err()
        {
            drop_reg[i] = true;
            changed = true;
        }
    }
    for r in 0..16usize {
        if extra_drop_regs[r] && r != (REG_RSP as usize) {
            for k in (r * 8)..(r * 8 + 8) {
                if !matches!(slot.entry_core.regs[k], AbsByte::Secret) && !drop_reg[k] {
                    drop_reg[k] = true;
                    changed = true;
                }
            }
        }
    }

    let mut drop_flag = [false; 8];
    let cur_f = slot.entry_core.flags;
    let flag_pairs = [
        (0, cur_f.cf, dest_core.flags.cf),
        (1, cur_f.pf, dest_core.flags.pf),
        (2, cur_f.af, dest_core.flags.af),
        (3, cur_f.zf, dest_core.flags.zf),
        (4, cur_f.sf, dest_core.flags.sf),
        (5, cur_f.of, dest_core.flags.of),
        (6, cur_f.df, dest_core.flags.df),
        (7, cur_f.if_flag, dest_core.flags.if_flag),
    ];
    for (fi, df, sf) in flag_pairs {
        if prove_abs_flag_embed_subsumes(edge_dag, edge_ctx, df, &node_map, sf).is_err() {
            if fi == 6 {
                return WidenPlanOutcome::Blocked; // DF must stay Const(false)
            }
            drop_flag[fi] = true;
            changed = true;
        }
    }
    if drop_all_status_flags {
        for (fi, df, _) in flag_pairs.into_iter().take(6) {
            if !matches!(df, AbsFlag::Secret) && !drop_flag[fi] {
                drop_flag[fi] = true;
                changed = true;
            }
        }
    }

    let dest_ov_map = (slot.entry_overrides.len() >= 12 && dest_ovs.len() >= 12)
        .then(|| build_override_map(dest_ovs));
    let mut keep_ov = vec![true; slot.entry_overrides.len()];
    for (oi, ov) in slot.entry_overrides.iter().enumerate() {
        if dead_stack_rsp_off.is_some_and(|rsp_off| ov.region_idx == 0 && ov.off < rsp_off) {
            keep_ov[oi] = false;
            changed = true;
            continue;
        }
        if ov.region_idx == 0
            && !matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_))
            && needed_stack_offs.is_some_and(|needed| !needed.contains(&ov.off))
        {
            keep_ov[oi] = false;
            changed = true;
            continue;
        }
        let sb = lookup_override_abs_fast(dest_ovs, dest_ov_map.as_ref(), ov.region_idx, ov.off);
        if prove_abs_byte_embed_subsumes(edge_dag, edge_ctx, ov.val, &node_map, sb).is_err() {
            keep_ov[oi] = false;
            changed = true;
        }
    }

    let dropped_live_assump = keep_assump.iter().any(|&k| !k);

    // If registers/flags/overrides are being dropped, also drop any surviving assumptions
    // whose local variables (`>= num_func_vars`) are now completely disconnected from the
    // surviving state so subsequent visits hit Pass 1 instead of choking on dead assumptions.
    if let Some(nfv) = prune_dead_assump_func_vars {
        if slot.num_vars > nfv && keep_assump.iter().any(|&k| k) {
            let mut surv_core = slot.entry_core;
            for i in 0..128 {
                if drop_reg[i] {
                    surv_core.regs[i] = AbsByte::Secret;
                }
            }
            if drop_flag[0] {
                surv_core.flags.cf = AbsFlag::Secret;
            }
            if drop_flag[1] {
                surv_core.flags.pf = AbsFlag::Secret;
            }
            if drop_flag[2] {
                surv_core.flags.af = AbsFlag::Secret;
            }
            if drop_flag[3] {
                surv_core.flags.zf = AbsFlag::Secret;
            }
            if drop_flag[4] {
                surv_core.flags.sf = AbsFlag::Secret;
            }
            if drop_flag[5] {
                surv_core.flags.of = AbsFlag::Secret;
            }
            if drop_flag[7] {
                surv_core.flags.if_flag = AbsFlag::Secret;
            }
            let surv_ovs: Vec<TrackedMemByte> = slot
                .entry_overrides
                .iter()
                .enumerate()
                .filter_map(|(oi, ov)| keep_ov[oi].then_some(*ov))
                .collect();
            let live_mask = prune_dead_assumptions_mask_with_pub_ranges(
                nfv,
                &slot.entry_nodes,
                slot.num_vars,
                &surv_core,
                &surv_ovs,
                &slot.entry_pub_ranges,
                &slot.assumptions,
            );
            for (k, &live) in live_mask.iter().enumerate() {
                if keep_assump[k] && !live {
                    keep_assump[k] = false;
                    changed = true;
                }
            }
        }
    }

    if !changed || drop_reg[32..40].iter().any(|&d| d) {
        return WidenPlanOutcome::Blocked;
    }
    for r in 0..16usize {
        let mp = must_pub_bytes[r];
        if mp == 0 || extra_drop_regs[r] {
            continue;
        }
        for b in 0..8usize {
            let k = r * 8 + b;
            if (mp & (1u8 << b)) != 0
                && drop_reg[k]
                && !matches!(slot.entry_core.regs[k], AbsByte::Secret)
            {
                return WidenPlanOutcome::Blocked;
            }
        }
    }
    // Preserve public return values (`RAX` / `RDX`) AND any public GPR feeding into a `Ret`
    // epilogue block (e.g. `add %r10, %rax; pop ...; ret` in `copy_slice_segment`) so widening
    // never poisons a public return expression into `AbsByte::Secret`!
    let target_is_ret_block = matches!(
        slot.final_block.as_ref().map(|b| &b.base.term),
        Some(OwnedTermCert::Ret(_))
    );
    if target_is_ret_block || is_jmp_to_ret {
        for r in 0..16usize {
            if extra_drop_regs[r] {
                continue;
            }
            let base = r * 8;
            if drop_reg[base..base + 8].iter().any(|&d| d) {
                let dst_pub =
                    (base..base + 8).all(|k| !matches!(slot.entry_core.regs[k], AbsByte::Secret));
                let src_pub =
                    (base..base + 8).all(|k| !matches!(dest_core.regs[k], AbsByte::Secret));
                let low_byte_pub = r == 0
                    && drop_reg[0]
                    && !matches!(slot.entry_core.regs[0], AbsByte::Secret)
                    && !matches!(dest_core.regs[0], AbsByte::Secret);
                if (dst_pub && src_pub) || low_byte_pub {
                    return WidenPlanOutcome::Blocked;
                }
            }
        }
    }
    // Preserve upper-bound assumptions (`Ule`/`Ult`) on live symbolic `RAX`/`RDX` return values
    // entering a `Ret` block, a 1-hop `Jmp -> Ret` return trampoline, OR a non-loop pre-epilogue
    // `Option<usize>` `Some(n)` merge point (`RAX == Const(1)` on both arms, e.g.
    // `tls_handle_slot @ 0x140030c8f`), so joining a wider return path never drops the bound to `∞`.
    let is_some_opt_usize_pre_epilogue = !slot.is_loop_header
        && slot.loop_scope.is_none()
        && !extra_drop_regs[0]
        && !extra_drop_regs[2]
        && slot.entry_core.regs[0] == AbsByte::Const(1)
        && (1..8).all(|k| slot.entry_core.regs[k] == AbsByte::Const(0))
        && dest_core.regs[0] == AbsByte::Const(1)
        && (1..8).all(|k| dest_core.regs[k] == AbsByte::Const(0));
    if target_is_ret_block || is_jmp_to_ret || is_some_opt_usize_pre_epilogue {
        let mut ret_val_nodes: [Option<u16>; 2] = [None, None];
        for (slot_i, r) in [0usize, 2usize].into_iter().enumerate() {
            if extra_drop_regs[r] {
                continue;
            }
            let base = r * 8;
            if drop_reg[base..base + 8].iter().any(|&d| d) {
                continue;
            }
            if let AbsByte::PubExpr {
                node: n0,
                byte_idx: 0,
            } = slot.entry_core.regs[base]
            {
                if (1..8).all(|k| {
                    slot.entry_core.regs[base + k]
                        == AbsByte::PubExpr {
                            node: n0,
                            byte_idx: k as u8,
                        }
                }) && !matches!(slot.entry_nodes.get(n0 as usize), Some(SymNode::Const(_)))
                {
                    ret_val_nodes[slot_i] = Some(n0);
                }
            }
        }
        if ret_val_nodes.iter().any(|o| o.is_some()) {
            for (k, &a) in slot.assumptions.iter().enumerate() {
                if !keep_assump[k] {
                    if let Constraint::Ule { a: lhs, .. } | Constraint::Ult { a: lhs, .. } = a {
                        if ret_val_nodes.contains(&Some(lhs)) {
                            return WidenPlanOutcome::Blocked;
                        }
                    }
                }
            }
        }
    }
    // Outside loops, preserve bounded `Option<usize>` payloads held in a callee-saved GPR (e.g.
    // `(rdi, rsi)` across epilogue zeroize calls in `https_tls13_exchange_once @ 0x140012f40`):
    // if `slot` has a symbolic `Option` tag (`[PubExpr(n_tag, 0), 0..0]`) matched against `Const(0)`
    // (`None`) on `dest` AND another GPR's `Ule(n_val, _)` bound is being dropped (`!keep_assump`),
    // keep the `Some`/primary and `None` epilogue paths separate so `n_val <= max` survives to `Ret`.
    if !slot.is_loop_header && slot.loop_scope.is_none() {
        let is_zero_reg = |regs: &[AbsByte; 128], r: usize| -> bool {
            let b = r * 8;
            (0..8).all(|k| regs[b + k] == AbsByte::Const(0))
        };
        let is_nonconst_or_one_tag = |regs: &[AbsByte; 128], nodes: &[SymNode], r: usize| -> bool {
            let b = r * 8;
            match regs[b] {
                AbsByte::Const(1) => (1..8).all(|k| regs[b + k] == AbsByte::Const(0)),
                AbsByte::PubExpr {
                    node: n,
                    byte_idx: 0,
                } if !matches!(nodes.get(n as usize), Some(SymNode::Const(_))) => {
                    (1..8).all(|k| regs[b + k] == AbsByte::Const(0))
                        || (1..8).all(|k| {
                            regs[b + k]
                                == AbsByte::PubExpr {
                                    node: n,
                                    byte_idx: k as u8,
                                }
                        })
                }
                _ => false,
            }
        };
        let slot_tag_vs_dest_zero = (0..16usize).any(|r| {
            r != 4
                && !extra_drop_regs[r]
                && is_nonconst_or_one_tag(&slot.entry_core.regs, &slot.entry_nodes, r)
                && is_zero_reg(&dest_core.regs, r)
        });
        if slot_tag_vs_dest_zero {
            for r in 0..16usize {
                if r == 4 || extra_drop_regs[r] {
                    continue;
                }
                let b = r * 8;
                if let AbsByte::PubExpr {
                    node: n0,
                    byte_idx: 0,
                } = slot.entry_core.regs[b]
                {
                    if (1..8).all(|k| {
                        slot.entry_core.regs[b + k]
                            == AbsByte::PubExpr {
                                node: n0,
                                byte_idx: k as u8,
                            }
                    }) && !matches!(slot.entry_nodes.get(n0 as usize), Some(SymNode::Const(_)))
                        && slot.assumptions.iter().enumerate().any(|(k, &a)| {
                            !keep_assump[k]
                                && matches!(
                                    a,
                                    Constraint::Ule { a: lhs, .. } | Constraint::Ult { a: lhs, .. }
                                        if lhs == n0
                                )
                        })
                    {
                        return WidenPlanOutcome::Blocked;
                    }
                }
            }
        }
        let dest_tag_vs_slot_zero = (0..16usize).any(|r| {
            r != 4
                && !extra_drop_regs[r]
                && is_zero_reg(&slot.entry_core.regs, r)
                && is_nonconst_or_one_tag(&dest_core.regs, &edge_dag.nodes, r)
        });
        if dest_tag_vs_slot_zero {
            for r in 0..16usize {
                if r == 4 || extra_drop_regs[r] {
                    continue;
                }
                let b = r * 8;
                if let AbsByte::PubExpr {
                    node: n0,
                    byte_idx: 0,
                } = dest_core.regs[b]
                {
                    if (1..8).all(|k| {
                        dest_core.regs[b + k]
                            == AbsByte::PubExpr {
                                node: n0,
                                byte_idx: k as u8,
                            }
                    }) && !matches!(edge_dag.nodes.get(n0 as usize), Some(SymNode::Const(_)))
                        && edge_ctx.tight_const_max_of(edge_dag, n0).is_some()
                    {
                        return WidenPlanOutcome::Blocked;
                    }
                }
            }
        }
    }
    // Preserve callee-saved public registers (`rbx, rbp, rsi, rdi, r12..r15`) outside loop bodies
    // when joining a constant-specialized fast path (e.g. `rsi == 0 => rbx == Const(8)`) with a
    // general symbolic path (`rbx == AddrVal(rsi, +8)`), so widening doesn't destroy a live length.
    // Inside a loop body (`loop_scope.is_some()`), allow normal widening so multi-arm option loops
    // (e.g. `parse_dhcp_reply`) join cleanly without exponential arm splitting.
    if slot.loop_scope.is_none() {
        for r in [3usize, 5, 6, 7, 12, 13, 14, 15] {
            if extra_drop_regs[r] {
                continue;
            }
            let base = r * 8;
            if drop_reg[base..base + 8].iter().any(|&d| d) {
                let dst_all_const =
                    (base..base + 8).all(|k| matches!(slot.entry_core.regs[k], AbsByte::Const(_)));
                let src_all_const =
                    (base..base + 8).all(|k| matches!(dest_core.regs[k], AbsByte::Const(_)));
                let dst_all_pub = (base..base + 8).all(|k| {
                    matches!(
                        slot.entry_core.regs[k],
                        AbsByte::Const(_) | AbsByte::PubExpr { .. }
                    )
                });
                let src_all_pub = (base..base + 8).all(|k| {
                    matches!(
                        dest_core.regs[k],
                        AbsByte::Const(_) | AbsByte::PubExpr { .. }
                    )
                });
                if dst_all_pub && src_all_pub && (dst_all_const != src_all_const) {
                    return WidenPlanOutcome::Blocked;
                }
            }
        }
    }
    // Preserve `Option<usize>` boolean-tag-in-GPR (`Const(0)` vs `Const(1)`) paired with a
    // correlated bounded or small-constant payload on the `Some` side (either in a local stack
    // qword `region_idx == 0` or another GPR) on non-loop-header blocks — e.g. `bg_reply` in
    // `(bl, 0xc8(%rsp))` across `rotate_tls_ephemeral_if_needed` in `http_plain_exchange` — so
    // merging `None` and `Some(n <= 1514)` never drops `n <= 1514` before `test $1, %bl`.
    if !slot.is_loop_header {
        let reg_bool_tag = |regs: &[AbsByte; 128], r: usize| -> Option<bool> {
            let base = r * 8;
            match regs[base] {
                AbsByte::Const(0) => {
                    if (1..8).all(|k| matches!(regs[base + k], AbsByte::Const(0) | AbsByte::Secret))
                    {
                        Some(false)
                    } else {
                        None
                    }
                }
                AbsByte::Const(1) => {
                    if (1..8).all(|k| matches!(regs[base + k], AbsByte::Const(0) | AbsByte::Secret))
                    {
                        Some(true)
                    } else {
                        None
                    }
                }
                AbsByte::PubExpr { byte_idx: 0, .. } => {
                    if (1..8).all(|k| regs[base + k] == AbsByte::Const(0)) {
                        Some(true)
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        let reg_small_const = |regs: &[AbsByte; 128], r: usize| -> Option<u64> {
            let b = r * 8;
            let mut v = 0u64;
            for k in 0..8 {
                match regs[b + k] {
                    AbsByte::Const(c) => v |= (c as u64) << (8 * k),
                    _ => return None,
                }
            }
            if (2..=65536).contains(&v) {
                Some(v)
            } else {
                None
            }
        };
        let mut has_slot_some_tag = false;
        let mut has_dest_some_tag = false;
        for r in 0..16usize {
            if r == 4 || extra_drop_regs[r] || !drop_reg[r * 8] {
                continue;
            }
            match (
                reg_bool_tag(&slot.entry_core.regs, r),
                reg_bool_tag(&dest_core.regs, r),
            ) {
                (Some(true), Some(false)) => has_slot_some_tag = true,
                (Some(false), Some(true)) => has_dest_some_tag = true,
                _ => {}
            }
        }
        if has_slot_some_tag {
            let slot_node_has_ub = |n: u16| -> bool {
                slot.assumptions.iter().any(|c| match *c {
                    Constraint::Ule { a, .. } | Constraint::Ult { a, .. } => a == n,
                    _ => false,
                })
            };
            // Check dropped stack qwords (`region_idx == 0`) carrying a bounded `PubExpr` or
            // small non-zero `Const(1..=65536)` that is `Secret` on the `None` side.
            for (oi, ov) in slot.entry_overrides.iter().enumerate() {
                if keep_ov[oi] || ov.region_idx != 0 {
                    continue;
                }
                let qoff = ov.off;
                let mut is_bounded_payload = false;
                if let AbsByte::PubExpr {
                    node: n0,
                    byte_idx: 0,
                } = ov.val
                {
                    if (1..8u32).all(|k| {
                        lookup_override_abs_exec(
                            &slot.entry_overrides,
                            slot.entry_overrides.len(),
                            0,
                            qoff.saturating_add(k),
                        ) == AbsByte::PubExpr {
                            node: n0,
                            byte_idx: k as u8,
                        }
                    }) && slot_node_has_ub(n0)
                    {
                        is_bounded_payload = true;
                    }
                } else if matches!(ov.val, AbsByte::Const(_)) && qoff % 8 == 0 {
                    let mut val = 0u64;
                    let mut all_const = true;
                    for k in 0..8u32 {
                        match lookup_override_abs_exec(
                            &slot.entry_overrides,
                            slot.entry_overrides.len(),
                            0,
                            qoff.saturating_add(k),
                        ) {
                            AbsByte::Const(b) => val |= (b as u64) << (8 * (k as usize)),
                            _ => {
                                all_const = false;
                                break;
                            }
                        }
                    }
                    if all_const
                        && val >= 1
                        && val <= 65536
                        && (0..8u32).all(|k| {
                            lookup_override_abs_exec(
                                dest_ovs,
                                dest_ovs.len(),
                                0,
                                qoff.saturating_add(k),
                            ) == AbsByte::Secret
                        })
                    {
                        is_bounded_payload = true;
                    }
                }
                if is_bounded_payload {
                    return WidenPlanOutcome::Blocked;
                }
            }
            // Check dropped non-killed GPR holding a bounded `PubExpr` or small constant
            // `Const(2..=65536)` (e.g. `rdx = 54` from `write_tcp_ipv4_frame(&empty)` in
            // `tls_handle_slot @ 0x140030c8f`).
            for r2 in 0..16usize {
                if r2 == 4 || extra_drop_regs[r2] {
                    continue;
                }
                let b2 = r2 * 8;
                if !drop_reg[b2..b2 + 8].iter().any(|&d| d) {
                    continue;
                }
                if let AbsByte::PubExpr {
                    node: n0,
                    byte_idx: 0,
                } = slot.entry_core.regs[b2]
                {
                    if (1..8).all(|k| {
                        slot.entry_core.regs[b2 + k]
                            == AbsByte::PubExpr {
                                node: n0,
                                byte_idx: k as u8,
                            }
                    }) && slot_node_has_ub(n0)
                    {
                        return WidenPlanOutcome::Blocked;
                    }
                } else if reg_small_const(&slot.entry_core.regs, r2).is_some() {
                    return WidenPlanOutcome::Blocked;
                }
            }
        }
        if has_dest_some_tag {
            let dest_node_has_ub = |n: u16| -> bool { edge_ctx.has_direct_upper_bound(n) };
            for ov in dest_ovs {
                if ov.region_idx != 0 {
                    continue;
                }
                let qoff = ov.off;
                let mut is_bounded_payload = false;
                if let AbsByte::PubExpr {
                    node: n0,
                    byte_idx: 0,
                } = ov.val
                {
                    if (1..8u32).all(|k| {
                        lookup_override_abs_exec(
                            dest_ovs,
                            dest_ovs.len(),
                            0,
                            qoff.saturating_add(k),
                        ) == AbsByte::PubExpr {
                            node: n0,
                            byte_idx: k as u8,
                        }
                    }) && dest_node_has_ub(n0)
                        && (0..8u32).any(|k| {
                            lookup_override_abs_exec(
                                &slot.entry_overrides,
                                slot.entry_overrides.len(),
                                0,
                                qoff.saturating_add(k),
                            ) == AbsByte::Secret
                        })
                    {
                        is_bounded_payload = true;
                    }
                } else if matches!(ov.val, AbsByte::Const(_)) && qoff % 8 == 0 {
                    let mut val = 0u64;
                    let mut all_const = true;
                    for k in 0..8u32 {
                        match lookup_override_abs_exec(
                            dest_ovs,
                            dest_ovs.len(),
                            0,
                            qoff.saturating_add(k),
                        ) {
                            AbsByte::Const(b) => val |= (b as u64) << (8 * (k as usize)),
                            _ => {
                                all_const = false;
                                break;
                            }
                        }
                    }
                    if all_const
                        && val >= 1
                        && val <= 65536
                        && (0..8u32).all(|k| {
                            lookup_override_abs_exec(
                                &slot.entry_overrides,
                                slot.entry_overrides.len(),
                                0,
                                qoff.saturating_add(k),
                            ) == AbsByte::Secret
                        })
                    {
                        is_bounded_payload = true;
                    }
                }
                if is_bounded_payload {
                    return WidenPlanOutcome::Blocked;
                }
            }
            for r2 in 0..16usize {
                if r2 == 4 || extra_drop_regs[r2] {
                    continue;
                }
                let b2 = r2 * 8;
                if let AbsByte::PubExpr {
                    node: n0,
                    byte_idx: 0,
                } = dest_core.regs[b2]
                {
                    if (1..8).all(|k| {
                        dest_core.regs[b2 + k]
                            == AbsByte::PubExpr {
                                node: n0,
                                byte_idx: k as u8,
                            }
                    }) && dest_node_has_ub(n0)
                        && (0..8).any(|k| {
                            matches!(
                                slot.entry_core.regs[b2 + k],
                                AbsByte::Secret | AbsByte::Const(_)
                            )
                        })
                    {
                        return WidenPlanOutcome::Blocked;
                    }
                } else if reg_small_const(&dest_core.regs, r2).is_some()
                    && (0..8).any(|k| slot.entry_core.regs[b2 + k] != dest_core.regs[b2 + k])
                {
                    return WidenPlanOutcome::Blocked;
                }
            }
        }
        // Outside loops, if both arms carry `RAX == Const(1)` (a `Some(n)` `Option<usize>`
        // return tag) and `RDX` is public on both sides (e.g. `Const(54)` vs `PubExpr <= 1514`
        // at a shared pre-epilogue stats block like `tls_handle_slot @ 0x140030c8f`), do not
        // widen `RDX` to `Secret`.
        if slot.loop_scope.is_none()
            && !extra_drop_regs[0]
            && !extra_drop_regs[2]
            && reg_bool_tag(&slot.entry_core.regs, 0) == Some(true)
            && reg_bool_tag(&dest_core.regs, 0) == Some(true)
            && drop_reg[16..24].iter().any(|&d| d)
            && (16..24).all(|k| !matches!(slot.entry_core.regs[k], AbsByte::Secret))
            && (16..24).all(|k| !matches!(dest_core.regs[k], AbsByte::Secret))
        {
            return WidenPlanOutcome::Blocked;
        }
        // Also preserve stack-sret `Option<usize>` `(tag @ off, bounded payload @ off+8)`
        // (e.g. `TcpConn::handle_segment` writing `(0/1, n <= 1460)` to `0xa8(%rsp)`) so
        // the `Some` and `None` exits of a 2-exit sret callee never merge back together before
        // the caller loads the tag and payload!
        let stack_qword_bool = |ovs: &[TrackedMemByte], off: u32| -> Option<bool> {
            let tag = match lookup_override_abs_exec(ovs, ovs.len(), 0, off) {
                AbsByte::Const(0) => false,
                AbsByte::Const(1) => true,
                _ => return None,
            };
            if (1..8u32).all(|k| {
                lookup_override_abs_exec(ovs, ovs.len(), 0, off.saturating_add(k))
                    == AbsByte::Const(0)
            }) {
                Some(tag)
            } else {
                None
            }
        };
        for (oi, ov) in slot.entry_overrides.iter().enumerate() {
            if keep_ov[oi] || ov.region_idx != 0 || ov.off % 8 != 0 {
                continue;
            }
            match (
                stack_qword_bool(&slot.entry_overrides, ov.off),
                stack_qword_bool(dest_ovs, ov.off),
            ) {
                (Some(true), Some(false)) => {
                    for delta in (8u32..=120).step_by(8) {
                        let poff = ov.off.saturating_add(delta);
                        if let AbsByte::PubExpr {
                            node: n0,
                            byte_idx: 0,
                        } = lookup_override_abs_exec(
                            &slot.entry_overrides,
                            slot.entry_overrides.len(),
                            0,
                            poff,
                        ) {
                            if slot.assumptions.iter().any(|c| match *c {
                                Constraint::Ule { a, .. } | Constraint::Ult { a, .. } => a == n0,
                                _ => false,
                            }) {
                                return WidenPlanOutcome::Blocked;
                            }
                        }
                    }
                }
                (Some(false), Some(true)) => {
                    for delta in (8u32..=120).step_by(8) {
                        let poff = ov.off.saturating_add(delta);
                        if let AbsByte::PubExpr {
                            node: n0,
                            byte_idx: 0,
                        } = lookup_override_abs_exec(dest_ovs, dest_ovs.len(), 0, poff)
                        {
                            if edge_ctx.has_direct_upper_bound(n0) {
                                return WidenPlanOutcome::Blocked;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    // Also preserve Win64 sret niche/pointer qword at `(r_idx, 0..8)` AND local stack slots
    // read directly by a `Ret` epilogue block (e.g. `mov 0x20(%rsp), %rax; ...; ret` in
    // `extract_etag`) so 2-exit `Option<...>` parsers keep `Some` and `None` separate!
    if target_is_ret_block {
        for (oi, ov) in slot.entry_overrides.iter().enumerate() {
            if !keep_ov[oi] && (ov.region_idx as usize) >= 3 && ov.off < 8 {
                let dst_q_pub = (0..8u32).all(|k| {
                    !matches!(
                        lookup_override_abs_exec(
                            &slot.entry_overrides,
                            slot.entry_overrides.len(),
                            ov.region_idx,
                            k,
                        ),
                        AbsByte::Secret
                    )
                });
                let src_q_pub = (0..8u32).all(|k| {
                    !matches!(
                        lookup_override_abs_exec(dest_ovs, dest_ovs.len(), ov.region_idx, k),
                        AbsByte::Secret
                    )
                });
                if dst_q_pub && src_q_pub {
                    return WidenPlanOutcome::Blocked;
                }
            }
        }
        if let Some(fb) = slot.final_block.as_ref().map(|b| &b.base) {
            if fb
                .inst_hints
                .iter()
                .any(|hint| hint.mem_dst.is_some_and(|mc| mc.region_idx >= 3))
            {
                for r in 0..16usize {
                    if r == (REG_RSP as usize) {
                        continue;
                    }
                    let base = r * 8;
                    if (0..8).any(|k| drop_reg[base + k])
                        && (0..8).all(|k| {
                            !matches!(slot.entry_core.regs[base + k], AbsByte::Secret)
                                && !matches!(dest_core.regs[base + k], AbsByte::Secret)
                        })
                    {
                        return WidenPlanOutcome::Blocked;
                    }
                }
            }
            for hint in &fb.inst_hints {
                if let Some(mc) = hint.mem_src {
                    if mc.region_idx == 0 {
                        if let Some(base_off) = mc.const_off {
                            let drops_slot =
                                slot.entry_overrides.iter().enumerate().any(|(oi, ov)| {
                                    !keep_ov[oi]
                                        && ov.region_idx == 0
                                        && ov.off >= base_off
                                        && ov.off < base_off.saturating_add(8)
                                });
                            if drops_slot {
                                let dst_q_pub = (0..8u32).all(|k| {
                                    !matches!(
                                        lookup_override_abs_exec(
                                            &slot.entry_overrides,
                                            slot.entry_overrides.len(),
                                            0,
                                            base_off.saturating_add(k),
                                        ),
                                        AbsByte::Secret
                                    )
                                });
                                let src_q_pub = (0..8u32).all(|k| {
                                    !matches!(
                                        lookup_override_abs_exec(
                                            dest_ovs,
                                            dest_ovs.len(),
                                            0,
                                            base_off.saturating_add(k),
                                        ),
                                        AbsByte::Secret
                                    )
                                });
                                if dst_q_pub && src_q_pub {
                                    return WidenPlanOutcome::Blocked;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // Preserve public `StackFrame` bytes bound into a callee's `StackArgRo` (`cr == 2`) at a
    // tail-merged call block (e.g. `write_tcp_ipv4_frame` in `TcpConn::handle_segment`) so
    // non-loop diamond widening does not drop public stack arguments to `AbsByte::Secret`.
    if let Some(fb) = slot.final_block.as_ref().map(|b| &b.base)
        && let OwnedTermCert::Call(ref cc) = fb.term
        && let Some(arg_bind) = cc.region_binds.get(2)
        && arg_bind.caller_region_idx == 0
        && let Some(arg_base) = arg_bind.const_sub_off
    {
        let arg_lo = arg_base.saturating_add(0x20);
        let arg_end = arg_base.saturating_add(0x80);
        let drops_pub_stack_arg = slot.entry_overrides.iter().enumerate().any(|(oi, ov)| {
            !keep_ov[oi]
                && ov.region_idx == 0
                && ov.off >= arg_lo
                && ov.off < arg_end
                && !matches!(ov.val, AbsByte::Secret)
                && !matches!(
                    lookup_override_abs_exec(dest_ovs, dest_ovs.len(), 0, ov.off),
                    AbsByte::Secret
                )
        });
        if drops_pub_stack_arg {
            return WidenPlanOutcome::Blocked;
        }
    }

    // Build drop signature and reject immediately if a subset of these drops already failed
    // on `slot` at top level.
    let mut drop_reg_lo = 0u64;
    let mut drop_reg_hi = 0u64;
    for i in 0..64usize {
        if drop_reg[i] && !matches!(slot.entry_core.regs[i], AbsByte::Secret) {
            drop_reg_lo |= 1u64 << i;
        }
    }
    for i in 64..128usize {
        if drop_reg[i] && !matches!(slot.entry_core.regs[i], AbsByte::Secret) {
            drop_reg_hi |= 1u64 << (i - 64);
        }
    }
    let mut drop_flag_mask = 0u8;
    for (fi, &df) in drop_flag.iter().enumerate() {
        if df {
            drop_flag_mask |= 1u8 << fi;
        }
    }
    let dropped_assumps: Vec<u16> = keep_assump
        .iter()
        .enumerate()
        .filter_map(|(k, &keep)| (!keep).then_some(k as u16))
        .collect();
    let mut dropped_ovs: Vec<(u8, u32)> = slot
        .entry_overrides
        .iter()
        .enumerate()
        .filter_map(|(oi, ov)| (!keep_ov[oi]).then_some((ov.region_idx, ov.off)))
        .collect();
    dropped_ovs.sort_unstable();
    dropped_ovs.dedup();
    let sig = FailedWidenSig {
        drop_reg_lo,
        drop_reg_hi,
        drop_flag: drop_flag_mask,
        dropped_assumps,
        dropped_ovs,
    };
    if slot
        .failed_widens
        .iter()
        .any(|prev| prev.is_subset_of(&sig))
    {
        return WidenPlanOutcome::SkippedFailed;
    }

    WidenPlanOutcome::Ready(WidenSlotPlan {
        keep_assump,
        drop_reg,
        drop_flag,
        keep_ov,
        sig,
        dropped_live_assump,
    })
}

fn block_term_has_edge_to(term: &OwnedTermCert, target: usize) -> bool {
    match term {
        OwnedTermCert::Jmp(ec) => (ec.target_block as usize) == target,
        OwnedTermCert::Jcc {
            taken_edge,
            not_taken_edge,
            ..
        } => {
            taken_edge
                .as_ref()
                .is_some_and(|e| (e.target_block as usize) == target)
                || not_taken_edge
                    .as_ref()
                    .is_some_and(|e| (e.target_block as usize) == target)
        }
        OwnedTermCert::Rep(rc) => {
            rc.done_edge
                .as_ref()
                .is_some_and(|e| (e.target_block as usize) == target)
                || rc
                    .loop_edge
                    .as_ref()
                    .is_some_and(|e| (e.target_block as usize) == target)
        }
        OwnedTermCert::Call(cc) => {
            (cc.ret_edge.target_block as usize) == target
                || cc
                    .alt_ret
                    .as_ref()
                    .is_some_and(|ar| (ar.ret_edge.target_block as usize) == target)
        }
        OwnedTermCert::Hlt(hc) => {
            (hc.stay_edge.target_block as usize) == target
                || hc
                    .irq
                    .as_ref()
                    .is_some_and(|ic| (ic.resume_edge.target_block as usize) == target)
        }
        OwnedTermCert::Fallthrough { edge, .. } => (edge.target_block as usize) == target,
        OwnedTermCert::Ret(_) | OwnedTermCert::Iretq(_) | OwnedTermCert::Ud2Unreachable(_) => false,
    }
}

pub fn apply_widen_slot_plan(
    slots: &mut [BlockSlot],
    c_idx: usize,
    plan: WidenSlotPlan,
) -> FailedWidenSig {
    let WidenSlotPlan {
        keep_assump,
        drop_reg,
        drop_flag,
        keep_ov,
        sig,
        dropped_live_assump: _,
    } = plan;
    // Apply widening to `slots[c_idx]`!
    let mut new_assumps = Vec::new();
    for (k, c) in slots[c_idx].assumptions.iter().copied().enumerate() {
        if keep_assump[k] {
            new_assumps.push(c);
        }
    }
    slots[c_idx].assumptions = new_assumps;

    for i in 0..128 {
        if drop_reg[i] {
            slots[c_idx].entry_core.regs[i] = AbsByte::Secret;
        }
    }
    if drop_flag[0] {
        slots[c_idx].entry_core.flags.cf = AbsFlag::Secret;
    }
    if drop_flag[1] {
        slots[c_idx].entry_core.flags.pf = AbsFlag::Secret;
    }
    if drop_flag[2] {
        slots[c_idx].entry_core.flags.af = AbsFlag::Secret;
    }
    if drop_flag[3] {
        slots[c_idx].entry_core.flags.zf = AbsFlag::Secret;
    }
    if drop_flag[4] {
        slots[c_idx].entry_core.flags.sf = AbsFlag::Secret;
    }
    if drop_flag[5] {
        slots[c_idx].entry_core.flags.of = AbsFlag::Secret;
    }
    if drop_flag[7] {
        slots[c_idx].entry_core.flags.if_flag = AbsFlag::Secret;
    }

    let mut new_ovs = Vec::new();
    for (oi, ov) in slots[c_idx].entry_overrides.iter().copied().enumerate() {
        if keep_ov[oi] {
            new_ovs.push(ov);
        }
    }
    slots[c_idx].entry_overrides = new_ovs;
    slots[c_idx].widen_count += 1;
    slots[c_idx].failed_widens.clear();
    slots[c_idx].widen_patches.push(DiamondPatch {
        keep_assump: keep_assump.clone(),
        drop_reg,
        drop_flag,
        keep_ov: keep_ov.clone(),
        keep_pr: vec![true; slots[c_idx].entry_pub_ranges.len()],
    });

    // Patch only existing `OwnedEdgeCert`s across `slots` that actually target `c_idx`,
    // avoiding `Rc::make_mut` clones on unaffected blocks!
    let patch_edge = |ec: &mut OwnedEdgeCert| {
        if (ec.target_block as usize) != c_idx {
            return;
        }
        let mut na = Vec::new();
        for (k, &st) in ec.assumption_proofs.iter().enumerate() {
            if keep_assump[k] {
                na.push(st);
            }
        }
        ec.assumption_proofs = na;
        for i in 0..128 {
            if drop_reg[i] {
                ec.reg_eq_steps[i] = None;
            }
        }
        for fi in 0..8 {
            if drop_flag[fi] {
                ec.flag_eq_steps[fi] = None;
            }
        }
        let mut no = Vec::new();
        for (oi, &st) in ec.ov_eq_steps.iter().enumerate() {
            if keep_ov[oi] {
                no.push(st);
            }
        }
        ec.ov_eq_steps = no;
    };

    for s in slots.iter_mut() {
        let needs_patch = s
            .final_block
            .as_ref()
            .is_some_and(|fb| block_term_has_edge_to(&fb.base.term, c_idx));
        if !needs_patch {
            continue;
        }
        if let Some(ref mut cb) = s.final_block {
            let fb = std::rc::Rc::make_mut(&mut cb.base);
            match fb.term {
                OwnedTermCert::Jmp(ref mut ec) => patch_edge(ec),
                OwnedTermCert::Jcc {
                    ref mut taken_edge,
                    ref mut not_taken_edge,
                    ..
                } => {
                    if let Some(te) = taken_edge {
                        patch_edge(te);
                    }
                    if let Some(fe) = not_taken_edge {
                        patch_edge(fe);
                    }
                }
                OwnedTermCert::Rep(ref mut rc) => {
                    if let Some(ref mut de) = rc.done_edge {
                        patch_edge(de);
                    }
                    if let Some(ref mut le) = rc.loop_edge {
                        patch_edge(le);
                    }
                }
                OwnedTermCert::Call(ref mut cc) => {
                    patch_edge(&mut cc.ret_edge);
                    if let Some(ref mut ar) = cc.alt_ret {
                        patch_edge(&mut ar.ret_edge);
                    }
                }
                OwnedTermCert::Hlt(ref mut hc) => {
                    patch_edge(&mut hc.stay_edge);
                    if let Some(ref mut ic) = hc.irq {
                        patch_edge(&mut ic.resume_edge);
                    }
                }
                OwnedTermCert::Fallthrough { ref mut edge, .. } => patch_edge(edge),
                OwnedTermCert::Ret(_)
                | OwnedTermCert::Iretq(_)
                | OwnedTermCert::Ud2Unreachable(_) => {}
            }
        }
    }
    sig
}

pub fn apply_widen_secrecy_prs_patch(slots: &mut [BlockSlot], c_idx: usize, keep_pr: &[bool]) {
    if keep_pr.iter().all(|&k| k) {
        return;
    }
    let mut next_prs = Vec::with_capacity(slots[c_idx].entry_pub_ranges.len());
    for (i, &pr) in slots[c_idx].entry_pub_ranges.iter().enumerate() {
        if keep_pr.get(i).copied().unwrap_or(true) {
            next_prs.push(pr);
        }
    }
    slots[c_idx].entry_pub_ranges = next_prs;
    let patch = DiamondPatch {
        keep_assump: Vec::new(),
        drop_reg: [false; 128],
        drop_flag: [false; 8],
        keep_ov: Vec::new(),
        keep_pr: keep_pr.to_vec(),
    };
    slots[c_idx].widen_patches.push(patch.clone());
    for s in slots.iter_mut() {
        let Some(ref mut cb) = s.final_block else {
            continue;
        };
        if !block_term_has_edge_to(&cb.base.term, c_idx) {
            continue;
        }
        let fb_term = cb.base.term.clone();
        let Some(ref mut mb_rc) = cb.release else {
            continue;
        };
        let mb = std::rc::Rc::make_mut(mb_rc);
        match fb_term {
            OwnedTermCert::Jmp(ref ec) if (ec.target_block as usize) == c_idx => {
                apply_diamond_patch_secrecy_edges(&mut mb.edge_ranges, &patch);
            }
            OwnedTermCert::Jcc {
                ref taken_edge,
                ref not_taken_edge,
                ..
            } => {
                if taken_edge
                    .as_ref()
                    .is_some_and(|e| (e.target_block as usize) == c_idx)
                {
                    apply_diamond_patch_secrecy_edges(&mut mb.edge_ranges, &patch);
                }
                if not_taken_edge
                    .as_ref()
                    .is_some_and(|e| (e.target_block as usize) == c_idx)
                {
                    apply_diamond_patch_secrecy_edges(&mut mb.edge2_ranges, &patch);
                }
            }
            OwnedTermCert::Rep(ref rc) => {
                if rc
                    .done_edge
                    .as_ref()
                    .is_some_and(|e| (e.target_block as usize) == c_idx)
                {
                    apply_diamond_patch_secrecy_edges(&mut mb.edge_ranges, &patch);
                }
                if rc
                    .loop_edge
                    .as_ref()
                    .is_some_and(|e| (e.target_block as usize) == c_idx)
                {
                    apply_diamond_patch_secrecy_edges(&mut mb.edge2_ranges, &patch);
                }
            }
            OwnedTermCert::Call(ref cc) => {
                if let Some(ref mut m3_cc) = mb.call_cert {
                    if (cc.ret_edge.target_block as usize) == c_idx {
                        apply_diamond_patch_secrecy_edges(&mut m3_cc.ret_edge_ranges, &patch);
                    }
                    if let Some(ref ar) = cc.alt_ret {
                        if (ar.ret_edge.target_block as usize) == c_idx {
                            apply_diamond_patch_secrecy_edges(
                                &mut m3_cc.alt_ret_edge_ranges,
                                &patch,
                            );
                        }
                    }
                }
            }
            OwnedTermCert::Hlt(ref hc) => {
                if (hc.stay_edge.target_block as usize) == c_idx {
                    apply_diamond_patch_secrecy_edges(&mut mb.edge_ranges, &patch);
                }
                if let Some(ref ic) = hc.irq {
                    if (ic.resume_edge.target_block as usize) == c_idx {
                        apply_diamond_patch_secrecy_edges(&mut mb.edge2_ranges, &patch);
                    }
                }
            }
            OwnedTermCert::Fallthrough { ref edge, .. }
                if (edge.target_block as usize) == c_idx =>
            {
                apply_diamond_patch_secrecy_edges(&mut mb.edge_ranges, &patch);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments, dead_code)]
pub fn widen_slot_for_join_with_sig(
    slots: &mut [BlockSlot],
    c_idx: usize,
    id_subst: &[u16],
    edge_dag: &mut SymDag,
    edge_ctx: &mut ProofCtx,
    dest_core: &SymCoreState,
    dest_ovs: &[TrackedMemByte],
    drop_all_flag_eqs: bool,
    extra_drop_regs: &[bool; 16],
    drop_all_status_flags: bool,
    dead_stack_rsp_off: Option<u32>,
    must_pub_bytes: &[u8; 16],
) -> WidenJoinOutcome {
    match plan_widen_slot_for_join(
        &slots[c_idx],
        id_subst,
        edge_dag,
        edge_ctx,
        dest_core,
        dest_ovs,
        drop_all_flag_eqs,
        extra_drop_regs,
        drop_all_status_flags,
        dead_stack_rsp_off,
        must_pub_bytes,
    ) {
        WidenPlanOutcome::Ready(plan) => {
            WidenJoinOutcome::Widened(apply_widen_slot_plan(slots, c_idx, plan))
        }
        WidenPlanOutcome::SkippedFailed => WidenJoinOutcome::SkippedFailed,
        WidenPlanOutcome::Blocked => WidenJoinOutcome::Blocked,
    }
}

pub(super) fn infer_func_exit_state(
    func_nodes: &[SymNode],
    regions: &[MemRegionSpec],
    ret_sites: &[RetSite],
) -> (SymCoreState, Vec<TrackedMemByte>) {
    let fn_len = func_nodes.len();
    let normalize_to_fn = |rs: &RetSite, b: AbsByte| -> AbsByte {
        match b {
            AbsByte::Secret => AbsByte::Secret,
            AbsByte::Const(c) => AbsByte::Const(c),
            AbsByte::Param(p) => AbsByte::Param(p),
            AbsByte::CallerXmm(p) => AbsByte::CallerXmm(p),
            AbsByte::PubExpr { node, byte_idx } => {
                if (node as usize) < fn_len {
                    AbsByte::PubExpr { node, byte_idx }
                } else if let Some(gv) = rs.dag.eval_ground_u64(node) {
                    AbsByte::Const((gv >> (8 * (byte_idx as usize))) as u8)
                } else {
                    // Check if `rs.ctx.steps` equates `node` to a `< fn_len` node!
                    for st in &rs.ctx.steps {
                        if let Constraint::Eq { a, b: eb } = st.out {
                            if a == node && (eb as usize) < fn_len {
                                return AbsByte::PubExpr { node: eb, byte_idx };
                            }
                            if eb == node && (a as usize) < fn_len {
                                return AbsByte::PubExpr { node: a, byte_idx };
                            }
                        }
                    }
                    AbsByte::Secret
                }
            }
        }
    };

    let mut exit_regs = [AbsByte::Secret; 128];
    for i in 0..128 {
        let first = normalize_to_fn(&ret_sites[0], ret_sites[0].post_ret_regs[i]);
        if ret_sites[1..]
            .iter()
            .all(|rs| abs_byte_eq_exec(normalize_to_fn(rs, rs.post_ret_regs[i]), first))
        {
            exit_regs[i] = first;
        }
    }

    let norm_flag = |f: AbsFlag| -> AbsFlag {
        match f {
            AbsFlag::Const(b) => AbsFlag::Const(b),
            AbsFlag::Sym(n) if (n as usize) < fn_len => AbsFlag::Sym(n),
            _ => AbsFlag::Secret,
        }
    };
    let meet_flag = |pick: fn(&SymFlags) -> AbsFlag| -> AbsFlag {
        let f0 = norm_flag(pick(&ret_sites[0].post_ret_flags));
        if ret_sites[1..]
            .iter()
            .all(|rs| abs_flag_eq_exec(norm_flag(pick(&rs.post_ret_flags)), f0))
        {
            f0
        } else {
            AbsFlag::Secret
        }
    };
    let exit_flags = SymFlags {
        cf: meet_flag(|sf| sf.cf),
        pf: meet_flag(|sf| sf.pf),
        af: meet_flag(|sf| sf.af),
        zf: meet_flag(|sf| sf.zf),
        sf: meet_flag(|sf| sf.sf),
        of: meet_flag(|sf| sf.of),
        df: meet_flag(|sf| sf.df),
        if_flag: meet_flag(|sf| sf.if_flag),
    };

    // Preserve exit overrides on external writable buffers (`BufferRw`, e.g. `TrafficKeys::zeroize`!),
    // omitting dead local `StackFrame` overrides.
    let mut exit_ovs = Vec::new();
    for ov in &ret_sites[0].post_ret_ovs {
        if !matches!(regions[ov.region_idx as usize].kind, RegionKind::BufferRw) {
            continue;
        }
        let v0 = normalize_to_fn(&ret_sites[0], ov.val);
        if matches!(
            v0,
            AbsByte::Secret | AbsByte::Param(_) | AbsByte::CallerXmm(_)
        ) {
            continue;
        }
        let all_same = ret_sites[1..].iter().all(|rs| {
            let vb = lookup_override_abs_exec(
                &rs.post_ret_ovs,
                rs.post_ret_ovs.len(),
                ov.region_idx,
                ov.off,
            );
            abs_byte_eq_exec(normalize_to_fn(rs, vb), v0)
        });
        if all_same {
            exit_ovs.push(TrackedMemByte {
                region_idx: ov.region_idx,
                off: ov.off,
                val: v0,
            });
        }
    }

    (
        SymCoreState {
            regs: exit_regs,
            flags: exit_flags,
            rip: 0,
        },
        exit_ovs,
    )
}

pub(super) fn prove_prefix_byte_subsumes(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    exit_b: AbsByte,
    src_b: AbsByte,
) -> Result<Option<u16>, ()> {
    match exit_b {
        AbsByte::Secret => Ok(None),
        AbsByte::Param(p) => match src_b {
            AbsByte::Param(sp) if p == sp => Ok(None),
            _ => Err(()),
        },
        AbsByte::CallerXmm(p) => match src_b {
            AbsByte::CallerXmm(sp) if p == sp => Ok(None),
            _ => Err(()),
        },
        AbsByte::Const(c) => match src_b {
            AbsByte::Const(sc) if c == sc => Ok(None),
            AbsByte::PubExpr {
                node: sn,
                byte_idx: si,
            } => prove_pub_expr_byte_const_eq(dag, ctx, sn, si, c)
                .map(Some)
                .ok_or(()),
            _ => Err(()),
        },
        AbsByte::PubExpr {
            node: en,
            byte_idx: ei,
        } => match src_b {
            AbsByte::PubExpr {
                node: sn,
                byte_idx: si,
            } if ei == si => {
                if en == sn {
                    Ok(None)
                } else {
                    let eq = ctx.prove_eq(dag, en, sn).ok_or(())?;
                    Ok(Some(eq))
                }
            }
            AbsByte::Const(sc) => {
                if let Some(cv) = dag.const_of(en) {
                    if ((cv >> (8 * (ei as usize))) as u8) == sc {
                        return Ok(None);
                    }
                }
                if let Some(gv) = dag.eval_ground_u64(en) {
                    if ((gv >> (8 * (ei as usize))) as u8) == sc {
                        let cn = dag.const_u64(gv);
                        let eq = ctx.prove_eq(dag, en, cn).ok_or(())?;
                        return Ok(Some(eq));
                    }
                }
                Err(())
            }
            _ => Err(()),
        },
    }
}

pub(super) fn prove_prefix_flag_subsumes(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    exit_f: AbsFlag,
    src_f: AbsFlag,
) -> Result<Option<u16>, ()> {
    match exit_f {
        AbsFlag::Secret => Ok(None),
        AbsFlag::Const(b) => match src_f {
            AbsFlag::Const(sb) if b == sb => Ok(None),
            AbsFlag::Sym(sn) => Ok(Some(ctx.try_decide_flag(dag, sn, b).ok_or(())?)),
            _ => Err(()),
        },
        AbsFlag::Sym(en) => match src_f {
            AbsFlag::Sym(sn) if en == sn => Ok(None),
            _ => Err(()),
        },
    }
}
