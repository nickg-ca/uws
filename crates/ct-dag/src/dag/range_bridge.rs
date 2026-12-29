//! Generic DAG arithmetic proof helpers for symbolic range containment,
//! overflow proofs, and normalized unsigned comparisons.

use super::{ProofCtx, SymDag, width_mask};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlagPub, AbsWord, Constraint, ProofRule, SymNode, sym_node_eq,
};

pub fn build_pack_for_width(aw: AbsWord, w: Width) -> [AbsBytePub; 8] {
    let mut pb = [AbsBytePub::Const(0); 8];
    for (i, slot) in pb.iter_mut().enumerate().take(w.byte_len()) {
        *slot = match aw.bytes[i] {
            AbsByte::Const(c) => AbsBytePub::Const(c),
            AbsByte::PubExpr { node, byte_idx } => AbsBytePub::SymByte { node, byte_idx },
            AbsByte::Secret | AbsByte::Param(_) | AbsByte::CallerXmm(_) => AbsBytePub::Const(0),
        };
    }
    pb
}

pub fn node_fits_width(nodes: &[SymNode], w: Width, node: u16) -> bool {
    if matches!(w, Width::W64) {
        return true;
    }
    let mask = width_mask(w);
    match nodes.get(node as usize) {
        Some(&SymNode::Const(c)) => (c & mask) == c,
        Some(&SymNode::PackBytes {
            b2,
            b3,
            b4,
            b5,
            b6,
            b7,
            b1,
            ..
        }) => match w {
            Width::W8 => [b1, b2, b3, b4, b5, b6, b7]
                .into_iter()
                .all(|b| matches!(b, AbsBytePub::Const(0))),
            Width::W16 => [b2, b3, b4, b5, b6, b7]
                .into_iter()
                .all(|b| matches!(b, AbsBytePub::Const(0))),
            Width::W32 => [b4, b5, b6, b7]
                .into_iter()
                .all(|b| matches!(b, AbsBytePub::Const(0))),
            Width::W64 => true,
        },
        _ => false,
    }
}

pub fn subst_ule(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    old_node: u16,
    new_node: u16,
    ule_step: u16,
    eq_step: u16,
    replace_lhs: bool,
    other_node: u16,
) -> Option<u16> {
    let oriented_eq = match ctx.steps.get(eq_step as usize).map(|s| s.out) {
        Some(Constraint::Eq { a, b }) if a == old_node && b == new_node => eq_step,
        _ => ctx.emit_eq_sym(dag, eq_step)?,
    };
    let out = if replace_lhs {
        Constraint::Ule {
            a: new_node,
            b: other_node,
        }
    } else {
        Constraint::Ule {
            a: other_node,
            b: new_node,
        }
    };
    ctx.try_emit(
        dag,
        out,
        ProofRule::SubstConstraint {
            c_idx: ule_step,
            eq_idx: oriented_eq,
        },
    )
}

pub fn prove_sum_no_overflow_and_ule(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    a_node: u16,
    b_node: u16,
    bound_node: u16,
) -> Option<(u16, Option<u16>, Option<u16>)> {
    if let (Some(va), Some(vb), Some(vc)) = (
        dag.const_of(a_node),
        dag.const_of(b_node),
        dag.const_of(bound_node),
    ) {
        if va <= u64::MAX - vb && va + vb <= vc {
            return Some((0, None, None));
        }
        return None;
    }
    if sym_node_eq(dag.nodes[b_node as usize], SymNode::Const(0)) {
        if a_node == bound_node {
            return Some((0, None, None));
        }
        let ule_s = ctx.prove_ule(dag, a_node, bound_node)?;
        return Some((0, None, Some(ule_s)));
    }
    let sum_node = dag.alu_val_cf(
        Width::W64,
        AluOp::Add,
        a_node,
        b_node,
        AbsFlagPub::Const(false),
    );
    let novf_step = ctx.prove_no_overflow_add(dag, a_node, b_node)?;
    let old_len = ctx.steps.len();
    ctx.saturate_from(dag, old_len);
    let ule_step = if sum_node == bound_node {
        None
    } else if let Some(s) = ctx.prove_ule(dag, sum_node, bound_node) {
        Some(s)
    } else if sym_node_eq(dag.nodes[a_node as usize], SymNode::Const(0)) {
        let eq_sb = ctx.prove_eq(dag, sum_node, b_node)?;
        let ule_b = ctx.prove_ule(dag, b_node, bound_node)?;
        let transported = subst_ule(dag, ctx, b_node, sum_node, ule_b, eq_sb, true, bound_node)?;
        Some(transported)
    } else {
        None?
    };
    Some((sum_node, Some(novf_step), ule_step))
}

pub fn prove_ule_with_norm(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    a: u16,
    b: u16,
    depth: u8,
) -> Option<u16> {
    if let Some(s) = ctx.prove_ule_depth(dag, a, b, depth) {
        return Some(s);
    }
    let (na, eq_a) = ctx.normalize_node(dag, a);
    let (nb, eq_b) = ctx.normalize_node(dag, b);
    if na != a || nb != b {
        if let Some(mut s) = ctx.prove_ule_depth(dag, na, nb, depth) {
            if na != a {
                let eq = eq_a.or_else(|| ctx.prove_eq(dag, a, na))?;
                s = subst_ule(dag, ctx, na, a, s, eq, true, nb)?;
            }
            if nb != b {
                let eq = eq_b.or_else(|| ctx.prove_eq(dag, b, nb))?;
                s = subst_ule(dag, ctx, nb, b, s, eq, false, a)?;
            }
            return Some(s);
        }
    }
    for si in 0..ctx.steps.len() {
        let (sa, sb, is_ult) = match ctx.steps[si].out {
            Constraint::Ule { a: sa, b: sb } => (sa, sb, false),
            Constraint::Ult { a: sa, b: sb } => (sa, sb, true),
            _ => continue,
        };
        if sa != a {
            continue;
        }
        let s_try = ctx.steps.len();
        let n_try = dag.nodes.len();
        if let Some(eq_sb) = ctx.prove_eq(dag, sb, b) {
            let ule_si = if is_ult {
                ctx.try_emit(
                    dag,
                    Constraint::Ule { a: sa, b: sb },
                    ProofRule::OrderBasic {
                        p1: Some(si as u16),
                        p2: None,
                    },
                )
            } else {
                Some(si as u16)
            };
            if let Some(u) = ule_si {
                if let Some(res) = subst_ule(dag, ctx, sb, b, u, eq_sb, false, a) {
                    return Some(res);
                }
            }
        }
        ctx.rollback_to(dag, s_try, n_try);
    }
    None
}

pub fn prove_sub_range_bridge(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    sub_off: u16,
    sub_len: u16,
    sup_len: u16,
    sum_sub: u16,
    want_ule: bool,
) -> Option<u16> {
    let rem_n = dag.alu_val(Width::W64, AluOp::Sub, sup_len, sub_off);
    let u_len_rem = prove_ule_with_norm(dag, ctx, sub_len, rem_n, 3)?;
    let u_off_sup = prove_ule_with_norm(dag, ctx, sub_off, sup_len, 3)?;
    let novf_rem = ctx.try_emit(
        dag,
        Constraint::NoOverflowAdd {
            a: sub_off,
            b: rem_n,
        },
        ProofRule::AddSubOrder {
            p1: u_off_sup,
            p2: None,
            p3: None,
        },
    )?;
    let u_off_refl = ctx.try_emit(
        dag,
        Constraint::Ule {
            a: sub_off,
            b: sub_off,
        },
        ProofRule::OrderBasic { p1: None, p2: None },
    )?;
    if !want_ule {
        return ctx.try_emit(
            dag,
            Constraint::NoOverflowAdd {
                a: sub_off,
                b: sub_len,
            },
            ProofRule::OverflowAndRegion {
                p1: novf_rem,
                p2: Some(u_off_refl),
                p3: Some(u_len_rem),
                p4: None,
            },
        );
    }
    let sum_rem = dag.alu_val_cf(
        Width::W64,
        AluOp::Add,
        sub_off,
        rem_n,
        AbsFlagPub::Const(false),
    );
    let u_sum = ctx.try_emit(
        dag,
        Constraint::Ule {
            a: sum_sub,
            b: sum_rem,
        },
        ProofRule::AddSubOrder {
            p1: u_off_refl,
            p2: Some(u_len_rem),
            p3: Some(novf_rem),
        },
    )?;
    let eq_sum = ctx.prove_eq(dag, sum_rem, sup_len)?;
    subst_ule(dag, ctx, sum_rem, sup_len, u_sum, eq_sum, false, sum_sub)
}

pub fn prove_subrange_contained(
    dag: &mut SymDag,
    ctx: &mut ProofCtx,
    sub_off: u16,
    sub_len: u16,
    sup_off: u16,
    sup_len: u16,
) -> Option<(Option<u16>, u16, Option<u16>, u16, Option<u16>, Option<u16>)> {
    if let (Some(co1), Some(cl1), Some(co2), Some(cl2)) = (
        dag.const_of(sub_off),
        dag.const_of(sub_len),
        dag.const_of(sup_off),
        dag.const_of(sup_len),
    ) {
        if co1 >= co2 && co1 <= u64::MAX - cl1 && (co1 - co2) + cl1 <= cl2 {
            return Some((None, 0, None, 0, None, None));
        }
        if !(co1 == co2 && cl2 == 0 && cl1 > 0) {
            return None;
        }
    }
    if sym_node_eq(dag.nodes[sub_len as usize], SymNode::Const(0)) && sub_off == sup_off {
        return Some((None, 0, None, 0, None, None));
    }
    let lo_ule_step = if sup_off == sub_off {
        None
    } else {
        Some(ctx.prove_ule(dag, sup_off, sub_off)?)
    };
    let (eff_sub_end, sub_end_node, sub_end_no_ovf_step) =
        if sym_node_eq(dag.nodes[sub_len as usize], SymNode::Const(0)) {
            (sub_off, 0, None)
        } else {
            let sum_n = dag.alu_val_cf(
                Width::W64,
                AluOp::Add,
                sub_off,
                sub_len,
                AbsFlagPub::Const(false),
            );
            let novf = ctx
                .prove_no_overflow_add(dag, sub_off, sub_len)
                .or_else(|| {
                    if !sym_node_eq(dag.nodes[sup_off as usize], SymNode::Const(0)) {
                        return None;
                    }
                    prove_sub_range_bridge(dag, ctx, sub_off, sub_len, sup_len, sum_n, false)
                })?;
            (sum_n, sum_n, Some(novf))
        };
    let (eff_sup_end, sup_end_node, sup_end_no_ovf_step) =
        if sym_node_eq(dag.nodes[sup_len as usize], SymNode::Const(0)) {
            (sup_off, 0, None)
        } else {
            let sum_n = dag.alu_val_cf(
                Width::W64,
                AluOp::Add,
                sup_off,
                sup_len,
                AbsFlagPub::Const(false),
            );
            let novf = ctx.prove_no_overflow_add(dag, sup_off, sup_len)?;
            (sum_n, sum_n, Some(novf))
        };
    let old_len = ctx.steps.len();
    ctx.saturate_from(dag, old_len);
    let hi_ule_step = if eff_sub_end == eff_sup_end {
        None
    } else {
        let s = if let Some(s) = ctx.prove_ule(dag, eff_sub_end, eff_sup_end) {
            s
        } else if let (Some(c0), Some(wb)) = (dag.const_of(sup_off), dag.const_of(sub_len))
            && c0 > 0
            && let (base, c1) = dag.as_base_plus_disp(sub_off)
            && base != sub_off
            && c1 >= c0
            && let Some(rel_end_v) = (c1 - c0).checked_add(wb)
            && let rel_end_c = dag.const_u64(rel_end_v)
            && let Some(rel_sum) = Some(dag.alu_val_cf(
                Width::W64,
                AluOp::Add,
                base,
                rel_end_c,
                AbsFlagPub::Const(false),
            ))
            && let Some(_u_rel) = ctx.prove_ule(dag, rel_sum, sup_len)
            && let Some(lifted) = Some(dag.alu_val_cf(
                Width::W64,
                AluOp::Add,
                sup_off,
                rel_sum,
                AbsFlagPub::Const(false),
            ))
            && let Some(_novf_lifted) = ctx.prove_no_overflow_add(dag, sup_off, rel_sum)
            && let Some(_novf_sup) = sup_end_no_ovf_step
            && let Some(eq_l) = ctx.prove_eq(dag, lifted, eff_sub_end)
            && let Some(u_lifted) = ctx.prove_ule(dag, lifted, eff_sup_end)
        {
            subst_ule(
                dag,
                ctx,
                lifted,
                eff_sub_end,
                u_lifted,
                eq_l,
                true,
                eff_sup_end,
            )?
        } else if let Some(c0) = dag.const_of(sup_off)
            && c0 > 0
            && !sym_node_eq(dag.nodes[sub_len as usize], SymNode::Const(0))
            && let (base, c1) = dag.as_base_plus_disp(sub_off)
            && base != sub_off
            && c1 == c0
            && let rel_sum = dag.alu_val_cf(
                Width::W64,
                AluOp::Add,
                base,
                sub_len,
                AbsFlagPub::Const(false),
            )
            && let Some(u_rel) = ctx
                .prove_ule(dag, rel_sum, sup_len)
                .or_else(|| prove_sub_range_bridge(dag, ctx, base, sub_len, sup_len, rel_sum, true))
            && let Some(novf_sup) = sup_end_no_ovf_step
            && let lifted = dag.alu_val_cf(
                Width::W64,
                AluOp::Add,
                sup_off,
                rel_sum,
                AbsFlagPub::Const(false),
            )
            && let Some(u_sup_refl) = ctx.try_emit(
                dag,
                Constraint::Ule {
                    a: sup_off,
                    b: sup_off,
                },
                ProofRule::OrderBasic { p1: None, p2: None },
            )
            && let Some(u_lifted) = ctx.try_emit(
                dag,
                Constraint::Ule {
                    a: lifted,
                    b: eff_sup_end,
                },
                ProofRule::AddSubOrder {
                    p1: u_sup_refl,
                    p2: Some(u_rel),
                    p3: Some(novf_sup),
                },
            )
            && let Some(eq_l) = ctx.prove_eq(dag, lifted, eff_sub_end)
        {
            subst_ule(
                dag,
                ctx,
                lifted,
                eff_sub_end,
                u_lifted,
                eq_l,
                true,
                eff_sup_end,
            )?
        } else if sym_node_eq(dag.nodes[sup_off as usize], SymNode::Const(0))
            && sym_node_eq(dag.nodes[sub_off as usize], SymNode::Const(0))
            && eff_sup_end != sup_len
        {
            let eq_r = ctx.prove_eq(dag, eff_sup_end, sup_len)?;
            let eq_l = if eff_sub_end != sub_len {
                ctx.prove_eq(dag, eff_sub_end, sub_len)
            } else {
                None
            };
            let ule_len = if sub_len == sup_len {
                ctx.try_emit(
                    dag,
                    Constraint::Ule {
                        a: sub_len,
                        b: sup_len,
                    },
                    ProofRule::OrderBasic { p1: None, p2: None },
                )?
            } else {
                ctx.prove_ule(dag, sub_len, sup_len).or_else(|| {
                    let eq = ctx.prove_eq(dag, sub_len, sup_len)?;
                    ctx.try_emit(
                        dag,
                        Constraint::Ule {
                            a: sub_len,
                            b: sup_len,
                        },
                        ProofRule::OrderBasic {
                            p1: Some(eq),
                            p2: None,
                        },
                    )
                })?
            };
            let u1 = if let Some(el) = eq_l {
                subst_ule(dag, ctx, sub_len, eff_sub_end, ule_len, el, true, sup_len)?
            } else {
                ule_len
            };
            subst_ule(dag, ctx, sup_len, eff_sup_end, u1, eq_r, false, eff_sub_end)?
        } else if sym_node_eq(dag.nodes[sup_off as usize], SymNode::Const(0))
            && eff_sup_end != sup_len
        {
            let eq_r = ctx.prove_eq(dag, eff_sup_end, sup_len)?;
            let u_direct = ctx
                .prove_ule(dag, eff_sub_end, sup_len)
                .or_else(|| {
                    if sym_node_eq(dag.nodes[sub_len as usize], SymNode::Const(0)) {
                        return ctx.prove_ule(dag, sub_off, sup_len);
                    }
                    prove_sub_range_bridge(dag, ctx, sub_off, sub_len, sup_len, eff_sub_end, true)
                })
                .or_else(|| {
                    let eq_end = ctx.prove_eq(dag, eff_sub_end, sup_len)?;
                    ctx.try_emit(
                        dag,
                        Constraint::Ule {
                            a: eff_sub_end,
                            b: sup_len,
                        },
                        ProofRule::OrderBasic {
                            p1: Some(eq_end),
                            p2: None,
                        },
                    )
                })?;
            subst_ule(
                dag,
                ctx,
                sup_len,
                eff_sup_end,
                u_direct,
                eq_r,
                false,
                eff_sub_end,
            )?
        } else {
            let eq_end = ctx.prove_eq(dag, eff_sub_end, eff_sup_end)?;
            ctx.try_emit(
                dag,
                Constraint::Ule {
                    a: eff_sub_end,
                    b: eff_sup_end,
                },
                ProofRule::OrderBasic {
                    p1: Some(eq_end),
                    p2: None,
                },
            )?
        };
        Some(s)
    };
    Some((
        lo_ule_step,
        sub_end_node,
        sub_end_no_ovf_step,
        sup_end_node,
        sup_end_no_ovf_step,
        hi_ule_step,
    ))
}
