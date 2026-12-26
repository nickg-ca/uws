//! Subtraction-focused `Ule` tactics (sub on LHS/RHS, constant subtraction, wrap-around).

use super::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub(super) fn prove_ule_sub_lhs(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ule { a, b };
        // `Sub` / `AddrVal(x, -c)` upper bound:
        // - tight `prove_ule_sub_const` when `b` is ground (`x <= b + c && c <= x ==> x - c <= b`)
        // - general `Ule(y, x) && Ule(x, b) ==> Ule(x - y, b)` via `AddSubOrder`
        let sub_lhs_opt: Option<(u16, u16)> = match dag.nodes.get(a as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: sx,
                b: sy,
                cf_in: AbsFlagPub::Const(false),
            }) => Some((sx, sy)),
            Some(SymNode::AddrVal {
                base: Some(sx),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) => {
                let c = 0u64.wrapping_sub(disp);
                if c > 0 && c < (1u64 << 48) {
                    Some((sx, dag.const_u64(c)))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some((sx, sy)) = sub_lhs_opt {
            if depth > 0 {
                let c0 = dag.const_u64(0);
                if self.find_step(&Constraint::Eq { a: sy, b: c0 }).is_some()
                    || self.find_step(&Constraint::Eq { a: c0, b: sy }).is_some()
                {
                    if let Some(eq_ax) = self.prove_eq(dag, a, sx) {
                        let sub_d = if sx < a { depth } else { depth - 1 };
                        if let Some(u_xb) = self.prove_ule_depth(dag, sx, b, sub_d) {
                            if let Some(eq_xa) = self.emit_eq_sym(dag, eq_ax) {
                                if let Some(s) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::SubstConstraint {
                                        c_idx: u_xb,
                                        eq_idx: eq_xa,
                                    },
                                ) {
                                    return Some(s);
                                }
                            }
                        }
                    }
                }
            }
            // `Ule(Sub(sx, sy), Sub(tx, sy))` when `Ule(sy, sx)` and `Ule(sx, tx)`:
            // via `NoOverflowAdd(sx - sy, sy)` + `Ule((sx - sy) + sy, tx)` ==> `AddLeToLeSub`!
            if let Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: tx,
                b: ty,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(b as usize).copied()
            {
                let (eq_sy_ty_opt, norm_pair) = if sy == ty {
                    (None, None)
                } else {
                    let (nty, _) = self.normalize_node(dag, ty);
                    let (nsy, _) = self.normalize_node(dag, sy);
                    let (su, ds) = dag.as_base_plus_disp(nsy);
                    let (tu_s, dt_s) = dag.as_base_plus_disp(nty);
                    let eq_opt = if nsy == nty || (tu_s == su && dt_s == ds && ds < (1u64 << 32)) {
                        self.prove_eq(dag, sy, ty)
                    } else {
                        None
                    };
                    (eq_opt, Some((nty, nsy, su, ds, tu_s, dt_s)))
                };
                if (sy == ty || eq_sy_ty_opt.is_some())
                    && matches!(
                        dag.nodes.get(a as usize),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            ..
                        })
                    )
                {
                    if let Some(u_y_sx) = self.prove_ule_depth(dag, sy, sx, depth - 1) {
                        if let Some(u_sx_tx) = self.prove_ule_depth(dag, sx, tx, depth - 1) {
                            if let Some(no_ovf) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a, b: sy },
                                ProofRule::AddSubOrder {
                                    p1: u_y_sx,
                                    p2: None,
                                    p3: None,
                                },
                            ) {
                                let sum_n = dag.alu_val(Width::W64, AluOp::Add, a, sy);
                                if let Some(eq_sum_sx) = self.prove_eq(dag, sum_n, sx) {
                                    if let Some(eq_sx_sum) = self.emit_eq_sym(dag, eq_sum_sx) {
                                        if let Some(u_sum_tx) = self.try_emit(
                                            dag,
                                            Constraint::Ule { a: sum_n, b: tx },
                                            ProofRule::SubstConstraint {
                                                c_idx: u_sx_tx,
                                                eq_idx: eq_sx_sum,
                                            },
                                        ) {
                                            let sub_tx_sy = if sy == ty {
                                                b
                                            } else {
                                                dag.alu_val(Width::W64, AluOp::Sub, tx, sy)
                                            };
                                            if let Some(u_sy_res) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a, b: sub_tx_sy },
                                                ProofRule::AddSubOrder {
                                                    p1: no_ovf,
                                                    p2: Some(u_sum_tx),
                                                    p3: None,
                                                },
                                            ) {
                                                if let Some(eq_sy_ty) = eq_sy_ty_opt {
                                                    let eq_tx = self.emit_eq_refl(dag, tx);
                                                    if let Some(eq_cong) = self.try_emit(
                                                        dag,
                                                        Constraint::Eq { a: sub_tx_sy, b },
                                                        ProofRule::Congruence {
                                                            eq1: Some(eq_tx),
                                                            eq2: Some(eq_sy_ty),
                                                            eq3: None,
                                                            feq: None,
                                                        },
                                                    ) {
                                                        if let Some(res) = self.try_emit(
                                                            dag,
                                                            target,
                                                            ProofRule::SubstConstraint {
                                                                c_idx: u_sy_res,
                                                                eq_idx: eq_cong,
                                                            },
                                                        ) {
                                                            return Some(res);
                                                        }
                                                    }
                                                } else {
                                                    return Some(u_sy_res);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some((nty, _nsy, su, ds, tu_s, dt_s)) = norm_pair {
                    if matches!(
                        dag.nodes.get(a as usize),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            ..
                        })
                    ) {
                        // Generalized `Ule(Sub(sx, sy), Sub(tx, p + sy))`:
                        // `sy <= sx && sx <= tx - p ==> sx - sy <= (tx - p) - sy == tx - (p + sy)`.
                        let p_opt: Option<u16> = if ds < (1u64 << 32)
                            && tu_s == su
                            && dt_s > ds
                            && dt_s < (1u64 << 32)
                        {
                            Some(dag.const_u64(dt_s - ds))
                        } else if ds < (1u64 << 32) {
                            match dag.nodes.get(nty as usize).copied() {
                                Some(SymNode::AddrVal {
                                    base: Some(tu),
                                    index: Some(tv),
                                    scale: 1,
                                    disp: dt,
                                    mask: u64::MAX,
                                }) if dt >= ds && dt < (1u64 << 32) => {
                                    if tu == su {
                                        Some(if dt == ds {
                                            tv
                                        } else {
                                            dag.addr_offset(tv, dt - ds)
                                        })
                                    } else if tv == su {
                                        Some(if dt == ds {
                                            tu
                                        } else {
                                            dag.addr_offset(tu, dt - ds)
                                        })
                                    } else {
                                        None
                                    }
                                }
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: ta,
                                    b: tb,
                                    cf_in: AbsFlagPub::Const(false),
                                }) => {
                                    let (tu, du) = dag.as_base_plus_disp(ta);
                                    let (tv, dv) = dag.as_base_plus_disp(tb);
                                    let dt = du.wrapping_add(dv);
                                    if dt >= ds && dt < (1u64 << 32) {
                                        if tu == su {
                                            Some(if dt == ds {
                                                tv
                                            } else {
                                                dag.addr_offset(tv, dt - ds)
                                            })
                                        } else if tv == su {
                                            Some(if dt == ds {
                                                tu
                                            } else {
                                                dag.addr_offset(tu, dt - ds)
                                            })
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    }
                                }
                                Some(SymNode::AddrVal {
                                    base: Some(inner),
                                    index: None,
                                    disp: d_out,
                                    mask: u64::MAX,
                                    ..
                                }) if d_out < (1u64 << 32) => {
                                    let pair = match dag.nodes.get(inner as usize).copied() {
                                        Some(SymNode::AluVal {
                                            bin_op: AluOp::Add,
                                            w: Width::W64,
                                            a: ta,
                                            b: tb,
                                            cf_in: AbsFlagPub::Const(false),
                                        }) => {
                                            let (tu, du) = dag.as_base_plus_disp(ta);
                                            let (tv, dv) = dag.as_base_plus_disp(tb);
                                            Some((tu, tv, d_out.wrapping_add(du).wrapping_add(dv)))
                                        }
                                        Some(SymNode::AddrVal {
                                            base: Some(tu),
                                            index: Some(tv),
                                            scale: 1,
                                            disp: di,
                                            mask: u64::MAX,
                                        }) => Some((tu, tv, d_out.wrapping_add(di))),
                                        _ => None,
                                    };
                                    match pair {
                                        Some((tu, tv, dt)) if dt >= ds && dt < (1u64 << 32) => {
                                            if tu == su {
                                                Some(if dt == ds {
                                                    tv
                                                } else {
                                                    dag.addr_offset(tv, dt - ds)
                                                })
                                            } else if tv == su {
                                                Some(if dt == ds {
                                                    tu
                                                } else {
                                                    dag.addr_offset(tu, dt - ds)
                                                })
                                            } else {
                                                None
                                            }
                                        }
                                        _ => None,
                                    }
                                }
                                _ => None,
                            }
                        } else {
                            None
                        };
                        if let Some(p) = p_opt {
                            let mid = dag.alu_val(Width::W64, AluOp::Sub, tx, p);
                            if let Some(u_y_sx) = self.prove_ule_depth(dag, sy, sx, depth - 1) {
                                if let Some(u_sx_mid) =
                                    self.prove_ule_depth(dag, sx, mid, depth - 1)
                                {
                                    if let Some(no_ovf) = self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd { a, b: sy },
                                        ProofRule::AddSubOrder {
                                            p1: u_y_sx,
                                            p2: None,
                                            p3: None,
                                        },
                                    ) {
                                        let sum_n = dag.alu_val(Width::W64, AluOp::Add, a, sy);
                                        if let Some(eq_sum_sx) = self.prove_eq(dag, sum_n, sx) {
                                            if let Some(eq_sx_sum) =
                                                self.emit_eq_sym(dag, eq_sum_sx)
                                            {
                                                if let Some(u_sum_mid) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a: sum_n, b: mid },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_sx_mid,
                                                        eq_idx: eq_sx_sum,
                                                    },
                                                ) {
                                                    let sub_mid_sy = dag.alu_val(
                                                        Width::W64,
                                                        AluOp::Sub,
                                                        mid,
                                                        sy,
                                                    );
                                                    if let Some(u_a_submid) = self.try_emit(
                                                        dag,
                                                        Constraint::Ule { a, b: sub_mid_sy },
                                                        ProofRule::AddSubOrder {
                                                            p1: no_ovf,
                                                            p2: Some(u_sum_mid),
                                                            p3: None,
                                                        },
                                                    ) {
                                                        let p_plus_sy = dag.alu_val(
                                                            Width::W64,
                                                            AluOp::Add,
                                                            p,
                                                            sy,
                                                        );
                                                        let sub_tx_psy = dag.alu_val(
                                                            Width::W64,
                                                            AluOp::Sub,
                                                            tx,
                                                            p_plus_sy,
                                                        );
                                                        if let Some(eq_assoc) = self.try_emit(
                                                            dag,
                                                            Constraint::Eq {
                                                                a: sub_mid_sy,
                                                                b: sub_tx_psy,
                                                            },
                                                            ProofRule::RingAddrId {
                                                                aux_node: Some(sy),
                                                            },
                                                        ) {
                                                            let eq_final = if sub_tx_psy == b {
                                                                Some(eq_assoc)
                                                            } else {
                                                                self.prove_eq(dag, p_plus_sy, ty)
                                                                    .and_then(|eq_psy_ty| {
                                                                        let eq_tx = self
                                                                            .emit_eq_refl(dag, tx);
                                                                        let eq_cong = self
                                                                            .try_emit(
                                                                            dag,
                                                                            Constraint::Eq {
                                                                                a: sub_tx_psy,
                                                                                b,
                                                                            },
                                                                            ProofRule::Congruence {
                                                                                eq1: Some(eq_tx),
                                                                                eq2: Some(
                                                                                    eq_psy_ty,
                                                                                ),
                                                                                eq3: None,
                                                                                feq: None,
                                                                            },
                                                                        )?;
                                                                        self.chain_eq(
                                                                            dag,
                                                                            Some(eq_assoc),
                                                                            Some(eq_cong),
                                                                        )
                                                                    })
                                                            };
                                                            if let Some(eq_f) = eq_final {
                                                                if let Some(res) = self.try_emit(
                                                                    dag,
                                                                    target,
                                                                    ProofRule::SubstConstraint {
                                                                        c_idx: u_a_submid,
                                                                        eq_idx: eq_f,
                                                                    },
                                                                ) {
                                                                    return Some(res);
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
                        }
                        // Dual `Ule(Sub(sx, ty + p), Sub(Const(tx_val), ty))` when
                        // `ty + p <= sx` and `sx <= tx_val + p`:
                        // `sx - (ty + p) <= (tx_val + p) - (ty + p) == tx_val - ty`.
                        if ds > dt_s && ds < (1u64 << 32) && dt_s < (1u64 << 32) && tu_s == su {
                            let p = ds - dt_s;
                            if let Some(tx_plus_p_val) =
                                dag.const_of(tx).and_then(|v| v.checked_add(p))
                            {
                                let tx_plus_p = dag.const_u64(tx_plus_p_val);
                                if let Some(u_y_sx) = self.prove_ule_depth(dag, sy, sx, depth - 1) {
                                    if let Some(u_sx_txp) =
                                        self.prove_ule_depth(dag, sx, tx_plus_p, depth - 1)
                                    {
                                        if let Some(no_ovf) = self.try_emit(
                                            dag,
                                            Constraint::NoOverflowAdd { a, b: sy },
                                            ProofRule::AddSubOrder {
                                                p1: u_y_sx,
                                                p2: None,
                                                p3: None,
                                            },
                                        ) {
                                            let sum_n = dag.alu_val(Width::W64, AluOp::Add, a, sy);
                                            if let Some(eq_sum_sx) = self.prove_eq(dag, sum_n, sx) {
                                                if let Some(eq_sx_sum) =
                                                    self.emit_eq_sym(dag, eq_sum_sx)
                                                {
                                                    if let Some(u_sum_txp) = self.try_emit(
                                                        dag,
                                                        Constraint::Ule {
                                                            a: sum_n,
                                                            b: tx_plus_p,
                                                        },
                                                        ProofRule::SubstConstraint {
                                                            c_idx: u_sx_txp,
                                                            eq_idx: eq_sx_sum,
                                                        },
                                                    ) {
                                                        let sub_txp_sy = dag.alu_val(
                                                            Width::W64,
                                                            AluOp::Sub,
                                                            tx_plus_p,
                                                            sy,
                                                        );
                                                        if let Some(u_a_sub) = self.try_emit(
                                                            dag,
                                                            Constraint::Ule { a, b: sub_txp_sy },
                                                            ProofRule::AddSubOrder {
                                                                p1: no_ovf,
                                                                p2: Some(u_sum_txp),
                                                                p3: None,
                                                            },
                                                        ) {
                                                            if let Some(eq_sub_b) =
                                                                self.prove_eq(dag, sub_txp_sy, b)
                                                            {
                                                                if let Some(res) = self.try_emit(
                                                                    dag,
                                                                    target,
                                                                    ProofRule::SubstConstraint {
                                                                        c_idx: u_a_sub,
                                                                        eq_idx: eq_sub_b,
                                                                    },
                                                                ) {
                                                                    return Some(res);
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
                        }
                    }
                }
            }
            if let Some(cb_val) = dag.const_of(b) {
                if let Some(s) = self.prove_ule_sub_const(dag, a, cb_val, depth) {
                    return Some(s);
                }
            }
            let sub_u_depth = if matches!(
                dag.nodes.get(a as usize),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    ..
                })
            ) && sx < a
                && sy < a
            {
                (depth - 1).max(2)
            } else {
                depth - 1
            };
            if let Some(u_y_x) = self.prove_ule_depth(dag, sy, sx, sub_u_depth) {
                let u_a_x_opt = self
                    .try_emit(
                        dag,
                        Constraint::Ule { a, b: sx },
                        ProofRule::AddSubOrder {
                            p1: u_y_x,
                            p2: None,
                            p3: None,
                        },
                    )
                    .or_else(|| {
                        let sub_xy = dag.alu_val(Width::W64, AluOp::Sub, sx, sy);
                        let s_sub = self.try_emit(
                            dag,
                            Constraint::Ule { a: sub_xy, b: sx },
                            ProofRule::AddSubOrder {
                                p1: u_y_x,
                                p2: None,
                                p3: None,
                            },
                        )?;
                        let eq_sub = self.prove_eq(dag, sub_xy, a)?;
                        self.try_emit(
                            dag,
                            Constraint::Ule { a, b: sx },
                            ProofRule::SubstConstraint {
                                c_idx: s_sub,
                                eq_idx: eq_sub,
                            },
                        )
                    });
                if let Some(u_a_x) = u_a_x_opt {
                    if sx == b {
                        return Some(u_a_x);
                    }
                    let u_x_b_depth =
                        if self.find_step(&Constraint::Ule { a: sy, b: sx }).is_some() && sx < a {
                            depth
                        } else {
                            depth - 1
                        };
                    if let Some(u_x_b) = self.prove_ule_depth(dag, sx, b, u_x_b_depth) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u_a_x),
                                p2: Some(u_x_b),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
                // `SubAntiMono` for ground `sx`, `b` with `b < sx`:
                // `Ule(sx - b, sy) && Ule(sy, sx) ==> Ule(sx - sy, sx - (sx - b)) == Ule(sx - sy, b)`.
                if let (Some(cx), Some(cb)) = (dag.const_of(sx), dag.const_of(b)) {
                    if cb < cx {
                        let delta_n = dag.const_u64(cx - cb);
                        if let Some(u_d_y) = self.prove_ule_depth(dag, delta_n, sy, depth - 1) {
                            let sub_xy = dag.alu_val(Width::W64, AluOp::Sub, sx, sy);
                            let sub_xd = dag.alu_val(Width::W64, AluOp::Sub, sx, delta_n);
                            if let Some(s_anti) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: sub_xy,
                                    b: sub_xd,
                                },
                                ProofRule::AddSubOrder {
                                    p1: u_d_y,
                                    p2: Some(u_y_x),
                                    p3: None,
                                },
                            ) {
                                let eq_a = if sub_xy == a {
                                    None
                                } else {
                                    self.prove_eq(dag, sub_xy, a)
                                };
                                let eq_b = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: sub_xd, b },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                );
                                if (sub_xy == a || eq_a.is_some()) && eq_b.is_some() {
                                    if let Some(res) = self.transport_binary_constraint(
                                        dag,
                                        s_anti,
                                        sub_xy,
                                        a,
                                        eq_a,
                                        sub_xd,
                                        b,
                                        eq_b,
                                        |u, v| Constraint::Ule { a: u, b: v },
                                    ) {
                                        return Some(res);
                                    }
                                }
                            }
                        }
                    }
                }
                // General `SubAntiMono` with a known constant lower bound `c_lo <= sy`:
                // `Ule(c_lo, sy) && Ule(sy, sx) ==> Ule(sx - sy, sx - c_lo) <= b`.
                if dag.const_of(sy).is_none() {
                    let lo_cands: Vec<u16> = self.ule_by_rhs.get(&sy).cloned().unwrap_or_default();
                    for idx in lo_cands {
                        if let Constraint::Ule { a: clo_n, b: y0 } = self.steps[idx as usize].out {
                            if y0 == sy && dag.const_of(clo_n).is_some_and(|c| c > 0) {
                                let sub_xy = dag.alu_val(Width::W64, AluOp::Sub, sx, sy);
                                let sub_xlo = dag.alu_val(Width::W64, AluOp::Sub, sx, clo_n);
                                if let Some(s_anti) = self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: sub_xy,
                                        b: sub_xlo,
                                    },
                                    ProofRule::AddSubOrder {
                                        p1: idx,
                                        p2: Some(u_y_x),
                                        p3: None,
                                    },
                                ) {
                                    if let Some(u_xlo_b) =
                                        self.prove_ule_depth(dag, sub_xlo, b, depth - 1)
                                    {
                                        let u_sub_b = self.try_emit(
                                            dag,
                                            Constraint::Ule { a: sub_xy, b },
                                            ProofRule::OrderBasic {
                                                p1: Some(s_anti),
                                                p2: Some(u_xlo_b),
                                            },
                                        );
                                        if let Some(u_sub_b) = u_sub_b {
                                            if sub_xy == a {
                                                return Some(u_sub_b);
                                            }
                                            if let Some(eq_a) = self.prove_eq(dag, sub_xy, a) {
                                                if let Some(res) = self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_sub_b,
                                                        eq_idx: eq_a,
                                                    },
                                                ) {
                                                    return Some(res);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                // `Ule(Sub(sx, sy), b)` when `sx` is `Ite`:
                // `Ule(sy, sx) ==> NoOverflowAdd(sx - sy, sy)`, and `Ule(sx, sy + b)`
                // yields `Ule((sx - sy) + sy, sy + b) ==> Ule(sx - sy, (sy + b) - sy) == Ule(sx - sy, b)`.
                if matches!(dag.nodes.get(sx as usize), Some(SymNode::Ite { .. }))
                    && matches!(
                        dag.nodes.get(a as usize),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            ..
                        })
                    )
                {
                    if let Some(no_ovf_sub) = self.try_emit(
                        dag,
                        Constraint::NoOverflowAdd { a, b: sy },
                        ProofRule::AddSubOrder {
                            p1: u_y_x,
                            p2: None,
                            p3: None,
                        },
                    ) {
                        let rhs_opt = match (dag.const_of(sy), dag.const_of(b)) {
                            (Some(cy), Some(cb)) => cy.checked_add(cb).map(|s| dag.const_u64(s)),
                            (None, Some(cb)) => Some(dag.addr_offset(sy, cb)),
                            _ => Some(dag.alu_val(Width::W64, AluOp::Add, sy, b)),
                        };
                        if let Some(rhs) = rhs_opt {
                            if let Some(u_sx_rhs) = self.prove_ule_depth(dag, sx, rhs, depth - 1) {
                                let sum_a_sy = dag.alu_val(Width::W64, AluOp::Add, a, sy);
                                if let Some(eq_sx_sum) = self.prove_eq(dag, sx, sum_a_sy) {
                                    if let Some(u_sum_rhs) = self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: sum_a_sy,
                                            b: rhs,
                                        },
                                        ProofRule::SubstConstraint {
                                            c_idx: u_sx_rhs,
                                            eq_idx: eq_sx_sum,
                                        },
                                    ) {
                                        let sub_rhs_sy =
                                            dag.alu_val(Width::W64, AluOp::Sub, rhs, sy);
                                        if let Some(u_a_sub) = self.try_emit(
                                            dag,
                                            Constraint::Ule { a, b: sub_rhs_sy },
                                            ProofRule::AddSubOrder {
                                                p1: no_ovf_sub,
                                                p2: Some(u_sum_rhs),
                                                p3: None,
                                            },
                                        ) {
                                            if let Some(eq_sub_b) =
                                                self.prove_eq(dag, sub_rhs_sy, b)
                                            {
                                                if let Some(res) = self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_a_sub,
                                                        eq_idx: eq_sub_b,
                                                    },
                                                ) {
                                                    return Some(res);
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
        }
        if let Some(rl_val) = dag.const_of(b) {
            let add_pair_opt = match dag.nodes.get(a as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: ax,
                    b: ay,
                    cf_in: AbsFlagPub::Const(false),
                })
                | Some(SymNode::AddrVal {
                    base: Some(ax),
                    index: Some(ay),
                    scale: 1,
                    disp: 0,
                    mask: u64::MAX,
                }) => Some((ax, ay)),
                _ => None,
            };
            if let Some((ax, ay)) = add_pair_opt {
                for (sub_n, len) in [(ax, ay), (ay, ax)] {
                    let Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: x,
                        b: rb_n,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(sub_n as usize).copied()
                    else {
                        continue;
                    };
                    let Some(rb_val) = dag
                        .const_of(rb_n)
                        .filter(|&v| v > 0 && v < (1u64 << 48) && v.checked_add(rl_val).is_some())
                    else {
                        continue;
                    };
                    let _ = rb_val;
                    let sum_x_len = dag.alu_val(Width::W64, AluOp::Add, x, len);
                    let sub_x_len_rb = dag.alu_val(Width::W64, AluOp::Sub, sum_x_len, rb_n);
                    let Some(u_sub) = self.prove_ule_sub_const(dag, sub_x_len_rb, rl_val, depth)
                    else {
                        continue;
                    };
                    let sum_len_x = dag.alu_val(Width::W64, AluOp::Add, len, x);
                    let sub_len_x_rb = dag.alu_val(Width::W64, AluOp::Sub, sum_len_x, rb_n);
                    let eq_sub = if sub_x_len_rb == sub_len_x_rb {
                        Some(self.emit_eq_refl(dag, sub_x_len_rb))
                    } else {
                        self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: sum_x_len,
                                b: sum_len_x,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        )
                        .and_then(|eq_comm| {
                            self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: sub_x_len_rb,
                                    b: sub_len_x_rb,
                                },
                                ProofRule::Congruence {
                                    eq1: Some(eq_comm),
                                    eq2: None,
                                    eq3: None,
                                    feq: None,
                                },
                            )
                        })
                    };
                    let add_len_sub = dag.alu_val(Width::W64, AluOp::Add, len, sub_n);
                    let eq_reassoc = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: sub_len_x_rb,
                            b: add_len_sub,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    );
                    let eq_tail = if add_len_sub == a {
                        Some(self.emit_eq_refl(dag, a))
                    } else {
                        self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: add_len_sub,
                                b: a,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        )
                    };
                    let eq_step1 = self.chain_eq(dag, eq_sub, eq_reassoc);
                    if let Some(eq_lhs) = self.chain_eq(dag, eq_step1, eq_tail) {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::SubstConstraint {
                                c_idx: u_sub,
                                eq_idx: eq_lhs,
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
        }

        None
    }

    pub(super) fn prove_ule_sub_rhs(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ule { a, b };
        // `AddLeToLeSub`: `NoOverflowAdd(a, c) && Ule(a + c, sub_b) ==> Ule(a, sub_b - c)`
        let sub_rhs_opt = match dag.nodes.get(b as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: sub_b,
                b: sub_c,
                cf_in: AbsFlagPub::Const(false),
            }) => Some((sub_b, sub_c)),
            Some(SymNode::AddrVal {
                base: Some(sub_b),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) => {
                let c_neg = 0u64.wrapping_sub(disp);
                if c_neg > 0 && c_neg < (1u64 << 62) {
                    Some((sub_b, dag.const_u64(c_neg)))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some((sub_b, sub_c)) = sub_rhs_opt {
            // Direct `SubAntiMono` for `Const(ca) <= Sub(Const(cx), sub_c)` when `ca <= cx`:
            // `Ule(sub_c, cx - ca) && Ule(cx - ca, cx) ==> Ule(cx - (cx - ca), cx - sub_c) == Ule(ca, cx - sub_c)`.
            if let (Some(ca_val), Some(cx_val)) = (dag.const_of(a), dag.const_of(sub_b)) {
                if ca_val <= cx_val {
                    let lim_n = dag.const_u64(cx_val - ca_val);
                    if let Some(u_c_lim) = self.prove_ule_depth(dag, sub_c, lim_n, depth - 1) {
                        if let Some(u_lim_x) = self.try_emit(
                            dag,
                            Constraint::Ule { a: lim_n, b: sub_b },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ) {
                            let sub_xlim = dag.alu_val(Width::W64, AluOp::Sub, sub_b, lim_n);
                            let diff_bc = dag.alu_val(Width::W64, AluOp::Sub, sub_b, sub_c);
                            if let Some(s_anti) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: sub_xlim,
                                    b: diff_bc,
                                },
                                ProofRule::AddSubOrder {
                                    p1: u_c_lim,
                                    p2: Some(u_lim_x),
                                    p3: None,
                                },
                            ) {
                                let eq_a = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: sub_xlim, b: a },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                );
                                let eq_b = if diff_bc == b {
                                    None
                                } else {
                                    self.prove_eq(dag, diff_bc, b)
                                };
                                if eq_a.is_some() && (diff_bc == b || eq_b.is_some()) {
                                    if let Some(res) = self.transport_binary_constraint(
                                        dag,
                                        s_anti,
                                        sub_xlim,
                                        a,
                                        eq_a,
                                        diff_bc,
                                        b,
                                        eq_b,
                                        |u, v| Constraint::Ule { a: u, b: v },
                                    ) {
                                        return Some(res);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // Nested sub-slice subtraction: `Ule(a, Sub(sub_b, p + q))` where
            // `sub_mid = Sub(sub_b, p)` already exists in `dag` (e.g., an outer
            // slice's remaining capacity `Sub(cap, outer_off)` before adding an
            // inner relative offset `q`). Proving `Ule(Add(a, q), sub_mid)` +
            // `NoOverflowAdd(a, q)` yields `Ule(a, Sub(sub_mid, q))` and
            // `(sub_b - p) - q == sub_b - (p + q)` via `RingAddrId` without
            // letting `normalize_node` destroy `sub_mid` by folding constants
            // inside `p`.
            let sub_c_pair = match dag.nodes.get(sub_c as usize) {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: p,
                    b: q,
                    cf_in: AbsFlagPub::Const(false),
                }) => Some((*p, *q)),
                Some(SymNode::AddrVal {
                    base: Some(p),
                    index: Some(q),
                    scale: 1,
                    disp: 0,
                    mask: u64::MAX,
                }) => Some((*p, *q)),
                _ => None,
            };
            if let Some((c_p, c_q)) = sub_c_pair {
                let nest_depth = (depth - 1).min(1);
                for (p, q) in [(c_p, c_q), (c_q, c_p)] {
                    let Some(sub_mid) = dag.find(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: sub_b,
                        b: p,
                        cf_in: AbsFlagPub::Const(false),
                    }) else {
                        continue;
                    };
                    let u_sum_opt = (|| {
                        if let Some(sum_qa) = dag.find(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: q,
                            b: a,
                            cf_in: AbsFlagPub::Const(false),
                        }) {
                            if let Some(u_qa) = self.find_step(&Constraint::Ule {
                                a: sum_qa,
                                b: sub_mid,
                            }) {
                                let sum_aq = dag.alu_val(Width::W64, AluOp::Add, a, q);
                                if sum_aq == sum_qa {
                                    return Some(u_qa);
                                }
                                let eq_comm = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sum_qa,
                                        b: sum_aq,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )?;
                                return self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: sum_aq,
                                        b: sub_mid,
                                    },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_qa,
                                        eq_idx: eq_comm,
                                    },
                                );
                            }
                        }
                        let sum_aq = dag.alu_val(Width::W64, AluOp::Add, a, q);
                        self.prove_ule_depth(dag, sum_aq, sub_mid, nest_depth)
                            .or_else(|| {
                                let sum_qa = dag.alu_val(Width::W64, AluOp::Add, q, a);
                                let u_qa =
                                    self.prove_ule_depth(dag, sum_qa, sub_mid, nest_depth)?;
                                let eq_comm = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sum_qa,
                                        b: sum_aq,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )?;
                                self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: sum_aq,
                                        b: sub_mid,
                                    },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_qa,
                                        eq_idx: eq_comm,
                                    },
                                )
                            })
                    })();
                    if let Some(u_sum) = u_sum_opt {
                        if let Some(no_ovf) =
                            self.prove_no_overflow_add_depth(dag, a, q, nest_depth)
                        {
                            let diff_nested = dag.alu_val(Width::W64, AluOp::Sub, sub_mid, q);
                            if let Some(s_nested) = self.try_emit(
                                dag,
                                Constraint::Ule { a, b: diff_nested },
                                ProofRule::AddSubOrder {
                                    p1: no_ovf,
                                    p2: Some(u_sum),
                                    p3: None,
                                },
                            ) {
                                let eq_nested_b = self
                                    .try_emit(
                                        dag,
                                        Constraint::Eq { a: diff_nested, b },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )
                                    .or_else(|| {
                                        let diff_bc =
                                            dag.alu_val(Width::W64, AluOp::Sub, sub_b, sub_c);
                                        let eq1 = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: diff_nested,
                                                b: diff_bc,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        )?;
                                        if diff_bc == b {
                                            return Some(eq1);
                                        }
                                        let eq2 = self.prove_eq(dag, diff_bc, b)?;
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq { a: diff_nested, b },
                                            ProofRule::EqTrans {
                                                idx1: eq1,
                                                idx2: eq2,
                                            },
                                        )
                                    })
                                    .or_else(|| self.prove_eq(dag, diff_nested, b));
                                if let Some(eq_idx) = eq_nested_b {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::SubstConstraint {
                                            c_idx: s_nested,
                                            eq_idx,
                                        },
                                    ) {
                                        return Some(res);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let has_sub_b_upper = dag.const_of(sub_b).is_some()
                || self.ule_by_rhs.contains_key(&sub_b)
                || self.ult_by_rhs.contains_key(&sub_b)
                || matches!(
                    dag.nodes.get(sub_b as usize),
                    Some(
                        SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            ..
                        } | SymNode::Ite { .. }
                    )
                );
            if has_sub_b_upper {
                let sub_depth = if (dag.const_of(a).is_some()
                    && (dag.const_of(sub_b).is_some()
                        || dag.const_of(sub_c).is_some()
                        || matches!(dag.nodes.get(sub_b as usize), Some(SymNode::Ite { .. }))))
                    || (dag.const_of(sub_c).is_some()
                        && matches!(
                            dag.nodes.get(sub_b as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                ..
                            })
                        )) {
                    depth - 1
                } else if dag.const_of(sub_c).is_some()
                    || dag.const_of(a).is_some()
                    || dag.const_of(sub_b).is_some()
                {
                    (depth - 1).min(1)
                } else if depth >= 2 {
                    (depth - 1).min(2)
                } else {
                    0
                };
                let sum_ac = dag.alu_val(Width::W64, AluOp::Add, a, sub_c);
                let u_sum_opt = self
                    .prove_ule_depth(dag, sum_ac, sub_b, sub_depth)
                    .or_else(|| {
                        let sum_ca = dag.alu_val(Width::W64, AluOp::Add, sub_c, a);
                        let u_ca = self.prove_ule_depth(dag, sum_ca, sub_b, sub_depth)?;
                        let eq_comm = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: sum_ca,
                                b: sum_ac,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        )?;
                        self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: sum_ac,
                                b: sub_b,
                            },
                            ProofRule::SubstConstraint {
                                c_idx: u_ca,
                                eq_idx: eq_comm,
                            },
                        )
                    });
                if let Some(u_sum) = u_sum_opt {
                    if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, a, sub_c, sub_depth)
                    {
                        let diff_bc = dag.alu_val(Width::W64, AluOp::Sub, sub_b, sub_c);
                        if let Some(s_diff) = self.try_emit(
                            dag,
                            Constraint::Ule { a, b: diff_bc },
                            ProofRule::AddSubOrder {
                                p1: no_ovf,
                                p2: Some(u_sum),
                                p3: None,
                            },
                        ) {
                            if diff_bc == b {
                                return Some(s_diff);
                            }
                            if let Some(eq_diff_b) = self.prove_eq(dag, diff_bc, b) {
                                if let Some(res) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::SubstConstraint {
                                        c_idx: s_diff,
                                        eq_idx: eq_diff_b,
                                    },
                                ) {
                                    return Some(res);
                                }
                            }
                        }
                    }
                }
            }
            if let Some(res) = self.prove_ord_const_sub_add_tree(dag, a, sub_b, sub_c, b, false) {
                return Some(res);
            }
        }

        None
    }

    /// `x == x0 - c` (`Sub(x0, Const(c))` or `AddrVal(Some(x0), None, _, -c)`), `Ule(c, x0)`,
    /// `Ule(x0, cb + c)` ==> `Ule(x, cb)` via `AddLeToLeSub` on `x + c == x0`.
    pub(super) fn prove_ule_sub_const(
        &mut self,
        dag: &mut SymDag,
        x: u16,
        cb: u64,
        depth: u8,
    ) -> Option<u16> {
        let (x0, c) = match dag.nodes.get(x as usize).copied()? {
            SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: x0,
                b: cn,
                cf_in: AbsFlagPub::Const(false),
            } => (x0, dag.const_of(cn)?),
            SymNode::AddrVal {
                base: Some(x0),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            } => (x0, 0u64.wrapping_sub(disp)),
            _ => return None,
        };
        if c == 0 || c >= (1u64 << 48) {
            return None;
        }
        let c_n = dag.const_u64(c);
        let b_val = cb.checked_add(c)?;
        let b_n = dag.const_u64(b_val);
        let ule_c_x0 = self.prove_ule_depth(dag, c_n, x0, depth.saturating_sub(1))?;
        // `Ule(c, x0) ==> NoOverflowAdd(x0 - c, c)` (`AddSubOrder`, `x` is the `x0 - c` node).
        let no_ovf = self.try_emit(
            dag,
            Constraint::NoOverflowAdd { a: x, b: c_n },
            ProofRule::AddSubOrder {
                p1: ule_c_x0,
                p2: None,
                p3: None,
            },
        )?;
        let ule_x0_b = self.prove_ule_depth(dag, x0, b_n, depth.saturating_sub(1))?;
        let xc = dag.alu_val(Width::W64, AluOp::Add, x, c_n);
        let eq_x0_xc = self.prove_eq(dag, x0, xc)?;
        let ule_xc_b = self.try_emit(
            dag,
            Constraint::Ule { a: xc, b: b_n },
            ProofRule::SubstConstraint {
                c_idx: ule_x0_b,
                eq_idx: eq_x0_xc,
            },
        )?;
        let bmc = dag.alu_val(Width::W64, AluOp::Sub, b_n, c_n);
        let ule_x_bmc = self.try_emit(
            dag,
            Constraint::Ule { a: x, b: bmc },
            ProofRule::AddSubOrder {
                p1: no_ovf,
                p2: Some(ule_xc_b),
                p3: None,
            },
        )?;
        let cb_n = dag.const_u64(cb);
        let eq_bmc_cb = self.prove_eq(dag, bmc, cb_n)?;
        self.try_emit(
            dag,
            Constraint::Ule { a: x, b: cb_n },
            ProofRule::SubstConstraint {
                c_idx: ule_x_bmc,
                eq_idx: eq_bmc_cb,
            },
        )
    }

    /// Prove `Ule(a, b)` when `a` is a wrapping-difference-plus-constant `Add(Sub(u, v), Const(cv))`
    /// (either operand order, or `AddrVal(Some(Sub(u, v)), None, disp: cv, mask: u64::MAX)`) with
    /// `u <= v <= cv < 2^48` and `Const(cv) <= b`.
    ///
    /// Uses `AddSubOrder` (`SubAntiMono`) + `RingAddrId` (`(x+y)-y == x` and `(x+y)-z == x+(y-z)`):
    ///   `c + u <= c + u`, `v <= c <= c + u`, `u <= v`
    ///   `==> (c + u) - v <= (c + u) - u == c`
    ///   `==> c + (u - v) == (c + u) - v <= c <= b`.
    pub(super) fn prove_ule_add_sub_wrap_le_const(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        if depth == 0 {
            return None;
        }
        let extract_sub = |dag: &SymDag, n: u16| -> Option<(u16, u16)> {
            match dag.nodes.get(n as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: u,
                    b: v,
                    cf_in: AbsFlagPub::Const(false),
                }) => Some((u, v)),
                _ => None,
            }
        };
        let (sub_uv, u, v, c_node, cv) = match dag.nodes.get(a as usize).copied()? {
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: x,
                b: y,
                cf_in: AbsFlagPub::Const(false),
            } => {
                if let (Some((u, v)), Some(cv)) = (extract_sub(dag, x), dag.const_of(y)) {
                    (x, u, v, y, cv)
                } else if let (Some((u, v)), Some(cv)) = (extract_sub(dag, y), dag.const_of(x)) {
                    (y, u, v, x, cv)
                } else {
                    return None;
                }
            }
            SymNode::AddrVal {
                base: Some(bn),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            } if disp > 0 && disp < (1u64 << 48) => {
                let (u, v) = extract_sub(dag, bn)?;
                (bn, u, v, dag.const_u64(disp), disp)
            }
            _ => return None,
        };
        if cv >= (1u64 << 48) || dag.const_of(b).is_some_and(|cb| cb < cv) {
            return None;
        }
        let (s0, n0) = (self.steps.len(), dag.nodes.len());
        let res = (|| {
            let sub_d = depth - 1;
            let u_uv = self.prove_ule_depth(dag, u, v, sub_d)?;
            let u_vc = self.prove_ule_depth(dag, v, c_node, sub_d)?;
            let _u_uc = self.try_emit(
                dag,
                Constraint::Ule { a: u, b: c_node },
                ProofRule::OrderBasic {
                    p1: Some(u_uv),
                    p2: Some(u_vc),
                },
            )?;
            let no_ovf_cu = self.prove_no_overflow_add_depth(dag, c_node, u, 1)?;
            let c_plus_u = dag.alu_val(Width::W64, AluOp::Add, c_node, u);
            let rew = dag.alu_val(Width::W64, AluOp::Sub, c_plus_u, v);
            let cu_sub_u = dag.alu_val(Width::W64, AluOp::Sub, c_plus_u, u);
            let u_c_cu = self.try_emit(
                dag,
                Constraint::Ule {
                    a: c_node,
                    b: c_plus_u,
                },
                ProofRule::AddSubOrder {
                    p1: no_ovf_cu,
                    p2: None,
                    p3: None,
                },
            )?;
            let u_v_cu = self.try_emit(
                dag,
                Constraint::Ule { a: v, b: c_plus_u },
                ProofRule::OrderBasic {
                    p1: Some(u_vc),
                    p2: Some(u_c_cu),
                },
            )?;
            let u_rew_csu = self.try_emit(
                dag,
                Constraint::Ule {
                    a: rew,
                    b: cu_sub_u,
                },
                ProofRule::AddSubOrder {
                    p1: u_uv,
                    p2: Some(u_v_cu),
                    p3: None,
                },
            )?;
            let eq_csu_c = self.try_emit(
                dag,
                Constraint::Eq {
                    a: cu_sub_u,
                    b: c_node,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let u_rew_c = self.try_emit(
                dag,
                Constraint::Ule { a: rew, b: c_node },
                ProofRule::SubstConstraint {
                    c_idx: u_rew_csu,
                    eq_idx: eq_csu_c,
                },
            )?;
            let c_plus_sub = dag.alu_val(Width::W64, AluOp::Add, c_node, sub_uv);
            let eq_rew_csub = self.try_emit(
                dag,
                Constraint::Eq {
                    a: rew,
                    b: c_plus_sub,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let eq_rew_a = if c_plus_sub == a {
                eq_rew_csub
            } else {
                let eq_csub_a = self.prove_eq(dag, c_plus_sub, a)?;
                self.try_emit(
                    dag,
                    Constraint::Eq { a: rew, b: a },
                    ProofRule::EqTrans {
                        idx1: eq_rew_csub,
                        idx2: eq_csub_a,
                    },
                )?
            };
            let u_a_c = self.try_emit(
                dag,
                Constraint::Ule { a, b: c_node },
                ProofRule::SubstConstraint {
                    c_idx: u_rew_c,
                    eq_idx: eq_rew_a,
                },
            )?;
            if b == c_node {
                return Some(u_a_c);
            }
            let u_c_b = self.prove_ule_depth(dag, c_node, b, depth)?;
            self.try_emit(
                dag,
                Constraint::Ule { a, b },
                ProofRule::OrderBasic {
                    p1: Some(u_a_c),
                    p2: Some(u_c_b),
                },
            )
        })();
        if res.is_none() {
            self.rollback_to(dag, s0, n0);
        }
        res
    }
}
