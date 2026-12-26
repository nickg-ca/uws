//! Forward-chaining saturation for `Eq` and `Ne` constraints and their bridge helpers.

use super::{ProofCtx, SymDag, width_mask};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{AbsBytePub, AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub(super) fn saturate_eq(
        &mut self,
        dag: &mut SymDag,
        p_idx: u16,
        a: u16,
        b: u16,
        const_0: u16,
    ) {
        if dag.const_of(b) == Some(0) {
            let cands: Vec<u16> = match dag.nodes.get(a as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Or,
                    a: xa,
                    b: xb,
                    cf_in: AbsFlagPub::Const(false),
                    ..
                }) => vec![xa, xb],
                _ => vec![a],
            };
            for cand in cands {
                let ite_n = match dag.nodes.get(cand as usize).copied() {
                    Some(SymNode::PackBytes {
                        b0:
                            AbsBytePub::SymByte {
                                node: inner,
                                byte_idx: 0,
                            },
                        b1: AbsBytePub::Const(0),
                        b2: AbsBytePub::Const(0),
                        b3: AbsBytePub::Const(0),
                        b4: AbsBytePub::Const(0),
                        b5: AbsBytePub::Const(0),
                        b6: AbsBytePub::Const(0),
                        b7: AbsBytePub::Const(0),
                    }) => inner,
                    _ => cand,
                };
                let fn_c_opt = match dag.nodes.get(ite_n as usize).copied() {
                    Some(SymNode::Ite {
                        cond: AbsFlagPub::Sym(fn_c),
                        t_val,
                        f_val,
                    }) if dag.const_of(t_val) == Some(1) && dag.const_of(f_val) == Some(0) => {
                        Some(fn_c)
                    }
                    Some(SymNode::SetccVal {
                        cond: AbsFlagPub::Sym(fn_c),
                    }) => Some(fn_c),
                    _ => None,
                };
                if let Some(fn_c) = fn_c_opt {
                    let _ = self.try_emit(
                        dag,
                        Constraint::FlagEq {
                            flag_node: fn_c,
                            val: false,
                        },
                        ProofRule::BitwiseShiftMul {
                            p1: Some(p_idx),
                            p2: None,
                        },
                    );
                }
            }
        } else if dag.const_of(b).is_some_and(|c| c != 0) {
            let direct_and = matches!(
                dag.nodes.get(a as usize),
                Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    cf_in: AbsFlagPub::Const(false),
                    ..
                })
            );
            let packed_and_w8 = match dag.nodes.get(a as usize).copied() {
                Some(SymNode::PackBytes {
                    b0:
                        AbsBytePub::SymByte {
                            node: inner,
                            byte_idx: 0,
                        },
                    b1: AbsBytePub::Const(0),
                    b2: AbsBytePub::Const(0),
                    b3: AbsBytePub::Const(0),
                    b4: AbsBytePub::Const(0),
                    b5: AbsBytePub::Const(0),
                    b6: AbsBytePub::Const(0),
                    b7: AbsBytePub::Const(0),
                }) => matches!(
                    dag.nodes.get(inner as usize),
                    Some(SymNode::AluVal {
                        bin_op: AluOp::And,
                        w: Width::W8,
                        cf_in: AbsFlagPub::Const(false),
                        ..
                    })
                )
                .then_some(inner),
                _ => None,
            };
            if direct_and {
                if let (Some(ne_b0), Some(eq_ba)) = (
                    self.try_emit(
                        dag,
                        Constraint::Ne { a: b, b: const_0 },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ),
                    self.emit_eq_sym(dag, p_idx),
                ) {
                    let _ = self.try_emit(
                        dag,
                        Constraint::Ne { a, b: const_0 },
                        ProofRule::SubstConstraint {
                            c_idx: ne_b0,
                            eq_idx: eq_ba,
                        },
                    );
                }
            } else if let Some(inner) = packed_and_w8 {
                let mask_ff = dag.const_u64(0xff);
                let inner_and_ff = dag.alu_val(Width::W64, AluOp::And, inner, mask_ff);
                if let (Some(eq_pack_mask), Some(u_w8), Some(ne_b0)) = (
                    self.try_emit(
                        dag,
                        Constraint::Eq { a, b: inner_and_ff },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    ),
                    self.try_emit(
                        dag,
                        Constraint::Ule {
                            a: inner,
                            b: mask_ff,
                        },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    ),
                    self.try_emit(
                        dag,
                        Constraint::Ne { a: b, b: const_0 },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ),
                ) {
                    if let Some(eq_mask_inner) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: inner_and_ff,
                            b: inner,
                        },
                        ProofRule::BitwiseShiftMul {
                            p1: Some(u_w8),
                            p2: None,
                        },
                    ) {
                        if let Some(eq_pack_inner) = self.try_emit(
                            dag,
                            Constraint::Eq { a, b: inner },
                            ProofRule::EqTrans {
                                idx1: eq_pack_mask,
                                idx2: eq_mask_inner,
                            },
                        ) {
                            if let Some(eq_inner_b) = self.try_emit(
                                dag,
                                Constraint::Eq { a: inner, b },
                                ProofRule::SubstConstraint {
                                    c_idx: p_idx,
                                    eq_idx: eq_pack_inner,
                                },
                            ) {
                                if let Some(eq_b_inner) = self.emit_eq_sym(dag, eq_inner_b) {
                                    let _ = self.try_emit(
                                        dag,
                                        Constraint::Ne {
                                            a: inner,
                                            b: const_0,
                                        },
                                        ProofRule::SubstConstraint {
                                            c_idx: ne_b0,
                                            eq_idx: eq_b_inner,
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        let (ca, eq_a) = self.normalize_node(dag, a);
        let (cb, eq_b) = self.normalize_node(dag, b);
        if ca != a || cb != b {
            let _ =
                self.transport_binary_constraint(dag, p_idx, a, ca, eq_a, b, cb, eq_b, |x, y| {
                    Constraint::Eq { a: x, b: y }
                });
        }
        self.derive_from_eq_or_ne(dag, p_idx, true, a, b);
        self.saturate_aligned_and_zero_eq(dag, p_idx, a, b);
        self.saturate_var_eq_bridges(dag, p_idx, a, b);
        // If `Eq(x, Const(cv))` (either order), substitute into any active
        // `Ult(MulLo(x, Const(k)), ub)` / `Ule(MulLo(x, Const(k)), ub)` to fold
        // `MulLo(Const(cv), Const(k)) == Const(cv * k)` (catches contradictions like
        // `v_iter * 8 < 16 && v_iter == 2/3` in unrolled loops).
        let x_const_opt = match (dag.const_of(a), dag.const_of(b)) {
            (None, Some(cv)) => Some((a, b, cv, true)),
            (Some(cv), None) => Some((b, a, cv, false)),
            _ => None,
        };
        if let Some((x, cn, cv, fwd)) = x_const_opt {
            if matches!(dag.nodes.get(x as usize), Some(SymNode::Var(_))) {
                let mut mul_targets: Vec<(u16, u16, bool, u16, u64, u16, bool)> = Vec::new();
                for (si, st) in self.steps.iter().enumerate() {
                    let (m, ub, is_ult) = match st.out {
                        Constraint::Ult { a: ma, b: mb } => (ma, mb, true),
                        Constraint::Ule { a: ma, b: mb } => (ma, mb, false),
                        _ => continue,
                    };
                    if let Some(SymNode::MulLo {
                        signed,
                        w: Width::W64,
                        a: mx,
                        b: mkn,
                    }) = dag.nodes.get(m as usize).copied()
                    {
                        if mx == x {
                            if let Some(k) = dag.const_of(mkn) {
                                mul_targets.push((si as u16, m, signed, mkn, k, ub, is_ult));
                            }
                        }
                    }
                }
                if !mul_targets.is_empty() {
                    let eq_xc = if fwd {
                        Some(p_idx)
                    } else {
                        self.emit_eq_sym(dag, p_idx)
                    };
                    if let Some(eq_xc) = eq_xc {
                        for (si, m, signed, mkn, k, ub, is_ult) in mul_targets {
                            let mc = dag.mul_lo(Width::W64, signed, cn, mkn);
                            if let Some(eq_cong) = self.try_emit(
                                dag,
                                Constraint::Eq { a: m, b: mc },
                                ProofRule::Congruence {
                                    eq1: Some(eq_xc),
                                    eq2: None,
                                    eq3: None,
                                    feq: None,
                                },
                            ) {
                                let cprod = dag.const_u64(cv.wrapping_mul(k));
                                if let Some(eq_fold) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: mc, b: cprod },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                ) {
                                    if let Some(eq_m) = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: m, b: cprod },
                                        ProofRule::EqTrans {
                                            idx1: eq_cong,
                                            idx2: eq_fold,
                                        },
                                    ) {
                                        let out_c = if is_ult {
                                            Constraint::Ult { a: cprod, b: ub }
                                        } else {
                                            Constraint::Ule { a: cprod, b: ub }
                                        };
                                        let _ = self.try_emit(
                                            dag,
                                            out_c,
                                            ProofRule::SubstConstraint {
                                                c_idx: si,
                                                eq_idx: eq_m,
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
        let sub_const = match (
            dag.nodes.get(a as usize).copied(),
            dag.nodes.get(b as usize).copied(),
        ) {
            (
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w,
                    a: sx,
                    b: sy,
                    cf_in: AbsFlagPub::Const(false),
                }),
                Some(SymNode::Const(c)),
            )
            | (
                Some(SymNode::Const(c)),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w,
                    a: sx,
                    b: sy,
                    cf_in: AbsFlagPub::Const(false),
                }),
            ) => Some((w, sx, sy, c)),
            _ => None,
        };
        if let Some((w, sx, sy, c)) = sub_const {
            let wm = width_mask(w);
            if c != 0 {
                let _ = self.try_emit(
                    dag,
                    Constraint::Ne { a: sy, b: sx },
                    ProofRule::BitwiseShiftMul {
                        p1: Some(p_idx),
                        p2: None,
                    },
                );
                let _ = self.try_emit(
                    dag,
                    Constraint::Ule { a: sy, b: sx },
                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                );
            }
            if c > 1 && c <= 8 {
                for d in 1..c {
                    if c != (d & wm) {
                        let yd = dag.addr_offset(sy, d);
                        let _ = self.try_emit(
                            dag,
                            Constraint::Ne { a: yd, b: sx },
                            ProofRule::BitwiseShiftMul {
                                p1: Some(p_idx),
                                p2: None,
                            },
                        );
                    }
                }
            }
        }
    }

    pub(super) fn saturate_ne(
        &mut self,
        dag: &mut SymDag,
        p_idx: u16,
        a: u16,
        b: u16,
        const_0: u16,
        const_1: u16,
    ) {
        let _ = self.derive_ne_sub_const_step(dag, p_idx, a, b);
        if let Some((ax, eq_a_ax)) = self.try_prove_adc_zero_eq(dag, a) {
            let _ = self.try_emit(
                dag,
                Constraint::Ne { a: ax, b },
                ProofRule::SubstConstraint {
                    c_idx: p_idx,
                    eq_idx: eq_a_ax,
                },
            );
        }
        if let Some((bx, eq_b_bx)) = self.try_prove_adc_zero_eq(dag, b) {
            let _ = self.try_emit(
                dag,
                Constraint::Ne { a, b: bx },
                ProofRule::SubstConstraint {
                    c_idx: p_idx,
                    eq_idx: eq_b_bx,
                },
            );
        }
        let (ca, eq_a) = self.normalize_node(dag, a);
        let (cb, eq_b) = self.normalize_node(dag, b);
        if ca != a || cb != b {
            let _ =
                self.transport_binary_constraint(dag, p_idx, a, ca, eq_a, b, cb, eq_b, |x, y| {
                    Constraint::Ne { a: x, b: y }
                });
        }
        self.derive_from_eq_or_ne(dag, p_idx, false, a, b);
        // Reverse-scan loop guard: `Ne(Sub(Dec(x), i), u64::MAX)` (or `Sub(Sub(x, 1), i)` /
        // `Sub(AddrVal(x, -1), i)`) ==> `Ne(i, x)` (and if `Ule(i, x)`, `Ult(i, x)` and `Ule(i, Dec(x))`).
        for (sub_n, max_n, need_sym) in [(a, b, false), (b, a, true)] {
            if dag.const_of(max_n) != Some(u64::MAX) {
                continue;
            }
            let Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: dec_n,
                b: idx_n,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(sub_n as usize).copied()
            else {
                continue;
            };
            let base_x_opt = match dag.nodes.get(dec_n as usize).copied() {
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
            };
            let Some(base_x) = base_x_opt else {
                continue;
            };
            let ne_sub_max = if !need_sym {
                Some(p_idx)
            } else {
                self.try_emit(
                    dag,
                    Constraint::Ne { a: sub_n, b: max_n },
                    ProofRule::NeSym { idx: p_idx },
                )
            };
            if let Some(ne_sm) = ne_sub_max {
                let add_max_idx = dag.alu_val(Width::W64, AluOp::Add, max_n, idx_n);
                if let Some(ne_dec_add) = self.try_emit(
                    dag,
                    Constraint::Ne {
                        a: dec_n,
                        b: add_max_idx,
                    },
                    ProofRule::SubEqAddIff { p_idx: ne_sm },
                ) {
                    let sub_x_1 = dag.alu_val(Width::W64, AluOp::Sub, base_x, const_1);
                    let sub_idx_1 = dag.alu_val(Width::W64, AluOp::Sub, idx_n, const_1);
                    let ne_s1 = if dec_n == sub_x_1 {
                        Some(ne_dec_add)
                    } else if let Some(eq_d) = self.prove_eq(dag, dec_n, sub_x_1) {
                        self.try_emit(
                            dag,
                            Constraint::Ne {
                                a: sub_x_1,
                                b: add_max_idx,
                            },
                            ProofRule::SubstConstraint {
                                c_idx: ne_dec_add,
                                eq_idx: eq_d,
                            },
                        )
                    } else {
                        None
                    };
                    if let Some(ne_s1) = ne_s1 {
                        let eq_add_sub = self.prove_eq(dag, add_max_idx, sub_idx_1).or_else(|| {
                            let add_idx_max = dag.alu_val(Width::W64, AluOp::Add, idx_n, max_n);
                            let eq1 = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_max_idx,
                                    b: add_idx_max,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            )?;
                            let addr_m1 = dag.addr_offset(idx_n, u64::MAX);
                            let eq2 = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_idx_max,
                                    b: addr_m1,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            )?;
                            let eq3 = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: addr_m1,
                                    b: sub_idx_1,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            )?;
                            let eq12 = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_max_idx,
                                    b: addr_m1,
                                },
                                ProofRule::EqTrans {
                                    idx1: eq1,
                                    idx2: eq2,
                                },
                            )?;
                            self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_max_idx,
                                    b: sub_idx_1,
                                },
                                ProofRule::EqTrans {
                                    idx1: eq12,
                                    idx2: eq3,
                                },
                            )
                        });
                        if let Some(eq_as) = eq_add_sub {
                            if let Some(ne_subs) = self.try_emit(
                                dag,
                                Constraint::Ne {
                                    a: sub_x_1,
                                    b: sub_idx_1,
                                },
                                ProofRule::SubstConstraint {
                                    c_idx: ne_s1,
                                    eq_idx: eq_as,
                                },
                            ) {
                                let add_sub_1 =
                                    dag.alu_val(Width::W64, AluOp::Add, sub_idx_1, const_1);
                                if let Some(ne_x_add) = self.try_emit(
                                    dag,
                                    Constraint::Ne {
                                        a: base_x,
                                        b: add_sub_1,
                                    },
                                    ProofRule::SubEqAddIff { p_idx: ne_subs },
                                ) {
                                    if let Some(eq_c) = self.prove_eq(dag, add_sub_1, idx_n) {
                                        if let Some(ne_x_i) = self.try_emit(
                                            dag,
                                            Constraint::Ne {
                                                a: base_x,
                                                b: idx_n,
                                            },
                                            ProofRule::SubstConstraint {
                                                c_idx: ne_x_add,
                                                eq_idx: eq_c,
                                            },
                                        ) {
                                            if let Some(ne_i_x) = self.try_emit(
                                                dag,
                                                Constraint::Ne {
                                                    a: idx_n,
                                                    b: base_x,
                                                },
                                                ProofRule::NeSym { idx: ne_x_i },
                                            ) {
                                                if let Some(u_le) =
                                                    self.find_step(&Constraint::Ule {
                                                        a: idx_n,
                                                        b: base_x,
                                                    })
                                                {
                                                    if let Some(u_lt) = self.try_emit(
                                                        dag,
                                                        Constraint::Ult {
                                                            a: idx_n,
                                                            b: base_x,
                                                        },
                                                        ProofRule::OrderBasic {
                                                            p1: Some(u_le),
                                                            p2: Some(ne_i_x),
                                                        },
                                                    ) {
                                                        if let Some(u_pred) = self.try_emit(
                                                            dag,
                                                            Constraint::Ule {
                                                                a: idx_n,
                                                                b: sub_x_1,
                                                            },
                                                            ProofRule::SuccPredOrder {
                                                                p_idx: u_lt,
                                                                const_node: const_1,
                                                            },
                                                        ) {
                                                            if dec_n != sub_x_1 {
                                                                if let Some(eq_sd) = self
                                                                    .prove_eq(dag, sub_x_1, dec_n)
                                                                {
                                                                    let _ = self.try_emit(
                                                                                        dag,
                                                                                        Constraint::Ule {
                                                                                            a: idx_n,
                                                                                            b: dec_n,
                                                                                        },
                                                                                        ProofRule::SubstConstraint {
                                                                                            c_idx: u_pred,
                                                                                            eq_idx: eq_sd,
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
                        }
                    }
                }
            }
        }
        if b == const_0 {
            let _ = self.try_emit(
                dag,
                Constraint::Ult { a: const_0, b: a },
                ProofRule::OrderBasic {
                    p1: Some(p_idx),
                    p2: None,
                },
            );
        }
        for (x, y, need_sym) in [(a, b, false), (b, a, true)] {
            let u_xy_opt = self
                .find_step(&Constraint::Ule { a: x, b: y })
                .or_else(|| {
                    let pred = Self::addr_predecessor(dag, x)?;
                    let ult_s = self.find_step(&Constraint::Ult { a: pred, b: y })?;
                    self.emit_succ_pred_ule_lift(dag, ult_s, pred, x, y, const_1)
                })
                .or_else(|| {
                    let cy = dag.const_of(y)?;
                    if cy == u64::MAX {
                        return None;
                    }
                    let cp1 = dag.find(SymNode::Const(cy + 1))?;
                    let ult_s =
                        self.find_step(&Constraint::Ult { a: x, b: cp1 })
                            .or_else(|| {
                                if self.ult_by_lhs.contains_key(&x)
                                    && self.tight_const_max_of(dag, x).is_some_and(|m| m <= cy)
                                {
                                    self.prove_ult_depth(dag, x, cp1, 1)
                                } else {
                                    None
                                }
                            })?;
                    self.emit_ult_const_to_ule_pred(dag, ult_s, x, cp1, y)
                });
            if let Some(u_xy) = u_xy_opt {
                let ne_xy_opt = if !need_sym {
                    Some(p_idx)
                } else {
                    self.try_emit(
                        dag,
                        Constraint::Ne { a: x, b: y },
                        ProofRule::NeSym { idx: p_idx },
                    )
                };
                if let Some(ne_xy) = ne_xy_opt {
                    let _ = self.try_emit(
                        dag,
                        Constraint::Ult { a: x, b: y },
                        ProofRule::OrderBasic {
                            p1: Some(u_xy),
                            p2: Some(ne_xy),
                        },
                    );
                }
            }
        }
        let ite_pair = match (
            dag.nodes.get(a as usize).copied(),
            dag.nodes.get(b as usize).copied(),
        ) {
            (Some(SymNode::Ite { t_val, f_val, .. }), _) => Some((a, t_val, f_val, b, true)),
            (_, Some(SymNode::Ite { t_val, f_val, .. })) => Some((b, t_val, f_val, a, false)),
            _ => None,
        };
        if dag.const_of(b) == Some(0) {
            let cands: Vec<u16> = match dag.nodes.get(a as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    a: xa,
                    b: xb,
                    cf_in: AbsFlagPub::Const(false),
                    ..
                }) => vec![xa, xb],
                _ => vec![a],
            };
            for cand in cands {
                let ite_n = match dag.nodes.get(cand as usize).copied() {
                    Some(SymNode::PackBytes {
                        b0:
                            AbsBytePub::SymByte {
                                node: inner,
                                byte_idx: 0,
                            },
                        b1: AbsBytePub::Const(0),
                        b2: AbsBytePub::Const(0),
                        b3: AbsBytePub::Const(0),
                        b4: AbsBytePub::Const(0),
                        b5: AbsBytePub::Const(0),
                        b6: AbsBytePub::Const(0),
                        b7: AbsBytePub::Const(0),
                    }) => inner,
                    _ => cand,
                };
                let fn_c_opt = match dag.nodes.get(ite_n as usize).copied() {
                    Some(SymNode::Ite {
                        cond: AbsFlagPub::Sym(fn_c),
                        t_val,
                        f_val,
                    }) if dag.const_of(t_val) == Some(1) && dag.const_of(f_val) == Some(0) => {
                        Some(fn_c)
                    }
                    Some(SymNode::SetccVal {
                        cond: AbsFlagPub::Sym(fn_c),
                    }) => Some(fn_c),
                    _ => None,
                };
                if let Some(fn_c) = fn_c_opt {
                    let _ = self.try_emit(
                        dag,
                        Constraint::FlagEq {
                            flag_node: fn_c,
                            val: true,
                        },
                        ProofRule::BitwiseShiftMul {
                            p1: Some(p_idx),
                            p2: None,
                        },
                    );
                }
            }
        }
        if let Some((ite_n, t_val, f_val, other_n, ite_is_a)) = ite_pair {
            for arm_n in [t_val, f_val] {
                let _ = self.try_emit(
                    dag,
                    Constraint::Ule { a: ite_n, b: arm_n },
                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                );
            }
            if let Some(u_other_ite) = self.prove_ule_depth(dag, other_n, ite_n, 2) {
                let ne_other_ite = if ite_is_a {
                    self.try_emit(
                        dag,
                        Constraint::Ne {
                            a: other_n,
                            b: ite_n,
                        },
                        ProofRule::NeSym { idx: p_idx },
                    )
                } else {
                    Some(p_idx)
                };
                if let Some(ne_oi) = ne_other_ite {
                    let _ = self.try_emit(
                        dag,
                        Constraint::Ult {
                            a: other_n,
                            b: ite_n,
                        },
                        ProofRule::OrderBasic {
                            p1: Some(u_other_ite),
                            p2: Some(ne_oi),
                        },
                    );
                }
            }
        }
        // Factor `AddrVal(Some(MulLo(x, ck)), None, _, dq * ck)` into `MulLo(x + dq, ck)`
        // via `MulDistribConst` (`RingAddrId`) so `MulNeContrapos` below fires on
        // scaled loop counters (`r9' = MulLo(v_iter, 8) + 8 != 16 ==> v_iter + 1 != 2`).
        for &(side, other, side_is_lhs) in &[(a, b, true), (b, a, false)] {
            if let Some(SymNode::AddrVal {
                base: Some(m),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) = dag.nodes.get(side as usize).copied()
            {
                if disp != 0 {
                    if let Some(SymNode::MulLo {
                        signed,
                        w: Width::W64,
                        a: x,
                        b: kn,
                    }) = dag.nodes.get(m as usize).copied()
                    {
                        if let Some(ck) = dag.const_of(kn) {
                            let dq_opt = if ck > 0 && disp <= (1u64 << 30) && disp % ck == 0 {
                                Some(disp / ck)
                            } else {
                                let neg = 0u64.wrapping_sub(disp);
                                if ck > 0 && neg <= (1u64 << 30) && neg % ck == 0 {
                                    Some(0u64.wrapping_sub(neg / ck))
                                } else {
                                    None
                                }
                            };
                            if let Some(dq) = dq_opt {
                                let x_plus_dq = dag.addr_offset(x, dq);
                                let mul_xdq = dag.mul_lo(Width::W64, signed, x_plus_dq, kn);
                                if let Some(eq_ms) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: mul_xdq,
                                        b: side,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    if let Some(eq_sm) = self.emit_eq_sym(dag, eq_ms) {
                                        let ne_out = if side_is_lhs {
                                            Constraint::Ne {
                                                a: mul_xdq,
                                                b: other,
                                            }
                                        } else {
                                            Constraint::Ne {
                                                a: other,
                                                b: mul_xdq,
                                            }
                                        };
                                        let _ = self.try_emit(
                                            dag,
                                            ne_out,
                                            ProofRule::SubstConstraint {
                                                c_idx: p_idx,
                                                eq_idx: eq_sm,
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
        // Factor `And(W64/W32, x, !(ck - 1))` (and `PackBytes(And(W32, ...))`) against `Const` or `MulLo`
        // into `Ne(MulLo(false, W64, x >> sh, ck), other)` so `MulNeContrapos` / constant division fires.
        for &(side, other, side_is_lhs) in &[(a, b, true), (b, a, false)] {
            let other_ok = matches!(
                dag.nodes.get(other as usize),
                Some(SymNode::Const(_) | SymNode::MulLo { w: Width::W64, .. })
            );
            let side_ok = matches!(
                dag.nodes.get(side as usize),
                Some(
                    SymNode::AluVal {
                        bin_op: AluOp::And,
                        ..
                    } | SymNode::PackBytes {
                        b4: AbsBytePub::Const(0),
                        b5: AbsBytePub::Const(0),
                        b6: AbsBytePub::Const(0),
                        b7: AbsBytePub::Const(0),
                        ..
                    }
                )
            );
            if !other_ok || !side_ok {
                continue;
            }
            let (and_w64, eq_side_w64) = match self.prove_and_w32_to_w64_eq(dag, side, 2) {
                Some((w64_n, eq_st)) => (w64_n, Some(eq_st)),
                None => (side, None),
            };
            if let Some(SymNode::AluVal {
                bin_op: AluOp::And,
                w: Width::W64,
                a: x_and,
                b: m_n,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(and_w64 as usize).copied()
            {
                if let Some(cm) = dag.const_of(m_n) {
                    let low = !cm;
                    if let Some(ck) = low.checked_add(1) {
                        if ck.is_power_of_two() && (2..=64).contains(&ck) {
                            let sh = ck.trailing_zeros() as u64;
                            let sh_n = dag.const_u64(sh);
                            let q_n = dag.shift_val(Width::W64, ShiftOp::Shr, x_and, sh_n);
                            let k_n = dag.const_u64(ck);
                            let mul_q = dag.mul_lo(Width::W64, false, q_n, k_n);
                            if let Some(eq_mq_w64) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: mul_q,
                                    b: and_w64,
                                },
                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                            ) {
                                if let Some(eq_w64_mq) = self.emit_eq_sym(dag, eq_mq_w64) {
                                    if let Some(eq_side_mq) =
                                        self.chain_eq(dag, eq_side_w64, Some(eq_w64_mq))
                                    {
                                        let ne_out = if side_is_lhs {
                                            Constraint::Ne { a: mul_q, b: other }
                                        } else {
                                            Constraint::Ne { a: other, b: mul_q }
                                        };
                                        let _ = self.try_emit(
                                            dag,
                                            ne_out,
                                            ProofRule::SubstConstraint {
                                                c_idx: p_idx,
                                                eq_idx: eq_side_mq,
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
        self.saturate_scaled_mul_ne(dag, p_idx, a, b);
        self.saturate_neg_disp_ne(dag, p_idx, a, b);
        // `MulNeContrapos`: `Ne(MulLo(W64, a1, k), MulLo(W64, a2, k)) ==> Ne(a1, a2)`
        if let (
            Some(SymNode::MulLo {
                w: Width::W64,
                a: a1,
                b: b1,
                ..
            }),
            Some(SymNode::MulLo {
                w: Width::W64,
                a: a2,
                b: b2,
                ..
            }),
        ) = (
            dag.nodes.get(a as usize).copied(),
            dag.nodes.get(b as usize).copied(),
        ) {
            let same_b = b1 == b2
                || matches!(
                    (dag.const_of(b1), dag.const_of(b2)),
                    (Some(c1), Some(c2)) if c1 == c2
                );
            if same_b {
                let _ = self.try_emit(
                    dag,
                    Constraint::Ne { a: a1, b: a2 },
                    ProofRule::BitwiseShiftMul {
                        p1: Some(p_idx),
                        p2: None,
                    },
                );
            }
        }
        let mul_const_ne = match (
            dag.nodes.get(a as usize).copied(),
            dag.nodes.get(b as usize).copied(),
        ) {
            (
                Some(SymNode::MulLo {
                    w: Width::W64,
                    a: x,
                    b: kn,
                    ..
                }),
                Some(SymNode::Const(c_prod)),
            ) => dag.const_of(kn).map(|ck| (x, kn, ck, b, c_prod, true)),
            (
                Some(SymNode::Const(c_prod)),
                Some(SymNode::MulLo {
                    w: Width::W64,
                    a: x,
                    b: kn,
                    ..
                }),
            ) => dag.const_of(kn).map(|ck| (x, kn, ck, a, c_prod, false)),
            _ => None,
        };
        if let Some((x, kn, ck, prod_n, c_prod, mul_is_lhs)) = mul_const_ne {
            if ck > 0 && (c_prod % ck) == 0 {
                let cq = dag.const_u64(c_prod / ck);
                let mul_cq = dag.mul_lo(Width::W64, false, cq, kn);
                if let Some(eq_mc) = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: mul_cq,
                        b: prod_n,
                    },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                ) {
                    if let Some(eq_sym) = self.emit_eq_sym(dag, eq_mc) {
                        let ne_muls = if mul_is_lhs {
                            Constraint::Ne { a, b: mul_cq }
                        } else {
                            Constraint::Ne { a: mul_cq, b }
                        };
                        if let Some(s_ne_muls) = self.try_emit(
                            dag,
                            ne_muls,
                            ProofRule::SubstConstraint {
                                c_idx: p_idx,
                                eq_idx: eq_sym,
                            },
                        ) {
                            let ne_out = if mul_is_lhs {
                                Constraint::Ne { a: x, b: cq }
                            } else {
                                Constraint::Ne { a: cq, b: x }
                            };
                            let _ = self.try_emit(
                                dag,
                                ne_out,
                                ProofRule::BitwiseShiftMul {
                                    p1: Some(s_ne_muls),
                                    p2: None,
                                },
                            );
                        }
                    }
                }
            }
            // Also: if `x == DivQuot(lo, ck)` and `Ule(prod_n, mul_node)`, then
            // `prod_n < mul_node <= lo` ==> `Ult(prod_n, lo)` (e.g. `src_len >= 4`).
            if let Some(SymNode::DivQuot {
                signed: false,
                w: Width::W64,
                lo,
                hi,
                div,
            }) = dag.nodes.get(x as usize).copied()
            {
                if dag.const_of(hi) == Some(0) && dag.const_of(div) == Some(ck) {
                    let mul_n = if mul_is_lhs { a } else { b };
                    if let Some(u_pm) = self.prove_ule_depth(dag, prod_n, mul_n, 2) {
                        let ne_pm = if mul_is_lhs {
                            self.try_emit(
                                dag,
                                Constraint::Ne {
                                    a: prod_n,
                                    b: mul_n,
                                },
                                ProofRule::NeSym { idx: p_idx },
                            )
                        } else {
                            Some(p_idx)
                        };
                        if let Some(ne_s) = ne_pm {
                            if let Some(ult_pm) = self.try_emit(
                                dag,
                                Constraint::Ult {
                                    a: prod_n,
                                    b: mul_n,
                                },
                                ProofRule::OrderBasic {
                                    p1: Some(u_pm),
                                    p2: Some(ne_s),
                                },
                            ) {
                                if let Some(u_ml) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: mul_n, b: lo },
                                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                ) {
                                    let _ = self.try_emit(
                                        dag,
                                        Constraint::Ult { a: prod_n, b: lo },
                                        ProofRule::OrderBasic {
                                            p1: Some(ult_pm),
                                            p2: Some(u_ml),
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

    /// Alignment equality `Eq(And(W64, x, low), 0)` (`low = ck - 1`, `ck` power of two in `2..=64`):
    /// derive `Eq(MulLo(false, W64, Shr(x, sh), ck), x)` via `AndSplitSum` + `Congruence` +
    /// `RingAddrId` + `BitwiseShiftMul` and propagate into already-scanned `Ne` constraints so
    /// `MulNeContrapos` fires on `ck`-strided loops (e.g. 4x unrolled `be_slice_lt` in
    /// `rsa_modexp_u65537`).
    fn saturate_aligned_and_zero_eq(&mut self, dag: &mut SymDag, p_idx: u16, a: u16, b: u16) {
        if dag.const_of(b) != Some(0) {
            return;
        }
        let Some(SymNode::AluVal {
            bin_op: AluOp::And,
            w: Width::W64,
            a: x_and,
            b: low_n,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        else {
            return;
        };
        let Some(low) = dag.const_of(low_n) else {
            return;
        };
        let Some(ck) = low.checked_add(1) else {
            return;
        };
        if !ck.is_power_of_two() || !(2..=64).contains(&ck) {
            return;
        }
        let sh = ck.trailing_zeros() as u64;
        let hi_mask = dag.const_u64(!low);
        let and_hi = dag.alu_val(Width::W64, AluOp::And, x_and, hi_mask);
        let sum_split = dag.alu_val(Width::W64, AluOp::Add, and_hi, a);
        let sum_zero = dag.alu_val(Width::W64, AluOp::Add, and_hi, b);
        let sh_n = dag.const_u64(sh);
        let shr_x = dag.shift_val(Width::W64, ShiftOp::Shr, x_and, sh_n);
        let ck_n = dag.const_u64(ck);
        let mul_q = dag.mul_lo(Width::W64, false, shr_x, ck_n);
        let refl_hi = self.emit_eq_refl(dag, and_hi);
        let (Some(eq_split_x), Some(eq_split_zero), Some(eq_zero_hi), Some(eq_mq_hi)) = (
            self.try_emit(
                dag,
                Constraint::Eq {
                    a: sum_split,
                    b: x_and,
                },
                ProofRule::BitwiseShiftMul { p1: None, p2: None },
            ),
            self.try_emit(
                dag,
                Constraint::Eq {
                    a: sum_split,
                    b: sum_zero,
                },
                ProofRule::Congruence {
                    eq1: Some(refl_hi),
                    eq2: Some(p_idx),
                    eq3: None,
                    feq: None,
                },
            ),
            self.try_emit(
                dag,
                Constraint::Eq {
                    a: sum_zero,
                    b: and_hi,
                },
                ProofRule::RingAddrId { aux_node: None },
            ),
            self.try_emit(
                dag,
                Constraint::Eq {
                    a: mul_q,
                    b: and_hi,
                },
                ProofRule::BitwiseShiftMul { p1: None, p2: None },
            ),
        ) else {
            return;
        };
        let Some(eq_split_hi) = self.chain_eq(dag, Some(eq_split_zero), Some(eq_zero_hi)) else {
            return;
        };
        let Some(eq_hi_split) = self.emit_eq_sym(dag, eq_split_hi) else {
            return;
        };
        let Some(eq_hi_x) = self.chain_eq(dag, Some(eq_hi_split), Some(eq_split_x)) else {
            return;
        };
        let Some(eq_mq_x) = self.chain_eq(dag, Some(eq_mq_hi), Some(eq_hi_x)) else {
            return;
        };
        let Some(eq_x_mq) = self.emit_eq_sym(dag, eq_mq_x) else {
            return;
        };
        // Reverse wave-order: `Eq(And(x, ck-1), 0)` may arrive in wave 3 after earlier `Ne(x, ...)`
        // or `Ne(AddrVal(x, dq*ck), ...)` steps were already scanned.
        let ne_hits: Vec<(u16, u16, u16)> = self
            .steps
            .iter()
            .enumerate()
            .filter_map(|(si, st)| {
                if let Constraint::Ne { a: na, b: nb } = st.out {
                    Some((si as u16, na, nb))
                } else {
                    None
                }
            })
            .collect();
        for (ne_idx, na, nb) in ne_hits {
            for &(side, other, side_is_lhs) in &[(na, nb, true), (nb, na, false)] {
                if side == x_and {
                    let ne_out = if side_is_lhs {
                        Constraint::Ne { a: mul_q, b: other }
                    } else {
                        Constraint::Ne { a: other, b: mul_q }
                    };
                    let _ = self.try_emit(
                        dag,
                        ne_out,
                        ProofRule::SubstConstraint {
                            c_idx: ne_idx,
                            eq_idx: eq_x_mq,
                        },
                    );
                } else if let Some(SymNode::AddrVal {
                    base: Some(lb),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) = dag.nodes.get(side as usize).copied()
                {
                    let dq_opt = if lb == x_and && disp != 0 {
                        if disp <= 64 && disp % ck == 0 {
                            Some(disp / ck)
                        } else {
                            let neg = 0u64.wrapping_sub(disp);
                            if neg <= 64 && neg % ck == 0 {
                                Some(0u64.wrapping_sub(neg / ck))
                            } else {
                                None
                            }
                        }
                    } else {
                        None
                    };
                    if let Some(dq) = dq_opt {
                        let av_mq = dag.addr_offset(mul_q, disp);
                        let shr_dq = dag.addr_offset(shr_x, dq);
                        let mul_dq = dag.mul_lo(Width::W64, false, shr_dq, ck_n);
                        if let (Some(eq_av), Some(eq_mdq_av)) = (
                            self.try_emit(
                                dag,
                                Constraint::Eq { a: side, b: av_mq },
                                ProofRule::Congruence {
                                    eq1: Some(eq_x_mq),
                                    eq2: None,
                                    eq3: None,
                                    feq: None,
                                },
                            ),
                            self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: mul_dq,
                                    b: av_mq,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ),
                        ) {
                            if let Some(eq_av_mdq) = self.emit_eq_sym(dag, eq_mdq_av) {
                                if let Some(eq_s_mdq) =
                                    self.chain_eq(dag, Some(eq_av), Some(eq_av_mdq))
                                {
                                    let ne_out = if side_is_lhs {
                                        Constraint::Ne {
                                            a: mul_dq,
                                            b: other,
                                        }
                                    } else {
                                        Constraint::Ne {
                                            a: other,
                                            b: mul_dq,
                                        }
                                    };
                                    let _ = self.try_emit(
                                        dag,
                                        ne_out,
                                        ProofRule::SubstConstraint {
                                            c_idx: ne_idx,
                                            eq_idx: eq_s_mdq,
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

    /// Bridge `Var == Var` equalities into the `Ule` graph in both directions, and substitute
    /// `Eq(lhs, AddrVal(x, +disp))` (`0 < disp < 2^48`) into existing `Ule(lhs, ub)` constraints
    /// so offset bounds enter `ule_by_rhs[ub]` and trigger `emit_disp_sub_ub`.
    fn saturate_var_eq_bridges(&mut self, dag: &mut SymDag, p_idx: u16, a: u16, b: u16) {
        if a != b
            && matches!(dag.nodes.get(a as usize), Some(SymNode::Var(_)))
            && matches!(dag.nodes.get(b as usize), Some(SymNode::Var(_)))
        {
            let _ = self.try_emit(
                dag,
                Constraint::Ule { a, b },
                ProofRule::OrderBasic {
                    p1: Some(p_idx),
                    p2: None,
                },
            );
            if let Some(eq_sym) = self.emit_eq_sym(dag, p_idx) {
                let _ = self.try_emit(
                    dag,
                    Constraint::Ule { a: b, b: a },
                    ProofRule::OrderBasic {
                        p1: Some(eq_sym),
                        p2: None,
                    },
                );
            }
        }
        if self.steps.len() >= 2500 {
            return;
        }
        let is_pos_addr = |n: u16| {
            matches!(
                dag.nodes.get(n as usize),
                Some(SymNode::AddrVal {
                    base: Some(_),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) if *disp > 0 && *disp < (1u64 << 48)
            )
        };
        let is_bridge_lhs = |n: u16| {
            matches!(
                dag.nodes.get(n as usize),
                Some(
                    SymNode::Var(_)
                        | SymNode::AddrVal {
                            base: Some(_),
                            index: Some(_),
                            disp: 0,
                            mask: u64::MAX,
                            ..
                        }
                        | SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            cf_in: AbsFlagPub::Const(false),
                            ..
                        }
                )
            )
        };
        let var_addr_opt = if is_bridge_lhs(a) && is_pos_addr(b) {
            Some((a, b, true))
        } else if is_bridge_lhs(b) && is_pos_addr(a) {
            Some((b, a, false))
        } else {
            None
        };
        let Some((v_n, av_n, fwd)) = var_addr_opt else {
            return;
        };
        let ule_v_cands: Vec<(u16, u16)> = self
            .ule_by_lhs
            .get(&v_n)
            .into_iter()
            .flatten()
            .filter_map(|&si| match self.steps[si as usize].out {
                Constraint::Ule { a: ua, b: ub } if ua == v_n && ub != v_n && ub != av_n => {
                    Some((si, ub))
                }
                _ => None,
            })
            .take(8)
            .collect();
        if ule_v_cands.is_empty() {
            return;
        }
        let eq_v_av = if fwd {
            Some(p_idx)
        } else {
            self.emit_eq_sym(dag, p_idx)
        };
        if let Some(eq_v_av) = eq_v_av {
            for (si, ub) in ule_v_cands {
                let _ = self.try_emit(
                    dag,
                    Constraint::Ule { a: av_n, b: ub },
                    ProofRule::SubstConstraint {
                        c_idx: si,
                        eq_idx: eq_v_av,
                    },
                );
            }
        }
    }

    /// Rewrite aligned/scaled `Ne` operands (`side` vs `MulLo(_, W64, _, ck)` or 4-scaled
    /// `AddrVal`/`Shl`/`And(_, !3)`) into `MulLo` form so `MulNeContrapos` derives quotient `Ne`.
    fn saturate_scaled_mul_ne(&mut self, dag: &mut SymDag, p_idx: u16, a: u16, b: u16) {
        for &(side, other, side_is_lhs) in &[(a, b, true), (b, a, false)] {
            if let Some(SymNode::MulLo {
                w: Width::W64,
                b: k_n,
                ..
            }) = dag.nodes.get(other as usize).copied()
            {
                if let Some(ck) = dag.const_of(k_n) {
                    if ck.is_power_of_two() && (2..=64).contains(&ck) {
                        let sh = ck.trailing_zeros() as u64;
                        if let (Some(sh_n), Some(ck_n)) =
                            (dag.find(SymNode::Const(sh)), dag.find(SymNode::Const(ck)))
                        {
                            if let Some(shr_s) = dag.find(SymNode::ShiftVal {
                                sh_op: ShiftOp::Shr,
                                w: Width::W64,
                                a: side,
                                cnt: sh_n,
                            }) {
                                if let Some(mul_q) = dag.find(SymNode::MulLo {
                                    signed: false,
                                    w: Width::W64,
                                    a: shr_s,
                                    b: ck_n,
                                }) {
                                    if let Some(eq_side_mq) =
                                        self.find_step(&Constraint::Eq { a: side, b: mul_q })
                                    {
                                        let ne_out = if side_is_lhs {
                                            Constraint::Ne { a: mul_q, b: other }
                                        } else {
                                            Constraint::Ne { a: other, b: mul_q }
                                        };
                                        let _ = self.try_emit(
                                            dag,
                                            ne_out,
                                            ProofRule::SubstConstraint {
                                                c_idx: p_idx,
                                                eq_idx: eq_side_mq,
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
        for &(side, other, side_is_lhs) in &[(a, b, true), (b, a, false)] {
            let other_is_mul4 = match dag.nodes.get(other as usize).copied() {
                Some(SymNode::MulLo {
                    w: Width::W64,
                    b: kn,
                    ..
                }) => dag.const_of(kn) == Some(4),
                Some(SymNode::AddrVal {
                    base: Some(m),
                    index: None,
                    mask: u64::MAX,
                    ..
                }) => matches!(
                    dag.nodes.get(m as usize).copied(),
                    Some(SymNode::MulLo {
                        w: Width::W64,
                        b: kn,
                        ..
                    }) if dag.const_of(kn) == Some(4)
                ),
                _ => false,
            };
            if !other_is_mul4 {
                continue;
            }
            let eq_side_new: Option<(u16, u16)> = match dag.nodes.get(side as usize).copied() {
                Some(SymNode::AddrVal {
                    base: None,
                    index: Some(q),
                    scale: 4,
                    disp,
                    mask: u64::MAX,
                }) => {
                    let dq_opt = if disp == 0 {
                        Some(0u64)
                    } else if disp <= 64 && disp % 4 == 0 {
                        Some(disp / 4)
                    } else {
                        let neg = 0u64.wrapping_sub(disp);
                        if neg <= 64 && neg % 4 == 0 {
                            Some(0u64.wrapping_sub(neg / 4))
                        } else {
                            None
                        }
                    };
                    dq_opt.and_then(|dq| {
                        let q_adj = if dq == 0 { q } else { dag.addr_offset(q, dq) };
                        let c4 = dag.const_u64(4);
                        let mul_q = dag.mul_lo(Width::W64, false, q_adj, c4);
                        self.try_emit(
                            dag,
                            Constraint::Eq { a: side, b: mul_q },
                            ProofRule::RingAddrId { aux_node: None },
                        )
                        .map(|eq_s| (mul_q, eq_s))
                    })
                }
                Some(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shl,
                    w: Width::W64,
                    a: q,
                    cnt,
                }) if dag.const_of(cnt) == Some(2) => {
                    let c4 = dag.const_u64(4);
                    let mul_q = dag.mul_lo(Width::W64, false, q, c4);
                    self.try_emit(
                        dag,
                        Constraint::Eq { a: side, b: mul_q },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    )
                    .map(|eq_s| (mul_q, eq_s))
                }
                Some(SymNode::AddrVal {
                    base: Some(l_node),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) if disp != 0
                    && ((disp <= 64 && disp % 4 == 0)
                        || (0u64.wrapping_sub(disp) <= 64 && 0u64.wrapping_sub(disp) % 4 == 0)) =>
                {
                    let mut found = None;
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::And,
                        w: Width::W64,
                        a: ax,
                        b: m_n,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(l_node as usize).copied()
                    {
                        if dag.const_of(m_n) == Some(!3u64) {
                            let dq = if disp <= 64 {
                                disp / 4
                            } else {
                                0u64.wrapping_sub(0u64.wrapping_sub(disp) / 4)
                            };
                            let c2 = dag.const_u64(2);
                            let c4 = dag.const_u64(4);
                            let shr_ax = dag.shift_val(Width::W64, ShiftOp::Shr, ax, c2);
                            let mul_ax = dag.mul_lo(Width::W64, false, shr_ax, c4);
                            let av_mul = dag.addr_offset(mul_ax, disp);
                            let shr_dq = dag.addr_offset(shr_ax, dq);
                            let mul_dq = dag.mul_lo(Width::W64, false, shr_dq, c4);
                            if let (Some(eq_m_and), Some(eq_mdq_av)) = (
                                self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: mul_ax,
                                        b: l_node,
                                    },
                                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                ),
                                self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: mul_dq,
                                        b: av_mul,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ),
                            ) {
                                if let (Some(eq_and_m), Some(eq_av_mdq)) = (
                                    self.emit_eq_sym(dag, eq_m_and),
                                    self.emit_eq_sym(dag, eq_mdq_av),
                                ) {
                                    if let Some(eq_side_av) = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: side, b: av_mul },
                                        ProofRule::Congruence {
                                            eq1: Some(eq_and_m),
                                            eq2: None,
                                            eq3: None,
                                            feq: None,
                                        },
                                    ) {
                                        if let Some(eq_s) =
                                            self.chain_eq(dag, Some(eq_side_av), Some(eq_av_mdq))
                                        {
                                            found = Some((mul_dq, eq_s));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if found.is_none() {
                        if let (Some(c2), Some(c4)) =
                            (dag.find(SymNode::Const(2)), dag.find(SymNode::Const(4)))
                        {
                            if let Some(shr_l) = dag.find(SymNode::ShiftVal {
                                sh_op: ShiftOp::Shr,
                                w: Width::W64,
                                a: l_node,
                                cnt: c2,
                            }) {
                                if let Some(mul_l) = dag.find(SymNode::MulLo {
                                    signed: false,
                                    w: Width::W64,
                                    a: shr_l,
                                    b: c4,
                                }) {
                                    if let Some(eq_l_ml) = self.find_step(&Constraint::Eq {
                                        a: l_node,
                                        b: mul_l,
                                    }) {
                                        let new_av = dag.addr_offset(mul_l, disp);
                                        if let Some(eq_s) = self.try_emit(
                                            dag,
                                            Constraint::Eq { a: side, b: new_av },
                                            ProofRule::Congruence {
                                                eq1: Some(eq_l_ml),
                                                eq2: None,
                                                eq3: None,
                                                feq: None,
                                            },
                                        ) {
                                            found = Some((new_av, eq_s));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    found
                }
                _ => None,
            };
            if let Some((new_side, eq_s)) = eq_side_new {
                let ne_out = if side_is_lhs {
                    Constraint::Ne {
                        a: new_side,
                        b: other,
                    }
                } else {
                    Constraint::Ne {
                        a: other,
                        b: new_side,
                    }
                };
                let _ = self.try_emit(
                    dag,
                    ne_out,
                    ProofRule::SubstConstraint {
                        c_idx: p_idx,
                        eq_idx: eq_s,
                    },
                );
            }
        }
    }

    /// Shift small negative displacement on either side of `Ne(x, AddrVal(q, -j))` (`1 <= j <= 8`)
    /// to `Ne(AddrVal(x, j), q)` via `SubEqAddIff`, pairing with `Ule(AddrVal(x, j), q)` to derive
    /// `Ult(AddrVal(x, j), q)`.
    fn saturate_neg_disp_ne(&mut self, dag: &mut SymDag, p_idx: u16, a: u16, b: u16) {
        for &(x_side, q_side) in &[(a, b), (b, a)] {
            let Some(SymNode::AddrVal {
                base: Some(q_base),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) = dag.nodes.get(q_side as usize).copied()
            else {
                continue;
            };
            let j = 0u64.wrapping_sub(disp);
            if !(1..=8).contains(&j) {
                continue;
            }
            let j_n = dag.const_u64(j);
            let sub_qj = dag.alu_val(Width::W64, AluOp::Sub, q_base, j_n);
            let Some(eq_q) = self.prove_eq(dag, q_side, sub_qj) else {
                continue;
            };
            let ne_sub = if x_side == a {
                Constraint::Ne {
                    a: x_side,
                    b: sub_qj,
                }
            } else {
                Constraint::Ne {
                    a: sub_qj,
                    b: x_side,
                }
            };
            let Some(s_ne_sub) = self.try_emit(
                dag,
                ne_sub,
                ProofRule::SubstConstraint {
                    c_idx: p_idx,
                    eq_idx: eq_q,
                },
            ) else {
                continue;
            };
            let s_sub_lhs = if x_side == b {
                Some(s_ne_sub)
            } else {
                self.try_emit(
                    dag,
                    Constraint::Ne {
                        a: sub_qj,
                        b: x_side,
                    },
                    ProofRule::NeSym { idx: s_ne_sub },
                )
            };
            let Some(s_sl) = s_sub_lhs else {
                continue;
            };
            let add_xj = dag.alu_val(Width::W64, AluOp::Add, x_side, j_n);
            let Some(s_ne_a) = self.try_emit(
                dag,
                Constraint::Ne {
                    a: q_base,
                    b: add_xj,
                },
                ProofRule::SubEqAddIff { p_idx: s_sl },
            ) else {
                continue;
            };
            let av_xj = dag.addr_offset(x_side, j);
            let Some(eq_av) = self.try_emit(
                dag,
                Constraint::Eq {
                    a: add_xj,
                    b: av_xj,
                },
                ProofRule::RingAddrId { aux_node: None },
            ) else {
                continue;
            };
            if let Some(s_ne_q_av) = self.try_emit(
                dag,
                Constraint::Ne {
                    a: q_base,
                    b: av_xj,
                },
                ProofRule::SubstConstraint {
                    c_idx: s_ne_a,
                    eq_idx: eq_av,
                },
            ) {
                let _ = self.try_emit(
                    dag,
                    Constraint::Ne {
                        a: av_xj,
                        b: q_base,
                    },
                    ProofRule::NeSym { idx: s_ne_q_av },
                );
            }
        }
    }
}
