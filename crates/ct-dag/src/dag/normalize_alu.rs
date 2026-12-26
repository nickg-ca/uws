//! Canonical normalization rules for `SymNode::AluVal` nodes.

use super::{ProofCtx, SymDag, width_mask};
use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn normalize_alu_val(
        &mut self,
        dag: &mut SymDag,
        node: u16,
        bin_op: AluOp,
        w: Width,
        a: u16,
        b: u16,
        cf_in: AbsFlagPub,
    ) -> (u16, Option<u16>) {
        if w == Width::W64 && bin_op == AluOp::Add && cf_in == AbsFlagPub::Const(false) {
            let not_pair = match (
                dag.nodes.get(a as usize).copied(),
                dag.nodes.get(b as usize).copied(),
            ) {
                (
                    Some(SymNode::UnaryVal {
                        un_op: UnaryOp::Not,
                        w: Width::W64,
                        a: y,
                    }),
                    _,
                ) => Some((b, y)),
                (
                    _,
                    Some(SymNode::UnaryVal {
                        un_op: UnaryOp::Not,
                        w: Width::W64,
                        a: y,
                    }),
                ) => Some((a, y)),
                _ => None,
            };
            if let Some((x, y)) = not_pair {
                let sub_xy = dag.alu_val(Width::W64, AluOp::Sub, x, y);
                let sub_m1 = dag.addr_offset(sub_xy, u64::MAX);
                if let Some(st) = self.try_emit(
                    dag,
                    Constraint::Eq { a: node, b: sub_m1 },
                    ProofRule::RingAddrId { aux_node: None },
                ) {
                    let (fin, eq_fin) = self.normalize_node(dag, sub_m1);
                    return (fin, self.chain_eq(dag, Some(st), eq_fin));
                }
            }
            // `Add(x, Neg(y))` or `Add(Neg(y), x)` -> `Sub(x, y)` via
            // `RingAddrId { aux_node: Some(x) }` through `Neg(Sub(y, x))`
            // (e.g. `decode_der_integer_32 @ 0x1400458b9`: `0x48(%rsp, -val_len, 1)`).
            let neg_pair = match (
                dag.nodes.get(a as usize).copied(),
                dag.nodes.get(b as usize).copied(),
            ) {
                (
                    Some(SymNode::UnaryVal {
                        un_op: UnaryOp::Neg,
                        w: Width::W64,
                        a: y,
                    }),
                    _,
                ) if dag.const_of(b) != Some(0) => Some((b, y)),
                (
                    _,
                    Some(SymNode::UnaryVal {
                        un_op: UnaryOp::Neg,
                        w: Width::W64,
                        a: y,
                    }),
                ) if dag.const_of(a) != Some(0) => Some((a, y)),
                _ => None,
            };
            if let Some((x, y)) = neg_pair {
                let sub_xy = dag.alu_val(Width::W64, AluOp::Sub, x, y);
                let sub_yx = dag.alu_val(Width::W64, AluOp::Sub, y, x);
                let neg_yx = dag.unary_val(Width::W64, UnaryOp::Neg, sub_yx);
                if let (Some(eq1), Some(eq2)) = (
                    self.try_emit(
                        dag,
                        Constraint::Eq { a: node, b: neg_yx },
                        ProofRule::RingAddrId { aux_node: Some(x) },
                    ),
                    self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: sub_xy,
                            b: neg_yx,
                        },
                        ProofRule::RingAddrId { aux_node: Some(x) },
                    ),
                ) {
                    if let Some(eq2_sym) = self.emit_eq_sym(dag, eq2) {
                        if let Some(st) = self.chain_eq(dag, Some(eq1), Some(eq2_sym)) {
                            let (fin, eq_fin) = self.normalize_node(dag, sub_xy);
                            return (fin, self.chain_eq(dag, Some(st), eq_fin));
                        }
                    }
                }
            }
        }
        let mut cur_node = node;
        let mut cur_eq: Option<u16> = None;

        let (ca, eq_a) = self.normalize_node(dag, a);
        let (cb, eq_b) = self.normalize_node(dag, b);
        if eq_a.is_some() || eq_b.is_some() {
            let rebuilt = dag.alu_val_cf(w, bin_op, ca, cb, cf_in);
            if rebuilt != cur_node {
                let e1 = eq_a.unwrap_or_else(|| self.emit_eq_refl(dag, a));
                let e2 = eq_b.unwrap_or_else(|| self.emit_eq_refl(dag, b));
                if let Some(st) = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: cur_node,
                        b: rebuilt,
                    },
                    ProofRule::Congruence {
                        eq1: Some(e1),
                        eq2: Some(e2),
                        eq3: None,
                        feq: None,
                    },
                ) {
                    cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                    cur_node = rebuilt;
                }
            }
        }

        if cf_in != AbsFlagPub::Const(false) {
            return (cur_node, cur_eq);
        }

        if let (Some(_), Some(_)) = (dag.const_of(ca), dag.const_of(cb)) {
            if let Some(cv) = dag.eval_ground_u64(cur_node) {
                let cn = dag.const_u64(cv);
                if let Some(st) = self.try_emit(
                    dag,
                    Constraint::Eq { a: cur_node, b: cn },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                ) {
                    return (cn, self.chain_eq(dag, cur_eq, Some(st)));
                }
            }
        }

        if w == Width::W64 {
            match bin_op {
                AluOp::Add => {
                    fn right_assoc_addrval_add(
                        ctx: &mut ProofCtx,
                        dag: &mut SymDag,
                        cur_node: u16,
                        cur_eq: Option<u16>,
                        ca: u16,
                        cb: u16,
                        x: u16,
                        y: u16,
                        yz: u16,
                    ) -> Option<(u16, Option<u16>)> {
                        let alu_xy = dag.alu_val(Width::W64, AluOp::Add, x, y);
                        let assoc_rhs = dag.alu_val(Width::W64, AluOp::Add, x, yz);
                        let mid = dag.alu_val(Width::W64, AluOp::Add, alu_xy, cb);
                        let eq_ca = ctx
                            .try_emit(
                                dag,
                                Constraint::Eq { a: ca, b: alu_xy },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                            .or_else(|| {
                                ctx.try_emit(
                                    dag,
                                    Constraint::Eq { a: alu_xy, b: ca },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|eq_rev| ctx.emit_eq_sym(dag, eq_rev))
                            })?;
                        let eq_cong = ctx.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: mid,
                            },
                            ProofRule::Congruence {
                                eq1: Some(eq_ca),
                                eq2: None,
                                eq3: None,
                                feq: None,
                            },
                        )?;
                        let eq_assoc = ctx.try_emit(
                            dag,
                            Constraint::Eq {
                                a: mid,
                                b: assoc_rhs,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        )?;
                        let st = ctx.chain_eq(dag, Some(eq_cong), Some(eq_assoc))?;
                        let chained = ctx.chain_eq(dag, cur_eq, Some(st));
                        let (fin, eq_fin) = ctx.normalize_node(dag, assoc_rhs);
                        Some((fin, ctx.chain_eq(dag, chained, eq_fin)))
                    }
                    if let Some(c_val) = dag.const_of(cb) {
                        if c_val != 0 {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: x,
                                b: y,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(ca as usize).copied()
                            {
                                let yz = dag.addr_offset(y, c_val);
                                let assoc_rhs = dag.alu_val(Width::W64, AluOp::Add, x, yz);
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: assoc_rhs,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    let chained = self.chain_eq(dag, cur_eq, Some(st));
                                    let (fin, eq_fin) = self.normalize_node(dag, assoc_rhs);
                                    return (fin, self.chain_eq(dag, chained, eq_fin));
                                }
                            } else if let Some(SymNode::AddrVal {
                                base: Some(x),
                                index: Some(y),
                                scale: 1,
                                disp: 0,
                                mask: u64::MAX,
                            }) = dag.nodes.get(ca as usize).copied()
                            {
                                let yz = dag.addr_offset(y, c_val);
                                if let Some(res) = right_assoc_addrval_add(
                                    self, dag, cur_node, cur_eq, ca, cb, x, y, yz,
                                ) {
                                    return res;
                                }
                            }
                        }
                        let target = if c_val == 0 {
                            ca
                        } else {
                            dag.addr_offset(ca, c_val)
                        };
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: target,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            let chained = self.chain_eq(dag, cur_eq, Some(st));
                            let (fin, eq_fin) = self.normalize_node(dag, target);
                            return (fin, self.chain_eq(dag, chained, eq_fin));
                        }
                    } else if let Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: x,
                        b: y,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(ca as usize).copied()
                    {
                        let yz = dag.alu_val(Width::W64, AluOp::Add, y, cb);
                        let assoc_rhs = dag.alu_val(Width::W64, AluOp::Add, x, yz);
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: assoc_rhs,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            let chained = self.chain_eq(dag, cur_eq, Some(st));
                            let (fin, eq_fin) = self.normalize_node(dag, assoc_rhs);
                            return (fin, self.chain_eq(dag, chained, eq_fin));
                        }
                    } else if let Some(SymNode::AddrVal {
                        base: Some(x),
                        index: Some(y),
                        scale: 1,
                        disp: 0,
                        mask: u64::MAX,
                    }) = dag.nodes.get(ca as usize).copied()
                    {
                        let yz = dag.alu_val(Width::W64, AluOp::Add, y, cb);
                        if let Some(res) =
                            right_assoc_addrval_add(self, dag, cur_node, cur_eq, ca, cb, x, y, yz)
                        {
                            return res;
                        }
                    }
                    if let Some(c_val) = dag.const_of(ca) {
                        let target = if c_val == 0 {
                            cb
                        } else {
                            dag.addr_offset(cb, c_val)
                        };
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: target,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            let chained = self.chain_eq(dag, cur_eq, Some(st));
                            let (fin, eq_fin) = self.normalize_node(dag, target);
                            return (fin, self.chain_eq(dag, chained, eq_fin));
                        }
                    }
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: x,
                        b: y,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(ca as usize).copied()
                    {
                        if y == cb {
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Eq { a: cur_node, b: x },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                return (x, self.chain_eq(dag, cur_eq, Some(st)));
                            }
                        }
                    }
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: x,
                        b: y,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(cb as usize).copied()
                    {
                        if y == ca {
                            let comm = dag.alu_val(Width::W64, AluOp::Add, cb, ca);
                            if let Some(s_comm) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: cur_node,
                                    b: comm,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                if let Some(s_cancel) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: comm, b: x },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    let s12 = self.chain_eq(dag, Some(s_comm), Some(s_cancel));
                                    return (x, self.chain_eq(dag, cur_eq, s12));
                                }
                            }
                        }
                    }
                    // Telescoping `Sub` cancellation:
                    // `Add(Sub(z, x), Sub(x, y)) == Sub(z, y)` (and commuted), e.g.
                    // `decode_der_integer_32`: `(ilen - v_iter) + (31 - ilen) == 31 - v_iter`.
                    if let (
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: x1,
                            b: y1,
                            cf_in: AbsFlagPub::Const(false),
                        }),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: x2,
                            b: y2,
                            cf_in: AbsFlagPub::Const(false),
                        }),
                    ) = (
                        dag.nodes.get(ca as usize).copied(),
                        dag.nodes.get(cb as usize).copied(),
                    ) {
                        let tele_opt = if y1 == x2 {
                            Some((ca, x1, y1, y2, false))
                        } else if x1 == y2 {
                            Some((cb, x2, y2, y1, true))
                        } else {
                            None
                        };
                        if let Some((sub_zx, z, x, y, need_swap)) = tele_opt {
                            let sub_xy = if need_swap { ca } else { cb };
                            let (ord_n, eq_ord) = if need_swap {
                                let swapped = dag.alu_val(Width::W64, AluOp::Add, sub_zx, sub_xy);
                                let s = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: swapped,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                );
                                (swapped, s)
                            } else {
                                (cur_node, None)
                            };
                            if !need_swap || eq_ord.is_some() {
                                let add_zxx = dag.alu_val(Width::W64, AluOp::Add, sub_zx, x);
                                let sub_add = dag.alu_val(Width::W64, AluOp::Sub, add_zxx, y);
                                let target = dag.alu_val(Width::W64, AluOp::Sub, z, y);
                                let refl_y = self.emit_eq_refl(dag, y);
                                if let (Some(eq_assoc), Some(eq_cancel)) = (
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: sub_add,
                                            b: ord_n,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ),
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq { a: add_zxx, b: z },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ),
                                ) {
                                    if let (Some(eq_ord_sub), Some(eq_cong)) = (
                                        self.emit_eq_sym(dag, eq_assoc),
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: sub_add,
                                                b: target,
                                            },
                                            ProofRule::Congruence {
                                                eq1: Some(eq_cancel),
                                                eq2: Some(refl_y),
                                                eq3: None,
                                                feq: None,
                                            },
                                        ),
                                    ) {
                                        let s12 = self.chain_eq(dag, eq_ord, Some(eq_ord_sub));
                                        let s123 = self.chain_eq(dag, s12, Some(eq_cong));
                                        let chained = self.chain_eq(dag, cur_eq, s123);
                                        let (fin, eq_fin) = self.normalize_node(dag, target);
                                        return (fin, self.chain_eq(dag, chained, eq_fin));
                                    }
                                }
                            }
                        }
                    }
                    if let Some(SymNode::AddrVal {
                        base: Some(sb),
                        index: None,
                        disp: sd,
                        mask: u64::MAX,
                        ..
                    }) = dag.nodes.get(cb as usize).copied()
                    {
                        if sd != 0 {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: x,
                                b: y,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(sb as usize).copied()
                            {
                                if y == ca {
                                    let c_sd = dag.const_u64(sd);
                                    let sb_add = dag.alu_val(Width::W64, AluOp::Add, sb, c_sd);
                                    if let Some(s_add_cb) = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: sb_add, b: cb },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        if let Some(s_cb_add) = self.emit_eq_sym(dag, s_add_cb) {
                                            let rca = self.emit_eq_refl(dag, ca);
                                            let ca_sb_add =
                                                dag.alu_val(Width::W64, AluOp::Add, ca, sb_add);
                                            if let Some(s_cong1) = self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: cur_node,
                                                    b: ca_sb_add,
                                                },
                                                ProofRule::Congruence {
                                                    eq1: Some(rca),
                                                    eq2: Some(s_cb_add),
                                                    eq3: None,
                                                    feq: None,
                                                },
                                            ) {
                                                let ca_sb =
                                                    dag.alu_val(Width::W64, AluOp::Add, ca, sb);
                                                let left_n = dag.alu_val(
                                                    Width::W64,
                                                    AluOp::Add,
                                                    ca_sb,
                                                    c_sd,
                                                );
                                                if let Some(s_assoc_fwd) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq {
                                                        a: left_n,
                                                        b: ca_sb_add,
                                                    },
                                                    ProofRule::RingAddrId { aux_node: None },
                                                ) {
                                                    if let Some(s_assoc) =
                                                        self.emit_eq_sym(dag, s_assoc_fwd)
                                                    {
                                                        let sb_ca = dag.alu_val(
                                                            Width::W64,
                                                            AluOp::Add,
                                                            sb,
                                                            ca,
                                                        );
                                                        let s_cancel = self
                                                            .try_emit(
                                                                dag,
                                                                Constraint::Eq {
                                                                    a: ca_sb,
                                                                    b: sb_ca,
                                                                },
                                                                ProofRule::RingAddrId {
                                                                    aux_node: None,
                                                                },
                                                            )
                                                            .and_then(|sc1| {
                                                                let sc2 = self.try_emit(
                                                                    dag,
                                                                    Constraint::Eq {
                                                                        a: sb_ca,
                                                                        b: x,
                                                                    },
                                                                    ProofRule::RingAddrId {
                                                                        aux_node: None,
                                                                    },
                                                                )?;
                                                                self.chain_eq(
                                                                    dag,
                                                                    Some(sc1),
                                                                    Some(sc2),
                                                                )
                                                            });
                                                        if let Some(s_cancel) = s_cancel {
                                                            let rsd = self.emit_eq_refl(dag, c_sd);
                                                            let x_add_sd = dag.alu_val(
                                                                Width::W64,
                                                                AluOp::Add,
                                                                x,
                                                                c_sd,
                                                            );
                                                            if let Some(s_cong2) = self.try_emit(
                                                                dag,
                                                                Constraint::Eq {
                                                                    a: left_n,
                                                                    b: x_add_sd,
                                                                },
                                                                ProofRule::Congruence {
                                                                    eq1: Some(s_cancel),
                                                                    eq2: Some(rsd),
                                                                    eq3: None,
                                                                    feq: None,
                                                                },
                                                            ) {
                                                                let (fin, eq_fin) = self
                                                                    .normalize_node(dag, x_add_sd);
                                                                let s0 = self.chain_eq(
                                                                    dag,
                                                                    cur_eq,
                                                                    Some(s_cong1),
                                                                );
                                                                let s1 = self.chain_eq(
                                                                    dag,
                                                                    s0,
                                                                    Some(s_assoc),
                                                                );
                                                                let s2 = self.chain_eq(
                                                                    dag,
                                                                    s1,
                                                                    Some(s_cong2),
                                                                );
                                                                return (
                                                                    fin,
                                                                    self.chain_eq(dag, s2, eq_fin),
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
                    // Right-associated `Add(ca, Add(y, Sub(w, p)))` where `Add(ca, y) == p` -> `w`!
                    // (Handles nested sub-slice base reconstruction `rx.base + (dyn_off1 + (ev_ptr2 - ev_ptr1)) == ev_ptr2`.)
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: ry,
                        b: rz,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(cb as usize).copied()
                    {
                        // `Add(ca, Add(Sub(rw, ca), other))` or `Add(ca, Add(other, Sub(rw, ca)))` -> `Add(rw, other)`.
                        let cancel_pair = match (
                            dag.nodes.get(ry as usize).copied(),
                            dag.nodes.get(rz as usize).copied(),
                        ) {
                            (
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: rw,
                                    b: rp,
                                    cf_in: AbsFlagPub::Const(false),
                                }),
                                _,
                            ) if rp == ca => Some((ry, rw, rz, false)),
                            (
                                _,
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: rw,
                                    b: rp,
                                    cf_in: AbsFlagPub::Const(false),
                                }),
                            ) if rp == ca => Some((rz, rw, ry, true)),
                            _ => None,
                        };
                        if let Some((sub_n, rw, other, need_swap)) = cancel_pair {
                            let (step_swap_opt, ord_node) = if need_swap {
                                let cb_sw = dag.alu_val(Width::W64, AluOp::Add, sub_n, other);
                                let ord_n = dag.alu_val(Width::W64, AluOp::Add, ca, cb_sw);
                                let s_cb = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: cb, b: cb_sw },
                                    ProofRule::RingAddrId { aux_node: None },
                                );
                                let s_cong = s_cb.and_then(|scb| {
                                    let rca = self.emit_eq_refl(dag, ca);
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: cur_node,
                                            b: ord_n,
                                        },
                                        ProofRule::Congruence {
                                            eq1: Some(rca),
                                            eq2: Some(scb),
                                            eq3: None,
                                            feq: None,
                                        },
                                    )
                                });
                                (s_cong, ord_n)
                            } else {
                                (None, cur_node)
                            };
                            if !need_swap || step_swap_opt.is_some() {
                                let ca_sub = dag.alu_val(Width::W64, AluOp::Add, ca, sub_n);
                                let left_n = dag.alu_val(Width::W64, AluOp::Add, ca_sub, other);
                                let res_n = dag.alu_val(Width::W64, AluOp::Add, rw, other);
                                if let Some(s_assoc_rev) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: left_n,
                                        b: ord_node,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    if let Some(s_assoc) = self.emit_eq_sym(dag, s_assoc_rev) {
                                        let sub_ca = dag.alu_val(Width::W64, AluOp::Add, sub_n, ca);
                                        let s_cancel = self
                                            .try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: ca_sub,
                                                    b: sub_ca,
                                                },
                                                ProofRule::RingAddrId { aux_node: None },
                                            )
                                            .and_then(|sc1| {
                                                let sc2 = self.try_emit(
                                                    dag,
                                                    Constraint::Eq { a: sub_ca, b: rw },
                                                    ProofRule::RingAddrId { aux_node: None },
                                                )?;
                                                self.chain_eq(dag, Some(sc1), Some(sc2))
                                            });
                                        if let Some(s_cancel) = s_cancel {
                                            let roth = self.emit_eq_refl(dag, other);
                                            if let Some(s_cong) = self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: left_n,
                                                    b: res_n,
                                                },
                                                ProofRule::Congruence {
                                                    eq1: Some(s_cancel),
                                                    eq2: Some(roth),
                                                    eq3: None,
                                                    feq: None,
                                                },
                                            ) {
                                                let s01 = self.chain_eq(dag, cur_eq, step_swap_opt);
                                                let s02 = self.chain_eq(dag, s01, Some(s_assoc));
                                                let s03 = self.chain_eq(dag, s02, Some(s_cong));
                                                let (fin, eq_fin) = self.normalize_node(dag, res_n);
                                                return (fin, self.chain_eq(dag, s03, eq_fin));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let rz_sub_opt = match dag.nodes.get(rz as usize).copied() {
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: _rw,
                                b: rp,
                                cf_in: AbsFlagPub::Const(false),
                            }) => Some((rz, rp, 0u64)),
                            Some(SymNode::AddrVal {
                                base: Some(rz0),
                                index: None,
                                disp: rz_d,
                                mask: u64::MAX,
                                ..
                            }) => match dag.nodes.get(rz0 as usize).copied() {
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: _rw,
                                    b: rp,
                                    cf_in: AbsFlagPub::Const(false),
                                }) => Some((rz0, rp, rz_d)),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some((z_sub, rp, rz_d)) = rz_sub_opt {
                            let rpd = if rz_d == 0 {
                                0u64
                            } else {
                                match dag.nodes.get(rp as usize).copied() {
                                    Some(SymNode::AddrVal {
                                        disp,
                                        mask: u64::MAX,
                                        ..
                                    }) => disp,
                                    _ => rz_d,
                                }
                            };
                            let rem_d = rz_d.wrapping_sub(rpd);
                            let y_disp = if rpd == 0 {
                                ry
                            } else {
                                dag.addr_offset(ry, rpd)
                            };
                            let z_term = if rem_d == 0 {
                                z_sub
                            } else {
                                dag.addr_offset(z_sub, rem_d)
                            };
                            let xy = dag.alu_val(Width::W64, AluOp::Add, ca, y_disp);
                            if let Some(s_xy_p) = self.prove_eq(dag, xy, rp) {
                                let cb_re = if y_disp == ry && z_term == rz {
                                    cb
                                } else {
                                    dag.alu_val(Width::W64, AluOp::Add, y_disp, z_term)
                                };
                                let cur_re_opt = if cb_re == cb {
                                    Some((cur_node, None))
                                } else {
                                    self.prove_eq(dag, cb, cb_re).and_then(|s_cb| {
                                        let rca = self.emit_eq_refl(dag, ca);
                                        let cn_re = dag.alu_val(Width::W64, AluOp::Add, ca, cb_re);
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: cur_node,
                                                b: cn_re,
                                            },
                                            ProofRule::Congruence {
                                                eq1: Some(rca),
                                                eq2: Some(s_cb),
                                                eq3: None,
                                                feq: None,
                                            },
                                        )
                                        .map(|s| (cn_re, Some(s)))
                                    })
                                };
                                if let Some((cur_re, s_cur_re)) = cur_re_opt {
                                    let lhs_assoc = dag.alu_val(Width::W64, AluOp::Add, xy, z_term);
                                    if let Some(s_assoc_fwd) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: lhs_assoc,
                                            b: cur_re,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        if let Some(s_assoc) = self.emit_eq_sym(dag, s_assoc_fwd) {
                                            let s_zt = self.emit_eq_refl(dag, z_term);
                                            let p_zt =
                                                dag.alu_val(Width::W64, AluOp::Add, rp, z_term);
                                            if let Some(s_cong) = self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: lhs_assoc,
                                                    b: p_zt,
                                                },
                                                ProofRule::Congruence {
                                                    eq1: Some(s_xy_p),
                                                    eq2: Some(s_zt),
                                                    eq3: None,
                                                    feq: None,
                                                },
                                            ) {
                                                let (fin, eq_fin) = self.normalize_node(dag, p_zt);
                                                let s0 = self.chain_eq(dag, cur_eq, s_cur_re);
                                                let s1 = self.chain_eq(dag, s0, Some(s_assoc));
                                                let s2 = self.chain_eq(dag, s1, Some(s_cong));
                                                return (fin, self.chain_eq(dag, s2, eq_fin));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // Right-associated `Add(ca, AddrVal(ry, rz, 1, rd, MAX))` where one of
                    // `(ry, rz)` is `Sub(rw, rp)` and `ca + other + rpd == rp`:
                    // simplifies to `rw` (when `rd == rpd`) or `AddrVal(rw, rd - rpd)`.
                    if let Some(SymNode::AddrVal {
                        base: Some(ab),
                        index: Some(aix),
                        scale: 1,
                        disp: rd,
                        mask: u64::MAX,
                    }) = dag.nodes.get(cb as usize).copied()
                    {
                        let sub_match = match (
                            dag.nodes.get(aix as usize).copied(),
                            dag.nodes.get(ab as usize).copied(),
                        ) {
                            (
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: _rw,
                                    b: rp,
                                    cf_in: AbsFlagPub::Const(false),
                                }),
                                _,
                            ) => Some((ab, aix, rp)),
                            (
                                _,
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: _rw,
                                    b: rp,
                                    cf_in: AbsFlagPub::Const(false),
                                }),
                            ) => Some((aix, ab, rp)),
                            _ => None,
                        };
                        if let Some((y_part, z_sub, rp)) = sub_match {
                            let rpd_opt = match dag.nodes.get(rp as usize).copied() {
                                Some(SymNode::AddrVal {
                                    base: Some(rpb),
                                    index: Some(rpix),
                                    scale: 1,
                                    disp: rpd,
                                    mask: u64::MAX,
                                }) if (rpb == ca && rpix == y_part)
                                    || (rpb == y_part && rpix == ca) =>
                                {
                                    Some(rpd)
                                }
                                _ => Some(rd),
                            };
                            if let Some(rpd) = rpd_opt {
                                let rem_d = rd.wrapping_sub(rpd);
                                let y_disp = if rpd == 0 {
                                    y_part
                                } else {
                                    dag.addr_offset(y_part, rpd)
                                };
                                let xy = dag.alu_val(Width::W64, AluOp::Add, ca, y_disp);
                                if let Some(s_xy_p) = self.prove_eq(dag, xy, rp) {
                                    let z_term = if rem_d == 0 {
                                        z_sub
                                    } else {
                                        dag.addr_offset(z_sub, rem_d)
                                    };
                                    let cb_alu =
                                        dag.alu_val(Width::W64, AluOp::Add, y_disp, z_term);
                                    if let Some(s_cb_alu) = self.prove_eq(dag, cb, cb_alu) {
                                        let rca = self.emit_eq_refl(dag, ca);
                                        let cur_alu =
                                            dag.alu_val(Width::W64, AluOp::Add, ca, cb_alu);
                                        if let Some(s_cur_alu) = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: cur_node,
                                                b: cur_alu,
                                            },
                                            ProofRule::Congruence {
                                                eq1: Some(rca),
                                                eq2: Some(s_cb_alu),
                                                eq3: None,
                                                feq: None,
                                            },
                                        ) {
                                            let lhs_assoc =
                                                dag.alu_val(Width::W64, AluOp::Add, xy, z_term);
                                            if let Some(s_assoc_fwd) = self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: lhs_assoc,
                                                    b: cur_alu,
                                                },
                                                ProofRule::RingAddrId { aux_node: None },
                                            ) {
                                                if let Some(s_assoc) =
                                                    self.emit_eq_sym(dag, s_assoc_fwd)
                                                {
                                                    let s_zt = self.emit_eq_refl(dag, z_term);
                                                    let p_zt = dag.alu_val(
                                                        Width::W64,
                                                        AluOp::Add,
                                                        rp,
                                                        z_term,
                                                    );
                                                    if let Some(s_cong) = self.try_emit(
                                                        dag,
                                                        Constraint::Eq {
                                                            a: lhs_assoc,
                                                            b: p_zt,
                                                        },
                                                        ProofRule::Congruence {
                                                            eq1: Some(s_xy_p),
                                                            eq2: Some(s_zt),
                                                            eq3: None,
                                                            feq: None,
                                                        },
                                                    ) {
                                                        let (fin, eq_fin) =
                                                            self.normalize_node(dag, p_zt);
                                                        let s1 = self.chain_eq(
                                                            dag,
                                                            cur_eq,
                                                            Some(s_cur_alu),
                                                        );
                                                        let s2 =
                                                            self.chain_eq(dag, s1, Some(s_assoc));
                                                        let s3 =
                                                            self.chain_eq(dag, s2, Some(s_cong));
                                                        return (
                                                            fin,
                                                            self.chain_eq(dag, s3, eq_fin),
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
                    if let (
                        Some(SymNode::AluVal {
                            bin_op: AluOp::And,
                            w: Width::W64,
                            a: x1,
                            b: m1,
                            cf_in: AbsFlagPub::Const(false),
                        }),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::And,
                            w: Width::W64,
                            a: x2,
                            b: m2,
                            cf_in: AbsFlagPub::Const(false),
                        }),
                    ) = (
                        dag.nodes.get(ca as usize).copied(),
                        dag.nodes.get(cb as usize).copied(),
                    ) {
                        if x1 == x2 {
                            if let (Some(cm1), Some(cm2)) = (dag.const_of(m1), dag.const_of(m2)) {
                                if cm1 == !cm2 {
                                    if let Some(st) = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: cur_node, b: x1 },
                                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                    ) {
                                        return (x1, self.chain_eq(dag, cur_eq, Some(st)));
                                    }
                                } else if (cm1 & cm2) == 0 {
                                    let union_m = dag.const_u64(cm1 | cm2);
                                    let union_and =
                                        dag.alu_val(Width::W64, AluOp::And, x1, union_m);
                                    if let Some(st) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: cur_node,
                                            b: union_and,
                                        },
                                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                    ) {
                                        let chained = self.chain_eq(dag, cur_eq, Some(st));
                                        let (fin, eq_fin) = self.normalize_node(dag, union_and);
                                        return (fin, self.chain_eq(dag, chained, eq_fin));
                                    }
                                }
                            }
                        }
                    }
                    // `Add(AddrVal(Some(x), Some(y), 1, d, MAX), Sub(z, y))` (either order)
                    // -> `AddrVal(Some(Add(x, z)), None, 1, d, MAX)` (or `Add(x, z)` if `d == 0`).
                    // Cancels e.g. `(ev_rel + tcp_hdr_len + sd) + (ip_len - tcp_hdr_len) == (ev_rel + ip_len) + sd`.
                    for (addr_n, sub_n, swapped) in [(ca, cb, false), (cb, ca, true)] {
                        let (
                            Some(SymNode::AddrVal {
                                base: Some(ab),
                                index: Some(aix),
                                scale: 1,
                                disp: d,
                                mask: u64::MAX,
                            }),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: z,
                                b: y,
                                cf_in: AbsFlagPub::Const(false),
                            }),
                        ) = (
                            dag.nodes.get(addr_n as usize).copied(),
                            dag.nodes.get(sub_n as usize).copied(),
                        )
                        else {
                            continue;
                        };
                        let x = if aix == y {
                            ab
                        } else if ab == y {
                            aix
                        } else {
                            continue;
                        };
                        let av0 = dag.addr_val(Some(ab), Some(aix), 1, 0, u64::MAX);
                        let add_xy = dag.alu_val(Width::W64, AluOp::Add, x, y);
                        let Some(s_add_av0) = self.try_emit(
                            dag,
                            Constraint::Eq { a: add_xy, b: av0 },
                            ProofRule::RingAddrId { aux_node: None },
                        ) else {
                            continue;
                        };
                        let (base_x, eq_addr_opt) = if d == 0 {
                            (x, self.emit_eq_sym(dag, s_add_av0))
                        } else {
                            let c_d = dag.const_u64(d);
                            let w_av0 = dag.addr_offset(av0, d);
                            let w_add = dag.addr_offset(add_xy, d);
                            let s_w_addr = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: w_av0,
                                    b: addr_n,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            );
                            let s_w_cong = self.try_emit(
                                dag,
                                Constraint::Eq { a: w_add, b: w_av0 },
                                ProofRule::Congruence {
                                    eq1: Some(s_add_av0),
                                    eq2: None,
                                    eq3: None,
                                    feq: None,
                                },
                            );
                            let s_addd_wadd =
                                self.prove_add_const_eq_addr_offset(dag, add_xy, d, w_add);
                            let s_addd_w0 = self.chain_eq(dag, s_addd_wadd, s_w_cong);
                            let s_addr_addd = self
                                .chain_eq(dag, s_addd_w0, s_w_addr)
                                .and_then(|s| self.emit_eq_sym(dag, s));
                            let add_xy_cd = dag.alu_val(Width::W64, AluOp::Add, add_xy, c_d);
                            let add_cd_xy = dag.alu_val(Width::W64, AluOp::Add, c_d, add_xy);
                            let s_c1 = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_xy_cd,
                                    b: add_cd_xy,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            );
                            let bx = dag.alu_val(Width::W64, AluOp::Add, c_d, x);
                            let add_bx_y = dag.alu_val(Width::W64, AluOp::Add, bx, y);
                            let s_a1 = self
                                .try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: add_bx_y,
                                        b: add_cd_xy,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|s| self.emit_eq_sym(dag, s));
                            let s_p1 = self.chain_eq(dag, s_addr_addd, s_c1);
                            (bx, self.chain_eq(dag, s_p1, s_a1))
                        };
                        let Some(eq_addr) = eq_addr_opt else {
                            continue;
                        };
                        let ord_cur = dag.alu_val(Width::W64, AluOp::Add, addr_n, sub_n);
                        let s_sw = if swapped {
                            self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: cur_node,
                                    b: ord_cur,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                        } else {
                            None
                        };
                        if swapped && s_sw.is_none() {
                            continue;
                        }
                        let add_bx_y = dag.alu_val(Width::W64, AluOp::Add, base_x, y);
                        let left_sum = dag.alu_val(Width::W64, AluOp::Add, add_bx_y, sub_n);
                        let r_sub = self.emit_eq_refl(dag, sub_n);
                        let Some(s_lift) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: ord_cur,
                                b: left_sum,
                            },
                            ProofRule::Congruence {
                                eq1: Some(eq_addr),
                                eq2: Some(r_sub),
                                eq3: None,
                                feq: None,
                            },
                        ) else {
                            continue;
                        };
                        let add_y_sub = dag.alu_val(Width::W64, AluOp::Add, y, sub_n);
                        let right_sum = dag.alu_val(Width::W64, AluOp::Add, base_x, add_y_sub);
                        let Some(s_assoc) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: left_sum,
                                b: right_sum,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        ) else {
                            continue;
                        };
                        let add_sub_y = dag.alu_val(Width::W64, AluOp::Add, sub_n, y);
                        let s_cancel = self
                            .try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_y_sub,
                                    b: add_sub_y,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                            .and_then(|sc1| {
                                let sc2 = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: add_sub_y, b: z },
                                    ProofRule::RingAddrId { aux_node: None },
                                )?;
                                self.chain_eq(dag, Some(sc1), Some(sc2))
                            });
                        let Some(s_cancel) = s_cancel else {
                            continue;
                        };
                        let add_bx_z = dag.alu_val(Width::W64, AluOp::Add, base_x, z);
                        let r_bx = self.emit_eq_refl(dag, base_x);
                        let Some(s_plug) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: right_sum,
                                b: add_bx_z,
                            },
                            ProofRule::Congruence {
                                eq1: Some(r_bx),
                                eq2: Some(s_cancel),
                                eq3: None,
                                feq: None,
                            },
                        ) else {
                            continue;
                        };
                        let (res_n, s_finish_opt) = if d == 0 {
                            (add_bx_z, None)
                        } else {
                            let c_d = dag.const_u64(d);
                            let add_xz = dag.alu_val(Width::W64, AluOp::Add, x, z);
                            let add_cd_xz = dag.alu_val(Width::W64, AluOp::Add, c_d, add_xz);
                            let add_xz_cd = dag.alu_val(Width::W64, AluOp::Add, add_xz, c_d);
                            let av_xz_d = dag.addr_offset(add_xz, d);
                            let s_a2 = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_bx_z,
                                    b: add_cd_xz,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            );
                            let s_c2 = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_cd_xz,
                                    b: add_xz_cd,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            );
                            let s_av = self.prove_add_const_eq_addr_offset(dag, add_xz, d, av_xz_d);
                            let s_12 = self.chain_eq(dag, s_a2, s_c2);
                            let Some(s_fin) = self.chain_eq(dag, s_12, s_av) else {
                                continue;
                            };
                            (av_xz_d, Some(s_fin))
                        };
                        let s0 = self.chain_eq(dag, cur_eq, s_sw);
                        let s1 = self.chain_eq(dag, s0, Some(s_lift));
                        let s2 = self.chain_eq(dag, s1, Some(s_assoc));
                        let s3 = self.chain_eq(dag, s2, Some(s_plug));
                        if let Some(s4) = self.chain_eq(dag, s3, s_finish_opt) {
                            let (fin, eq_fin) = self.normalize_node(dag, res_n);
                            return (fin, self.chain_eq(dag, Some(s4), eq_fin));
                        }
                    }
                    for (addr_n, other_n, swapped) in [(ca, cb, false), (cb, ca, true)] {
                        let (
                            Some(SymNode::AddrVal {
                                base: Some(x),
                                index: Some(y),
                                scale: 1,
                                disp: d1,
                                mask: u64::MAX,
                            }),
                            Some(SymNode::AddrVal {
                                base: Some(_),
                                index: None,
                                disp: d2,
                                mask: u64::MAX,
                                ..
                            }),
                        ) = (
                            dag.nodes.get(addr_n as usize).copied(),
                            dag.nodes.get(other_n as usize).copied(),
                        )
                        else {
                            continue;
                        };
                        if d1 == 0 || d1.wrapping_add(d2) != 0 {
                            continue;
                        }
                        let av0 = dag.addr_val(Some(x), Some(y), 1, 0, u64::MAX);
                        let addr_disp = dag.addr_offset(av0, d1);
                        let Some(s_flat) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: addr_disp,
                                b: addr_n,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        ) else {
                            continue;
                        };
                        let Some(s_addr) = self.emit_eq_sym(dag, s_flat) else {
                            continue;
                        };
                        let (ord_node, eq_swap) = if swapped {
                            let on = dag.alu_val(Width::W64, AluOp::Add, addr_n, other_n);
                            let Some(es) = self.try_emit(
                                dag,
                                Constraint::Eq { a: cur_node, b: on },
                                ProofRule::RingAddrId { aux_node: None },
                            ) else {
                                continue;
                            };
                            (on, Some(es))
                        } else {
                            (cur_node, None)
                        };
                        let rebuilt = dag.alu_val(Width::W64, AluOp::Add, addr_disp, other_n);
                        if let Some(s_cong) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: ord_node,
                                b: rebuilt,
                            },
                            ProofRule::Congruence {
                                eq1: Some(s_addr),
                                eq2: None,
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            let s0 = self.chain_eq(dag, cur_eq, eq_swap);
                            let chained = self.chain_eq(dag, s0, Some(s_cong));
                            let (fin, eq_fin) = self.normalize_node(dag, rebuilt);
                            return (fin, self.chain_eq(dag, chained, eq_fin));
                        }
                    }
                    // Move/combine displacements rightward across `Add(AddrVal(x, d1), y_or_addr)` ->
                    // `Add(x, AddrVal(y, d1 + d2))` so opposite offsets (`+7` and `-7`) cancel
                    // AND left summands stay bare (e.g. `190 + (222 + 7)`) for `Sub`-cancellation!
                    if let Some(SymNode::AddrVal {
                        base: Some(x),
                        index: None,
                        disp: d1,
                        mask: u64::MAX,
                        ..
                    }) = dag.nodes.get(ca as usize).copied()
                    {
                        if d1 != 0 && dag.const_of(cb).is_none() {
                            let (y, d2, cb_is_addr) = match dag.nodes.get(cb as usize).copied() {
                                Some(SymNode::AddrVal {
                                    base: Some(y0),
                                    index: None,
                                    disp: d20,
                                    mask: u64::MAX,
                                    ..
                                }) if d20 != 0 => (y0, d20, true),
                                _ => (cb, 0u64, false),
                            };
                            let sum_d = d1.wrapping_add(d2);
                            let av_raw = dag.addr_val(Some(ca), Some(cb), 1, 0, u64::MAX);
                            let av_flat = dag.addr_val(Some(x), Some(y), 1, sum_d, u64::MAX);
                            let y_sd = if sum_d == 0 {
                                y
                            } else {
                                dag.addr_offset(y, sum_d)
                            };
                            let target = dag.alu_val(Width::W64, AluOp::Add, x, y_sd);
                            let av_t = dag.addr_val(Some(x), Some(y_sd), 1, 0, u64::MAX);
                            if let (Some(s1), Some((av_mid, s2)), Some(s4)) = (
                                self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: av_raw,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ),
                                self.try_flatten_base_disp_with_index(dag, av_raw, ca, cb, 1, 0),
                                self.try_emit(
                                    dag,
                                    Constraint::Eq { a: target, b: av_t },
                                    ProofRule::RingAddrId { aux_node: None },
                                ),
                            ) {
                                let s123_opt = if !cb_is_addr && av_mid == av_flat {
                                    self.chain_eq(dag, Some(s1), Some(s2))
                                } else {
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: av_mid,
                                            b: av_flat,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )
                                    .and_then(|s3| {
                                        let s12 = self.chain_eq(dag, Some(s1), Some(s2));
                                        self.chain_eq(dag, s12, Some(s3))
                                    })
                                };
                                if let Some(s123) = s123_opt {
                                    let s_t_flat = if av_t == av_flat {
                                        Some(s4)
                                    } else {
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: av_t,
                                                b: av_flat,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        )
                                        .and_then(|s5| self.chain_eq(dag, Some(s4), Some(s5)))
                                    };
                                    if let Some(s_tf) = s_t_flat {
                                        if let Some(s_ft) = self.emit_eq_sym(dag, s_tf) {
                                            let s_tot = self.chain_eq(dag, Some(s123), Some(s_ft));
                                            let chained = self.chain_eq(dag, cur_eq, s_tot);
                                            let (fin, eq_fin) = self.normalize_node(dag, target);
                                            return (fin, self.chain_eq(dag, chained, eq_fin));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                AluOp::Sub => {
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: x,
                        b: y,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(ca as usize).copied()
                    {
                        if y == cb {
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Eq { a: cur_node, b: x },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                return (x, self.chain_eq(dag, cur_eq, Some(st)));
                            }
                        }
                        if x == cb {
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Eq { a: cur_node, b: y },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                return (y, self.chain_eq(dag, cur_eq, Some(st)));
                            }
                        }
                        // When `ca = Add(x, y)` where `y` is rooted at stack base `Var(1)`
                        // (e.g. `Add(mod_len, AddrVal(rsp, 16316))`) and `x` is not `Var(1)`,
                        // keep the stack base outside the subtraction:
                        // `Sub(Add(x, y), cb) == Add(y, Sub(x, cb))` so `Sub(mod_len, off)`
                        // stays non-underflowing instead of forming `Sub(rsp, off)`.
                        let y_is_stack_ptr = match dag.nodes.get(y as usize).copied() {
                            Some(SymNode::Var(1)) => true,
                            Some(SymNode::AddrVal {
                                base: Some(yb),
                                index: None,
                                mask: u64::MAX,
                                ..
                            }) => matches!(dag.nodes.get(yb as usize), Some(SymNode::Var(1))),
                            _ => false,
                        };
                        if y_is_stack_ptr
                            && !matches!(dag.nodes.get(x as usize), Some(SymNode::Var(1)))
                        {
                            let add_yx = dag.alu_val(Width::W64, AluOp::Add, y, x);
                            let sub_yx = dag.alu_val(Width::W64, AluOp::Sub, add_yx, cb);
                            let sub_xz = dag.alu_val(Width::W64, AluOp::Sub, x, cb);
                            let target = dag.alu_val(Width::W64, AluOp::Add, y, sub_xz);
                            let refl_cb = self.emit_eq_refl(dag, cb);
                            if let Some(eq_comm) = self.try_emit(
                                dag,
                                Constraint::Eq { a: ca, b: add_yx },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                if let (Some(eq_cong), Some(eq_assoc)) = (
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: cur_node,
                                            b: sub_yx,
                                        },
                                        ProofRule::Congruence {
                                            eq1: Some(eq_comm),
                                            eq2: Some(refl_cb),
                                            eq3: None,
                                            feq: None,
                                        },
                                    ),
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: sub_yx,
                                            b: target,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ),
                                ) {
                                    let st = self.chain_eq(dag, Some(eq_cong), Some(eq_assoc));
                                    let chained = self.chain_eq(dag, cur_eq, st);
                                    let (fin, eq_fin) = self.normalize_node(dag, target);
                                    return (fin, self.chain_eq(dag, chained, eq_fin));
                                }
                            }
                        }
                        if matches!(dag.nodes.get(x as usize), Some(SymNode::Var(_))) {
                            let sub_yz = dag.alu_val(Width::W64, AluOp::Sub, y, cb);
                            let target = dag.alu_val(Width::W64, AluOp::Add, x, sub_yz);
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: cur_node,
                                    b: target,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                let chained = self.chain_eq(dag, cur_eq, Some(st));
                                let (fin, eq_fin) = self.normalize_node(dag, target);
                                return (fin, self.chain_eq(dag, chained, eq_fin));
                            }
                        }
                    }
                    if let Some(c_val) = dag.const_of(cb) {
                        if c_val == 0 {
                            let add0 = dag.alu_val(Width::W64, AluOp::Add, ca, cb);
                            if let Some(st1) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: cur_node,
                                    b: add0,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                if let Some(st2) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: add0, b: ca },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    let s12 = self.chain_eq(dag, Some(st1), Some(st2));
                                    let chained = self.chain_eq(dag, cur_eq, s12);
                                    let (fin, eq_fin) = self.normalize_node(dag, ca);
                                    return (fin, self.chain_eq(dag, chained, eq_fin));
                                }
                            }
                        } else {
                            let target = dag.addr_offset(ca, 0u64.wrapping_sub(c_val));
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: cur_node,
                                    b: target,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                let chained = self.chain_eq(dag, cur_eq, Some(st));
                                let (fin, eq_fin) = self.normalize_node(dag, target);
                                return (fin, self.chain_eq(dag, chained, eq_fin));
                            }
                        }
                    }
                    if let Some(SymNode::AddrVal {
                        base: Some(x),
                        index: None,
                        disp,
                        mask: u64::MAX,
                        ..
                    }) = dag.nodes.get(ca as usize).copied()
                    {
                        if x == cb {
                            let disp_n = dag.const_u64(disp);
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: cur_node,
                                    b: disp_n,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                return (disp_n, self.chain_eq(dag, cur_eq, Some(st)));
                            }
                        } else if disp != 0 {
                            // When `x` is the stack-frame base `Var(1)` and `disp > 0`,
                            // keep `Var(1)` outside the subtraction:
                            // `Sub(AddrVal(Var(1), disp), cb) == Add(Var(1), Sub(Const(disp), cb))`
                            // (e.g. `decode_der_integer_32 @ 0x1400458b9`: `rsp + 8176 - val_len`).
                            if matches!(dag.nodes.get(x as usize), Some(SymNode::Var(1)))
                                && disp < (1u64 << 48)
                            {
                                let c_n = dag.const_u64(disp);
                                let add_xc = dag.alu_val(Width::W64, AluOp::Add, x, c_n);
                                let sub_add = dag.alu_val(Width::W64, AluOp::Sub, add_xc, cb);
                                let sub_ccb = dag.alu_val(Width::W64, AluOp::Sub, c_n, cb);
                                let target = dag.alu_val(Width::W64, AluOp::Add, x, sub_ccb);
                                if let Some(eq_add_ca) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: add_xc, b: ca },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    if let Some(eq_ca_add) = self.emit_eq_sym(dag, eq_add_ca) {
                                        let eq_cb_r = self.emit_eq_refl(dag, cb);
                                        if let (Some(s_cong), Some(s_assoc)) = (
                                            self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: cur_node,
                                                    b: sub_add,
                                                },
                                                ProofRule::Congruence {
                                                    eq1: Some(eq_ca_add),
                                                    eq2: Some(eq_cb_r),
                                                    eq3: None,
                                                    feq: None,
                                                },
                                            ),
                                            self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: sub_add,
                                                    b: target,
                                                },
                                                ProofRule::RingAddrId { aux_node: None },
                                            ),
                                        ) {
                                            let st =
                                                self.chain_eq(dag, Some(s_cong), Some(s_assoc));
                                            let chained = self.chain_eq(dag, cur_eq, st);
                                            let (fin, eq_fin) = self.normalize_node(dag, target);
                                            return (fin, self.chain_eq(dag, chained, eq_fin));
                                        }
                                    }
                                }
                            }
                            // `Sub(AddrVal(x, disp), cb) == AddrVal(Sub(x, cb), disp)`:
                            // bridge `AddrVal(x, disp) == Add(Const(disp), x)`, apply
                            // `RingAddrId: (c + x) - cb == c + (x - cb)`, then fold back to `AddrVal`.
                            let c_n = dag.const_u64(disp);
                            let add_cx = dag.alu_val(Width::W64, AluOp::Add, c_n, x);
                            let sub_add = dag.alu_val(Width::W64, AluOp::Sub, add_cx, cb);
                            let sub_xcb = dag.alu_val(Width::W64, AluOp::Sub, x, cb);
                            let add_c_sub = dag.alu_val(Width::W64, AluOp::Add, c_n, sub_xcb);
                            let target = dag.addr_offset(sub_xcb, disp);
                            let eq_ca_add = self
                                .try_emit(
                                    dag,
                                    Constraint::Eq { a: add_cx, b: ca },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|s| self.emit_eq_sym(dag, s))
                                .or_else(|| {
                                    let av_ix = dag.addr_val(Some(x), Some(c_n), 1, 0, u64::MAX);
                                    let s1 = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: av_ix, b: ca },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )?;
                                    let s1r = self.emit_eq_sym(dag, s1)?;
                                    let s2 = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: add_cx,
                                            b: av_ix,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )?;
                                    let s2r = self.emit_eq_sym(dag, s2)?;
                                    self.chain_eq(dag, Some(s1r), Some(s2r))
                                });
                            let eq_all = eq_ca_add.and_then(|eq_ca| {
                                let eq_cb_r = self.emit_eq_refl(dag, cb);
                                let s_cong = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: sub_add,
                                    },
                                    ProofRule::Congruence {
                                        eq1: Some(eq_ca),
                                        eq2: Some(eq_cb_r),
                                        eq3: None,
                                        feq: None,
                                    },
                                )?;
                                let s_assoc = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sub_add,
                                        b: add_c_sub,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )?;
                                let s_fold = self
                                    .try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: add_c_sub,
                                            b: target,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )
                                    .or_else(|| {
                                        let av_sub_ix =
                                            dag.addr_val(Some(sub_xcb), Some(c_n), 1, 0, u64::MAX);
                                        let s1 = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: add_c_sub,
                                                b: av_sub_ix,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        )?;
                                        let s2 = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: av_sub_ix,
                                                b: target,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        )?;
                                        self.chain_eq(dag, Some(s1), Some(s2))
                                    })?;
                                let s12 = self.chain_eq(dag, Some(s_cong), Some(s_assoc))?;
                                self.chain_eq(dag, Some(s12), Some(s_fold))
                            });
                            if let Some(st) = eq_all {
                                let chained = self.chain_eq(dag, cur_eq, Some(st));
                                let (fin, eq_fin) = self.normalize_node(dag, target);
                                return (fin, self.chain_eq(dag, chained, eq_fin));
                            }
                        }
                    }
                    let split_cb = match dag.nodes.get(cb as usize).copied() {
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: y1,
                            b: z,
                            cf_in: AbsFlagPub::Const(false),
                        }) => Some((y1, z, false)),
                        Some(SymNode::AddrVal {
                            base: Some(y1),
                            index: Some(z),
                            scale: 1,
                            disp: 0,
                            mask: u64::MAX,
                        }) => Some((y1, z, false)),
                        Some(SymNode::AddrVal {
                            base: Some(y1),
                            index: None,
                            disp,
                            mask: u64::MAX,
                            ..
                        }) if disp != 0 => Some((y1, dag.const_u64(disp), true)),
                        _ => None,
                    };
                    if let Some((y1_orig, z_orig, is_disp_addr)) = split_cb {
                        // When `ca` is a constant and `z_orig` is a constant <= `ca` while
                        // `y1_orig` is symbolic (e.g. `Sub(Const(77824), AddrVal(m_off, 65536))`),
                        // subtract the constant first so `sub1 = Sub(Const(77824), Const(65536))`
                        // folds directly to `Const(12288)` -> `Sub(Const(12288), m_off)`.
                        // Skip if `Sub(ca, y1_orig)` already exists as a live DAG node
                        // (e.g. `___rust_probestack`'s `rsp = Sub(frame_top, probed)`), so
                        // `Sub(frame_top, probed + 0x1000)` stays `Sub(rsp, 0x1000)`.
                        let existing_sub_ca_y1 = dag
                            .find(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: ca,
                                b: y1_orig,
                                cf_in: AbsFlagPub::Const(false),
                            })
                            .is_some();
                        let swap_const_first = !existing_sub_ca_y1
                            && dag.const_of(ca).is_some_and(|ca_v| {
                                dag.const_of(z_orig)
                                    .is_some_and(|z_v| z_v < (1u64 << 48) && ca_v >= z_v)
                            })
                            && dag.const_of(y1_orig).is_none();
                        let (y1, z) = if swap_const_first {
                            (z_orig, y1_orig)
                        } else {
                            (y1_orig, z_orig)
                        };
                        let sub1 = dag.alu_val(Width::W64, AluOp::Sub, ca, y1);
                        let sub2 = dag.alu_val(Width::W64, AluOp::Sub, sub1, z);
                        let s_fwd_opt = if let Some(s_rev) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: sub2,
                                b: cur_node,
                            },
                            ProofRule::RingAddrId { aux_node: Some(z) },
                        ) {
                            self.emit_eq_sym(dag, s_rev)
                        } else if is_disp_addr
                            && dag.const_of(z_orig).is_some_and(|z_v| z_v < (1u64 << 48))
                        {
                            // If `cb` was `AddrVal(y1_orig, disp)` created before `z_orig = Const(disp)`,
                            // bridge via `cb2 = AddrVal(Some(y1_orig), Some(z_orig), 1, 0, MAX)`:
                            // `RingAddrId` proves `cb2 == cb` (constant index folding, no node-order check)
                            // and `sub2 == Sub(ca, cb2)` (since `y1 < cb2 && z < cb2`).
                            let cb2 = dag.addr_val(Some(y1_orig), Some(z_orig), 1, 0, u64::MAX);
                            self.try_emit(
                                dag,
                                Constraint::Eq { a: cb2, b: cb },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                            .and_then(|eq_cb2_cb| self.emit_eq_sym(dag, eq_cb2_cb))
                            .and_then(|eq_cb_cb2| {
                                let eq_ca_r = self.emit_eq_refl(dag, ca);
                                let sub_cb2 = dag.alu_val(Width::W64, AluOp::Sub, ca, cb2);
                                let eq_cur = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: sub_cb2,
                                    },
                                    ProofRule::Congruence {
                                        eq1: Some(eq_ca_r),
                                        eq2: Some(eq_cb_cb2),
                                        eq3: None,
                                        feq: None,
                                    },
                                )?;
                                let s_rev = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sub2,
                                        b: sub_cb2,
                                    },
                                    ProofRule::RingAddrId { aux_node: Some(z) },
                                )?;
                                let s_fwd = self.emit_eq_sym(dag, s_rev)?;
                                self.chain_eq(dag, Some(eq_cur), Some(s_fwd))
                            })
                        } else {
                            // If `cb` was `AddrVal(y1, disp)` created before `z = Const(disp)`,
                            // `RingAddrId` needs `z < add_node`; bridge via `Add(y1, z)`.
                            let add_y1_z = dag.alu_val(Width::W64, AluOp::Add, y1, z);
                            self.try_emit(
                                dag,
                                Constraint::Eq { a: add_y1_z, b: cb },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                            .and_then(|eq_add_cb| self.emit_eq_sym(dag, eq_add_cb))
                            .and_then(|eq_cb_add| {
                                let eq_ca_r = self.emit_eq_refl(dag, ca);
                                let sub_add = dag.alu_val(Width::W64, AluOp::Sub, ca, add_y1_z);
                                let eq_cur = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: sub_add,
                                    },
                                    ProofRule::Congruence {
                                        eq1: Some(eq_ca_r),
                                        eq2: Some(eq_cb_add),
                                        eq3: None,
                                        feq: None,
                                    },
                                )?;
                                let s_rev = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sub2,
                                        b: sub_add,
                                    },
                                    ProofRule::RingAddrId { aux_node: Some(z) },
                                )?;
                                let s_fwd = self.emit_eq_sym(dag, s_rev)?;
                                self.chain_eq(dag, Some(eq_cur), Some(s_fwd))
                            })
                        };
                        if let Some(s_fwd) = s_fwd_opt {
                            let chained = self.chain_eq(dag, cur_eq, Some(s_fwd));
                            let (fin, eq_fin) = self.normalize_node(dag, sub2);
                            return (fin, self.chain_eq(dag, chained, eq_fin));
                        }
                    }
                }
                AluOp::And => {
                    if let Some(cm2) = dag.const_of(cb) {
                        if let Some(SymNode::AluVal {
                            bin_op: AluOp::And,
                            w: Width::W64,
                            a: x,
                            b: m1,
                            cf_in: AbsFlagPub::Const(false),
                        }) = dag.nodes.get(ca as usize).copied()
                        {
                            if let Some(cm1) = dag.const_of(m1) {
                                let m12 = dag.const_u64(cm1 & cm2);
                                let combined = dag.alu_val(Width::W64, AluOp::And, x, m12);
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: combined,
                                    },
                                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                ) {
                                    let chained = self.chain_eq(dag, cur_eq, Some(st));
                                    let (fin, eq_fin) = self.normalize_node(dag, combined);
                                    return (fin, self.chain_eq(dag, chained, eq_fin));
                                }
                            }
                        }
                        if cm2 < u64::MAX && (cm2 & (cm2 + 1)) == 0 {
                            if let Some(ule_step) = self.prove_ule_for_norm(dag, ca, cb) {
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: cur_node, b: ca },
                                    ProofRule::BitwiseShiftMul {
                                        p1: Some(ule_step),
                                        p2: None,
                                    },
                                ) {
                                    return (ca, self.chain_eq(dag, cur_eq, Some(st)));
                                }
                            }
                        } else if cm2 > 0 && cm2 <= 0xffff_ffffu64 {
                            let low_mask = (!cm2) & cm2.wrapping_sub(1);
                            if low_mask > 0 {
                                let lm_n = dag.const_u64(low_mask);
                                if let Some(ule_step) = self.prove_ule_for_norm(dag, ca, lm_n) {
                                    let zero_n = dag.const_u64(0);
                                    if let Some(st) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: cur_node,
                                            b: zero_n,
                                        },
                                        ProofRule::BitwiseShiftMul {
                                            p1: Some(ule_step),
                                            p2: None,
                                        },
                                    ) {
                                        return (zero_n, self.chain_eq(dag, cur_eq, Some(st)));
                                    }
                                }
                            }
                            for hi in [0xfffu64, 0xffffu64, 0xffff_ffffu64] {
                                if cm2 > hi {
                                    continue;
                                }
                                let inv = (!cm2) & hi;
                                if inv >= 1 && inv <= 7 && (inv & (inv + 1)) == 0 {
                                    let hi_n = dag.const_u64(hi);
                                    if let Some(ule_step) = self.prove_ule_for_norm(dag, ca, hi_n) {
                                        let align_n = dag.const_u64(!inv);
                                        let aligned =
                                            dag.alu_val(Width::W64, AluOp::And, ca, align_n);
                                        if let Some(st) = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: cur_node,
                                                b: aligned,
                                            },
                                            ProofRule::BitwiseShiftMul {
                                                p1: Some(ule_step),
                                                p2: None,
                                            },
                                        ) {
                                            return (aligned, self.chain_eq(dag, cur_eq, Some(st)));
                                        }
                                    }
                                    break;
                                }
                            }
                            if (cm2 & 1) == 0 {
                                let fm = cm2 | 1;
                                if fm < u64::MAX && (fm & (fm + 1)) == 0 {
                                    let fm_n = dag.const_u64(fm);
                                    if let Some(ule_step) = self.prove_ule_for_norm(dag, ca, fm_n) {
                                        let and_fm = dag.alu_val(Width::W64, AluOp::And, ca, fm_n);
                                        if let Some(eq_fm_ca) = self.try_emit(
                                            dag,
                                            Constraint::Eq { a: and_fm, b: ca },
                                            ProofRule::BitwiseShiftMul {
                                                p1: Some(ule_step),
                                                p2: None,
                                            },
                                        ) {
                                            let even_n = dag.const_u64(!1u64);
                                            let nested =
                                                dag.alu_val(Width::W64, AluOp::And, and_fm, even_n);
                                            let and_even =
                                                dag.alu_val(Width::W64, AluOp::And, ca, even_n);
                                            if let Some(eq_nest_cur) = self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: nested,
                                                    b: cur_node,
                                                },
                                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                            ) {
                                                if let Some(eq_cur_nest) =
                                                    self.emit_eq_sym(dag, eq_nest_cur)
                                                {
                                                    let eq_ev = self.emit_eq_refl(dag, even_n);
                                                    if let Some(eq_nest_even) = self.try_emit(
                                                        dag,
                                                        Constraint::Eq {
                                                            a: nested,
                                                            b: and_even,
                                                        },
                                                        ProofRule::Congruence {
                                                            eq1: Some(eq_fm_ca),
                                                            eq2: Some(eq_ev),
                                                            eq3: None,
                                                            feq: None,
                                                        },
                                                    ) {
                                                        let st = self.chain_eq(
                                                            dag,
                                                            Some(eq_cur_nest),
                                                            Some(eq_nest_even),
                                                        );
                                                        return (
                                                            and_even,
                                                            self.chain_eq(dag, cur_eq, st),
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
                _ => {}
            }
        } else if bin_op == AluOp::And {
            if let Some(cm) = dag.const_of(cb) {
                let masked_cm = cm & width_mask(w);
                if cm == masked_cm {
                    let w64_and = dag.alu_val(Width::W64, AluOp::And, ca, cb);
                    if let Some(st) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: cur_node,
                            b: w64_and,
                        },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    ) {
                        let chained = self.chain_eq(dag, cur_eq, Some(st));
                        let (fin, eq_fin) = self.normalize_node(dag, w64_and);
                        return (fin, self.chain_eq(dag, chained, eq_fin));
                    }
                }
            }
        }

        (cur_node, cur_eq)
    }
}
