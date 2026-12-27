//! Additive sum `Ule` tactics (`try_prove_add_sum_ule`).

use super::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub(super) fn try_prove_add_sum_ule(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let split_add = |dag: &mut SymDag, n: u16| -> Option<(u16, u16)> {
            match dag.nodes.get(n as usize).copied()? {
                SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: x,
                    b: y,
                    cf_in: AbsFlagPub::Const(false),
                } => Some((x, y)),
                SymNode::AddrVal {
                    base: Some(x),
                    index: Some(y),
                    scale: 1,
                    disp: 0,
                    mask: u64::MAX,
                } => Some((x, y)),
                SymNode::AddrVal {
                    base: Some(x),
                    index: Some(y),
                    scale,
                    disp,
                    mask: u64::MAX,
                } if disp > 0 && disp < (1u64 << 62) => Some((
                    dag.addr_val(Some(x), Some(y), scale, 0, u64::MAX),
                    dag.const_u64(disp),
                )),
                SymNode::AddrVal {
                    base: Some(x),
                    index: Some(y),
                    scale,
                    disp: 0,
                    mask: u64::MAX,
                } if scale > 1 => Some((x, dag.addr_val(None, Some(y), scale, 0, u64::MAX))),
                SymNode::AddrVal {
                    base: Some(x),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                } if disp < (1u64 << 62) => Some((x, dag.const_u64(disp))),
                _ => None,
            }
        };
        let (a1, b1) = split_add(dag, a)?;

        if let Some(cb_val) = dag.const_of(b) {
            // Cancel `-k` against `+d` (`1 <= k <= d`) in `Add(AddrVal(x0, -k), AddrVal(y0, +d))`
            // (both orders, e.g. `(ev_len - 8) + (rel + 22) == (ev_len + rel) + 14 <= 2048`).
            let extract_neg_k = |dag: &SymDag, n: u16| -> Option<(u16, u64)> {
                match dag.nodes.get(n as usize).copied() {
                    Some(SymNode::AddrVal {
                        base: Some(x0),
                        index: None,
                        disp,
                        mask: u64::MAX,
                        ..
                    }) => {
                        let k = 0u64.wrapping_sub(disp);
                        if k >= 1 && k <= 65536 {
                            Some((x0, k))
                        } else {
                            None
                        }
                    }
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: x0,
                        b: kn,
                        cf_in: AbsFlagPub::Const(false),
                    }) => dag
                        .const_of(kn)
                        .filter(|&k| k >= 1 && k <= 65536)
                        .map(|k| (x0, k)),
                    _ => None,
                }
            };
            let extract_pos_d = |dag: &SymDag, n: u16| -> Option<(u16, u64)> {
                match dag.nodes.get(n as usize).copied() {
                    Some(SymNode::AddrVal {
                        base: Some(y0),
                        index: None,
                        disp: d,
                        mask: u64::MAX,
                        ..
                    }) if d >= 1 && d <= 65536 => Some((y0, d)),
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: y0,
                        b: dn,
                        cf_in: AbsFlagPub::Const(false),
                    }) => dag
                        .const_of(dn)
                        .filter(|&d| d >= 1 && d <= 65536)
                        .map(|d| (y0, d)),
                    _ => None,
                }
            };
            for (neg_side, pos_side) in [(a1, b1), (b1, a1)] {
                if let (Some((x0, k)), Some((y0, d))) =
                    (extract_neg_k(dag, neg_side), extract_pos_d(dag, pos_side))
                {
                    if k <= d && (d - k) <= cb_val {
                        let net_d = d - k;
                        let rem_n = dag.const_u64(cb_val - net_d);
                        let sum_xy = dag.alu_val(Width::W64, AluOp::Add, x0, y0);
                        let u_xy_opt = self
                            .prove_ule_depth(dag, sum_xy, rem_n, 0)
                            .or_else(|| {
                                let sum_yx = dag.alu_val(Width::W64, AluOp::Add, y0, x0);
                                let u_yx = self.prove_ule_depth(dag, sum_yx, rem_n, 0)?;
                                let eq_c = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sum_yx,
                                        b: sum_xy,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )?;
                                self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: sum_xy,
                                        b: rem_n,
                                    },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_yx,
                                        eq_idx: eq_c,
                                    },
                                )
                            })
                            .or_else(|| {
                                // 1-hop monotonicity: `x0 <= mid` and `mid + y0 <= rem_n` (or `y0 + mid <= rem_n`)
                                // with `NoOverflowAdd(mid, y0)` (e.g. `udp_len <= ipv4.payload.len`, `rel + ipv4.payload.len <= 2034`).
                                let x_ules: Vec<u16> =
                                    self.ule_by_lhs.get(&x0).cloned().unwrap_or_default();
                                for s_xm in x_ules {
                                    let Constraint::Ule { b: mid, .. } =
                                        self.steps[s_xm as usize].out
                                    else {
                                        continue;
                                    };
                                    if mid == x0 || dag.const_of(mid).is_some() {
                                        continue;
                                    }
                                    for (m_lhs, m_rhs, flip) in [(mid, y0, false), (y0, mid, true)]
                                    {
                                        let Some(sum_my) = dag.find(SymNode::AluVal {
                                            bin_op: AluOp::Add,
                                            w: Width::W64,
                                            a: m_lhs,
                                            b: m_rhs,
                                            cf_in: AbsFlagPub::Const(false),
                                        }) else {
                                            continue;
                                        };
                                        let Some(u_my_rem) =
                                            self.prove_ule_depth(dag, sum_my, rem_n, 0)
                                        else {
                                            continue;
                                        };
                                        let Some(no_ovf_my) =
                                            self.find_step(&Constraint::NoOverflowAdd {
                                                a: m_lhs,
                                                b: m_rhs,
                                            })
                                        else {
                                            continue;
                                        };
                                        let Some(u_yy) = self.prove_ule_depth(dag, y0, y0, 0)
                                        else {
                                            continue;
                                        };
                                        let (lhs_ord, p1, p2) = if flip {
                                            (
                                                dag.alu_val(Width::W64, AluOp::Add, y0, x0),
                                                u_yy,
                                                s_xm,
                                            )
                                        } else {
                                            (sum_xy, s_xm, u_yy)
                                        };
                                        let Some(u_ord) = self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: lhs_ord,
                                                b: sum_my,
                                            },
                                            ProofRule::AddSubOrder {
                                                p1,
                                                p2: Some(p2),
                                                p3: Some(no_ovf_my),
                                            },
                                        ) else {
                                            continue;
                                        };
                                        let Some(u_ord_rem) = self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: lhs_ord,
                                                b: rem_n,
                                            },
                                            ProofRule::OrderBasic {
                                                p1: Some(u_ord),
                                                p2: Some(u_my_rem),
                                            },
                                        ) else {
                                            continue;
                                        };
                                        if lhs_ord == sum_xy {
                                            return Some(u_ord_rem);
                                        }
                                        if let Some(eq_c) = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: lhs_ord,
                                                b: sum_xy,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        ) {
                                            if let Some(res) = self.try_emit(
                                                dag,
                                                Constraint::Ule {
                                                    a: sum_xy,
                                                    b: rem_n,
                                                },
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_ord_rem,
                                                    eq_idx: eq_c,
                                                },
                                            ) {
                                                return Some(res);
                                            }
                                        }
                                    }
                                }
                                None
                            });
                        if let Some(u_xy) = u_xy_opt {
                            // Prove `Add(sum_xy, net_d) <= b` (or `sum_xy <= b` if `net_d == 0`),
                            // then transport `Add(sum_xy, net_d) == a` via modular ring identities.
                            let lhs_target = if net_d == 0 {
                                sum_xy
                            } else {
                                let nd_n = dag.const_u64(net_d);
                                dag.alu_val(Width::W64, AluOp::Add, sum_xy, nd_n)
                            };
                            let u_lhs_b_opt = if net_d == 0 {
                                Some(u_xy)
                            } else {
                                let nd_n = dag.const_u64(net_d);
                                if let (Some(u_nd), Some(no_ovf)) = (
                                    self.prove_ule_depth(dag, nd_n, nd_n, 0),
                                    self.prove_no_overflow_add_depth(dag, rem_n, nd_n, 0),
                                ) {
                                    let rhs_d = dag.alu_val(Width::W64, AluOp::Add, rem_n, nd_n);
                                    self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: lhs_target,
                                            b: rhs_d,
                                        },
                                        ProofRule::AddSubOrder {
                                            p1: u_xy,
                                            p2: Some(u_nd),
                                            p3: Some(no_ovf),
                                        },
                                    )
                                    .and_then(|s_sum| {
                                        let eq_b = self.prove_eq(dag, rhs_d, b)?;
                                        self.try_emit(
                                            dag,
                                            Constraint::Ule { a: lhs_target, b },
                                            ProofRule::SubstConstraint {
                                                c_idx: s_sum,
                                                eq_idx: eq_b,
                                            },
                                        )
                                    })
                                } else {
                                    None
                                }
                            };
                            if let Some(u_lhs_b) = u_lhs_b_opt {
                                // Chain `lhs_target == Add(x0, AddrVal(y0, net_d)) == Add(AddrVal(x0, -k), AddrVal(y0, d)) == a`:
                                let eq_a_opt = self.prove_eq(dag, lhs_target, a).or_else(|| {
                                    let y_net = if net_d == 0 {
                                        y0
                                    } else {
                                        dag.addr_offset(y0, net_d)
                                    };
                                    let mid1 = dag.alu_val(Width::W64, AluOp::Add, x0, y_net);
                                    let av_flat =
                                        dag.addr_val(Some(x0), Some(y0), 1, net_d, u64::MAX);
                                    let e1 = self.prove_eq(dag, lhs_target, av_flat)?;
                                    let e2 = self.prove_eq(dag, av_flat, mid1)?;
                                    let neg_k_c = dag.const_u64(0u64.wrapping_sub(k));
                                    let add_nk_pos =
                                        dag.alu_val(Width::W64, AluOp::Add, neg_k_c, pos_side);
                                    let e_nk = self.prove_eq(dag, y_net, add_nk_pos)?;
                                    let mid2 = dag.alu_val(Width::W64, AluOp::Add, x0, add_nk_pos);
                                    let e3 = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: mid1, b: mid2 },
                                        ProofRule::Congruence {
                                            eq1: None,
                                            eq2: Some(e_nk),
                                            eq3: None,
                                            feq: None,
                                        },
                                    )?;
                                    let add_x_nk = dag.alu_val(Width::W64, AluOp::Add, x0, neg_k_c);
                                    let mid3 =
                                        dag.alu_val(Width::W64, AluOp::Add, add_x_nk, pos_side);
                                    let e4 = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: mid2, b: mid3 },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )?;
                                    let e_xnk = self.prove_eq(dag, add_x_nk, neg_side)?;
                                    let mid4 =
                                        dag.alu_val(Width::W64, AluOp::Add, neg_side, pos_side);
                                    let e5 = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: mid3, b: mid4 },
                                        ProofRule::Congruence {
                                            eq1: Some(e_xnk),
                                            eq2: None,
                                            eq3: None,
                                            feq: None,
                                        },
                                    )?;
                                    let e6 = if mid4 == a {
                                        None
                                    } else {
                                        self.prove_eq(dag, mid4, a)
                                    };
                                    let c1 = self.chain_eq(dag, Some(e1), Some(e2))?;
                                    let c2 = self.chain_eq(dag, Some(c1), Some(e3))?;
                                    let c3 = self.chain_eq(dag, Some(c2), Some(e4))?;
                                    let c4 = self.chain_eq(dag, Some(c3), Some(e5))?;
                                    self.chain_eq(dag, Some(c4), e6)
                                });
                                if let Some(eq_a) = eq_a_opt {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a, b },
                                        ProofRule::SubstConstraint {
                                            c_idx: u_lhs_b,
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
            // Peel `+d` from `Add(a1, AddrVal(y0, +d))` -> `Add(a1, y0) <= cb_val - d` (and commuted `Add(y0, a1)`).
            if let Some(SymNode::AddrVal {
                base: Some(y0),
                index: None,
                disp: d,
                mask: u64::MAX,
                ..
            }) = dag.nodes.get(b1 as usize).copied()
            {
                if d > 0 && d <= cb_val {
                    let rem_n = dag.const_u64(cb_val - d);
                    let sum_xy = dag.alu_val(Width::W64, AluOp::Add, a1, y0);
                    let u_xy_opt =
                        self.prove_ule_depth(dag, sum_xy, rem_n, depth - 1)
                            .or_else(|| {
                                let sum_yx = dag.alu_val(Width::W64, AluOp::Add, y0, a1);
                                let u_yx = self.prove_ule_depth(dag, sum_yx, rem_n, depth - 1)?;
                                let eq_c = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sum_yx,
                                        b: sum_xy,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )?;
                                self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: sum_xy,
                                        b: rem_n,
                                    },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_yx,
                                        eq_idx: eq_c,
                                    },
                                )
                            });
                    if let Some(u_xy) = u_xy_opt {
                        let d_n = dag.const_u64(d);
                        if let (Some(u_d), Some(no_ovf)) = (
                            self.prove_ule_depth(dag, d_n, d_n, 0),
                            self.prove_no_overflow_add_depth(dag, rem_n, d_n, 0),
                        ) {
                            let lhs_d = dag.alu_val(Width::W64, AluOp::Add, sum_xy, d_n);
                            let rhs_d = dag.alu_val(Width::W64, AluOp::Add, rem_n, d_n);
                            if let Some(s_sum) = self.try_emit(
                                dag,
                                Constraint::Ule { a: lhs_d, b: rhs_d },
                                ProofRule::AddSubOrder {
                                    p1: u_xy,
                                    p2: Some(u_d),
                                    p3: Some(no_ovf),
                                },
                            ) {
                                // `Add(Add(a1, y0), d) == AddrVal(a1, y0, 1, d) == Add(a1, AddrVal(y0, d)) == a`
                                let av_flat = dag.addr_val(Some(a1), Some(y0), 1, d, u64::MAX);
                                let eq_a_opt = self.prove_eq(dag, lhs_d, a).or_else(|| {
                                    let s1 = self.prove_eq(dag, lhs_d, av_flat)?;
                                    let s2 = self.prove_eq(dag, av_flat, a)?;
                                    self.chain_eq(dag, Some(s1), Some(s2))
                                });
                                let eq_b_opt = self.prove_eq(dag, rhs_d, b);
                                if let (Some(eq_a), Some(eq_b)) = (eq_a_opt, eq_b_opt) {
                                    if let Some(res) = self.transport_binary_constraint(
                                        dag,
                                        s_sum,
                                        lhs_d,
                                        a,
                                        Some(eq_a),
                                        rhs_d,
                                        b,
                                        Some(eq_b),
                                        |x, y| Constraint::Ule { a: x, b: y },
                                    ) {
                                        return Some(res);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Some(c2) = dag.const_of(b1) {
                if c2 <= cb_val {
                    let c1 = cb_val - c2;
                    let c1_n = dag.const_u64(c1);
                    let next_d = if matches!(
                        dag.nodes.get(a as usize).copied(),
                        Some(SymNode::AddrVal {
                            base: Some(_),
                            index: Some(_),
                            disp,
                            mask: u64::MAX,
                            ..
                        }) if disp > 0
                    ) {
                        depth
                    } else {
                        depth - 1
                    };
                    let u1_opt = self.prove_ule_depth(dag, a1, c1_n, next_d).or_else(|| {
                        if self.tight_const_max_of(dag, a1).is_some_and(|m1| m1 <= c1) {
                            self.prove_ule_const_add_tree(dag, a1, c1, 8)
                        } else {
                            None
                        }
                    });
                    if let Some(u1) = u1_opt {
                        let u2 = self.prove_ule_depth(dag, b1, b1, 0)?;
                        let no_ovf = self.prove_no_overflow_add_depth(dag, c1_n, b1, 0)?;
                        let sum_n = dag.alu_val(Width::W64, AluOp::Add, c1_n, b1);
                        let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, a1, b1);
                        let s_sum = self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: lhs_alu,
                                b: sum_n,
                            },
                            ProofRule::AddSubOrder {
                                p1: u1,
                                p2: Some(u2),
                                p3: Some(no_ovf),
                            },
                        )?;
                        let eq_a = self.prove_eq(dag, lhs_alu, a)?;
                        let eq_b = self.prove_eq(dag, sum_n, b)?;
                        return self.transport_binary_constraint(
                            dag,
                            s_sum,
                            lhs_alu,
                            a,
                            Some(eq_a),
                            sum_n,
                            b,
                            Some(eq_b),
                            |x, y| Constraint::Ule { a: x, b: y },
                        );
                    }
                }
            } else if let (Some(m1), Some(m2)) = (
                self.tight_const_max_of(dag, a1),
                self.tight_const_max_of(dag, b1),
            ) {
                if let Some(m_sum) = m1.checked_add(m2) {
                    if m_sum <= cb_val {
                        let c1_n = dag.const_u64(m1);
                        let c2_n = dag.const_u64(m2);
                        let u1_opt = self
                            .prove_ule_depth(dag, a1, c1_n, depth - 1)
                            .or_else(|| self.prove_ule_const_add_tree(dag, a1, m1, 8));
                        let u2_opt = u1_opt.and_then(|_| {
                            self.prove_ule_depth(dag, b1, c2_n, depth - 1)
                                .or_else(|| self.prove_ule_const_add_tree(dag, b1, m2, 8))
                        });
                        if let (Some(u1), Some(u2)) = (u1_opt, u2_opt) {
                            if let Some(no_ovf) =
                                self.prove_no_overflow_add_depth(dag, c1_n, c2_n, 0)
                            {
                                let sum_n = dag.alu_val(Width::W64, AluOp::Add, c1_n, c2_n);
                                let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, a1, b1);
                                if let Some(s_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: lhs_alu,
                                        b: sum_n,
                                    },
                                    ProofRule::AddSubOrder {
                                        p1: u1,
                                        p2: Some(u2),
                                        p3: Some(no_ovf),
                                    },
                                ) {
                                    let sum_c = dag.const_u64(m_sum);
                                    if let (Some(eq_a), Some(eq_sum)) = (
                                        self.prove_eq(dag, lhs_alu, a),
                                        self.prove_eq(dag, sum_n, sum_c),
                                    ) {
                                        if let Some(u_a_sumc) = self.transport_binary_constraint(
                                            dag,
                                            s_sum,
                                            lhs_alu,
                                            a,
                                            Some(eq_a),
                                            sum_n,
                                            sum_c,
                                            Some(eq_sum),
                                            |x, y| Constraint::Ule { a: x, b: y },
                                        ) {
                                            if sum_c == b {
                                                return Some(u_a_sumc);
                                            }
                                            if let Some(u_sc_b) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a: sum_c, b },
                                                ProofRule::EvalConst {
                                                    eq1: None,
                                                    eq2: None,
                                                    eq3: None,
                                                },
                                            ) {
                                                if let Some(res) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a, b },
                                                    ProofRule::OrderBasic {
                                                        p1: Some(u_a_sumc),
                                                        p2: Some(u_sc_b),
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
            // Re-associate left-nested sums `((x + y) + b1) <= cb_val` and
            // `(((x + y) + z) + d) <= cb_val` into `x + (y + b1)` / `x + (y + (z + d))`
            // ONLY when an inner non-const term appears as the RHS of a `Sub(t, term)` node
            // (so correlated terms like `hdr_len + (v_iter * 8 + d) <= 2048` can cancel
            // without creating nodes or recursing on unrelated wrong-region checks).
            let has_sub_with_rhs_direct = |dag: &SymDag, rhs: u16, limit: u64| -> bool {
                if dag.const_of(rhs).is_some() {
                    return false;
                }
                let lim_plus = limit.saturating_add(1);
                dag.nodes.iter().any(|n| {
                    matches!(
                        *n,
                        SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: t,
                            b: p,
                            cf_in: AbsFlagPub::Const(false),
                        } if p == rhs && self.tight_const_max_of(dag, t).is_some_and(|mt| mt <= lim_plus)
                    )
                })
            };
            let has_sub_with_rhs = |dag: &SymDag, rhs: u16, limit: u64| -> bool {
                if has_sub_with_rhs_direct(dag, rhs, limit) {
                    return true;
                }
                match dag.nodes.get(rhs as usize).copied() {
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: ra,
                        b: rb,
                        cf_in: AbsFlagPub::Const(false),
                    })
                    | Some(SymNode::AddrVal {
                        base: Some(ra),
                        index: Some(rb),
                        mask: u64::MAX,
                        ..
                    }) => {
                        has_sub_with_rhs_direct(dag, ra, limit)
                            || has_sub_with_rhs_direct(dag, rb, limit)
                    }
                    _ => false,
                }
            };
            if depth >= 2 {
                let mut reassoc_cands: Vec<(u16, u16)> = Vec::new();
                if let Some((y, z)) = split_add(dag, b1) {
                    if let Some(ma) = self.tight_const_max_of(dag, a1) {
                        if ma > 0
                            && ma <= cb_val
                            && (has_sub_with_rhs(dag, y, cb_val - ma)
                                || has_sub_with_rhs(dag, z, cb_val - ma))
                        {
                            reassoc_cands.push((a1, b1));
                        }
                    }
                }
                if let Some((y, z)) = split_add(dag, a1) {
                    if let Some(mb) = self.tight_const_max_of(dag, b1) {
                        if mb > 0
                            && mb <= cb_val
                            && (has_sub_with_rhs(dag, y, cb_val - mb)
                                || has_sub_with_rhs(dag, z, cb_val - mb))
                        {
                            reassoc_cands.push((b1, a1));
                        }
                    }
                }
                if let Some((x, y)) = split_add(dag, a1) {
                    if dag.const_of(b1).is_none() {
                        if dag.const_of(x).is_none() {
                            if let Some(mx) = self.tight_const_max_of(dag, x) {
                                if mx > 0 && mx <= cb_val && has_sub_with_rhs(dag, y, cb_val - mx) {
                                    let yb1 = dag.alu_val(Width::W64, AluOp::Add, y, b1);
                                    reassoc_cands.push((x, yb1));
                                }
                            }
                        }
                        if dag.const_of(y).is_none() {
                            if let Some(my) = self.tight_const_max_of(dag, y) {
                                if my > 0 && my <= cb_val && has_sub_with_rhs(dag, x, cb_val - my) {
                                    let xb1 = dag.alu_val(Width::W64, AluOp::Add, x, b1);
                                    reassoc_cands.push((y, xb1));
                                }
                            }
                        }
                    } else if let Some((x0, y0)) = split_add(dag, x) {
                        if dag.const_of(x0).is_none() {
                            if let Some(mx0) = self.tight_const_max_of(dag, x0) {
                                if mx0 > 0
                                    && mx0 <= cb_val
                                    && has_sub_with_rhs(dag, y0, cb_val - mx0)
                                {
                                    let yb1 = dag.alu_val(Width::W64, AluOp::Add, y, b1);
                                    let y0_rest = dag.alu_val(Width::W64, AluOp::Add, y0, yb1);
                                    reassoc_cands.push((x0, y0_rest));
                                }
                            }
                        }
                        if dag.const_of(y0).is_none() {
                            if let Some(my0) = self.tight_const_max_of(dag, y0) {
                                if my0 > 0
                                    && my0 <= cb_val
                                    && has_sub_with_rhs(dag, x0, cb_val - my0)
                                {
                                    let yb1 = dag.alu_val(Width::W64, AluOp::Add, y, b1);
                                    let x0_rest = dag.alu_val(Width::W64, AluOp::Add, x0, yb1);
                                    reassoc_cands.push((y0, x0_rest));
                                }
                            }
                        }
                    }
                }
                for (xp, rest) in reassoc_cands {
                    if let Some(mx) = self.tight_const_max_of(dag, xp) {
                        if mx > 0 && mx <= cb_val {
                            let rem_c = cb_val - mx;
                            let mx_n = dag.const_u64(mx);
                            let rem_n = dag.const_u64(rem_c);
                            if let Some(u2) = self.prove_ule_depth(dag, rest, rem_n, depth - 1) {
                                if let Some(u1) = self.prove_ule_depth(dag, xp, mx_n, depth - 1) {
                                    if let Some(no_ovf) =
                                        self.prove_no_overflow_add_depth(dag, mx_n, rem_n, 0)
                                    {
                                        let sum_n =
                                            dag.alu_val(Width::W64, AluOp::Add, mx_n, rem_n);
                                        let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, xp, rest);
                                        if let Some(s_sum) = self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: lhs_alu,
                                                b: sum_n,
                                            },
                                            ProofRule::AddSubOrder {
                                                p1: u1,
                                                p2: Some(u2),
                                                p3: Some(no_ovf),
                                            },
                                        ) {
                                            if let (Some(eq_a), Some(eq_b)) = (
                                                self.prove_eq(dag, lhs_alu, a),
                                                self.prove_eq(dag, sum_n, b),
                                            ) {
                                                if let Some(res) = self.transport_binary_constraint(
                                                    dag,
                                                    s_sum,
                                                    lhs_alu,
                                                    a,
                                                    Some(eq_a),
                                                    sum_n,
                                                    b,
                                                    Some(eq_b),
                                                    |p, q| Constraint::Ule { a: p, b: q },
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
            if depth > 0 {
                // Sub-cancellation: `p1 + q1 <= cb_val` when `rem = Sub(t, p1)` exists with
                // `t <= cb_val`, `q1 <= rem`, and `NoOverflowAdd(p1, rem)`.
                // Also handle left-associated `(x + y) + z <= cb_val` when `rem = Sub(t, x)` and `y + z <= rem`!
                let mut sub_cancel_pairs: Vec<(u16, u16, bool)> =
                    vec![(a1, b1, false), (b1, a1, false)];
                if let Some((x, y)) = split_add(dag, a1) {
                    if dag.const_of(x).is_none() {
                        let yz = dag.alu_val(Width::W64, AluOp::Add, y, b1);
                        sub_cancel_pairs.push((x, yz, true));
                    }
                    if dag.const_of(y).is_none() {
                        let xz = dag.alu_val(Width::W64, AluOp::Add, x, b1);
                        sub_cancel_pairs.push((y, xz, true));
                    }
                }
                if let Some((x, y)) = split_add(dag, b1) {
                    if dag.const_of(x).is_none() {
                        let yz = dag.alu_val(Width::W64, AluOp::Add, y, a1);
                        sub_cancel_pairs.push((x, yz, true));
                    }
                    if dag.const_of(y).is_none() {
                        let xz = dag.alu_val(Width::W64, AluOp::Add, x, a1);
                        sub_cancel_pairs.push((y, xz, true));
                    }
                }
                let n_nodes = dag.nodes.len();
                for (p1, q1, is_reassoc) in sub_cancel_pairs {
                    if dag.const_of(p1).is_some() {
                        continue;
                    }
                    for ni in 0..n_nodes {
                        let Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: t,
                            b: p1_s,
                            cf_in: AbsFlagPub::Const(false),
                        }) = dag.nodes.get(ni).copied()
                        else {
                            continue;
                        };
                        if p1_s != p1 {
                            continue;
                        }
                        let Some(mt) = self.tight_const_max_of(dag, t) else {
                            continue;
                        };
                        let rem = ni as u16;
                        if mt <= cb_val {
                            let u_q_rem_opt = self
                                .prove_ule_depth(dag, q1, rem, depth - 1)
                                .or_else(|| {
                                    // Direct 1-hop `ule_by_lhs` transitivity (`q1 <= mid <= rem`)
                                    // without extra recursion when `depth - 1 == 0`.
                                    let s1s: Vec<u16> =
                                        self.ule_by_lhs.get(&q1).cloned().unwrap_or_default();
                                    for s1 in s1s {
                                        let Constraint::Ule { b: mid, .. } =
                                            self.steps[s1 as usize].out
                                        else {
                                            continue;
                                        };
                                        if let Some(s2) = self.prove_ule_depth(dag, mid, rem, 0) {
                                            if let Some(res) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a: q1, b: rem },
                                                ProofRule::OrderBasic {
                                                    p1: Some(s1),
                                                    p2: Some(s2),
                                                },
                                            ) {
                                                return Some(res);
                                            }
                                        }
                                    }
                                    None
                                })
                                .or_else(|| {
                                    if let Some(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        a: qa,
                                        b: qb,
                                        cf_in: AbsFlagPub::Const(false),
                                    }) = dag.nodes.get(q1 as usize).copied()
                                    {
                                        let q_comm = dag.alu_val(Width::W64, AluOp::Add, qb, qa);
                                        let u_c = self
                                            .prove_ule_depth(dag, q_comm, rem, depth - 1)
                                            .or_else(|| {
                                                let s1s: Vec<u16> = self
                                                    .ule_by_lhs
                                                    .get(&q_comm)
                                                    .cloned()
                                                    .unwrap_or_default();
                                                for s1 in s1s {
                                                    let Constraint::Ule { b: mid, .. } =
                                                        self.steps[s1 as usize].out
                                                    else {
                                                        continue;
                                                    };
                                                    if let Some(s2) =
                                                        self.prove_ule_depth(dag, mid, rem, 0)
                                                    {
                                                        if let Some(res) = self.try_emit(
                                                            dag,
                                                            Constraint::Ule { a: q_comm, b: rem },
                                                            ProofRule::OrderBasic {
                                                                p1: Some(s1),
                                                                p2: Some(s2),
                                                            },
                                                        ) {
                                                            return Some(res);
                                                        }
                                                    }
                                                }
                                                None
                                            })?;
                                        let eq_c = self.try_emit(
                                            dag,
                                            Constraint::Eq { a: q_comm, b: q1 },
                                            ProofRule::RingAddrId { aux_node: None },
                                        )?;
                                        self.try_emit(
                                            dag,
                                            Constraint::Ule { a: q1, b: rem },
                                            ProofRule::SubstConstraint {
                                                c_idx: u_c,
                                                eq_idx: eq_c,
                                            },
                                        )
                                    } else {
                                        None
                                    }
                                });
                            if let Some(u_q_rem) = u_q_rem_opt {
                                if let Some(u_t) = self.prove_ule_depth(dag, t, b, depth - 1) {
                                    if let Some(no_ovf) =
                                        self.prove_no_overflow_add_depth(dag, p1, rem, depth.max(2))
                                    {
                                        if let Some(u_p1) = self.prove_ule_depth(dag, p1, p1, 0) {
                                            let lhs_alu =
                                                dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                                            let rhs_alu =
                                                dag.alu_val(Width::W64, AluOp::Add, p1, rem);
                                            if let Some(s_sum) = self.try_emit(
                                                dag,
                                                Constraint::Ule {
                                                    a: lhs_alu,
                                                    b: rhs_alu,
                                                },
                                                ProofRule::AddSubOrder {
                                                    p1: u_p1,
                                                    p2: Some(u_q_rem),
                                                    p3: Some(no_ovf),
                                                },
                                            ) {
                                                if let (Some(eq_a), Some(eq_t)) = (
                                                    self.prove_eq(dag, lhs_alu, a).or_else(|| {
                                                        let sf = self.try_emit(
                                                            dag,
                                                            Constraint::Eq { a, b: lhs_alu },
                                                            ProofRule::RingAddrId {
                                                                aux_node: None,
                                                            },
                                                        )?;
                                                        self.emit_eq_sym(dag, sf)
                                                    }),
                                                    self.prove_eq(dag, rhs_alu, t),
                                                ) {
                                                    if let Some(u_a_t) = self
                                                        .transport_binary_constraint(
                                                            dag,
                                                            s_sum,
                                                            lhs_alu,
                                                            a,
                                                            Some(eq_a),
                                                            rhs_alu,
                                                            t,
                                                            Some(eq_t),
                                                            |p, q| Constraint::Ule { a: p, b: q },
                                                        )
                                                    {
                                                        if let Some(res) = self.try_emit(
                                                            dag,
                                                            Constraint::Ule { a, b },
                                                            ProofRule::OrderBasic {
                                                                p1: Some(u_a_t),
                                                                p2: Some(u_t),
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
                        } else if cb_val < u64::MAX && mt == cb_val + 1 {
                            // Strict sub-cancellation: `q1 < rem` && `t <= cb_val + 1` ==>
                            // `p1 + q1 < p1 + rem == t <= cb_val + 1` ==> `p1 + q1 <= cb_val`.
                            let cb1_n = dag.const_u64(cb_val + 1);
                            let q_depth = if q1 < a {
                                depth.max(2)
                            } else if is_reassoc {
                                depth.max(1)
                            } else {
                                depth - 1
                            };
                            if let Some(ult_q_rem) = self.prove_ult_depth(dag, q1, rem, q_depth) {
                                if let Some(u_t) = self.prove_ule_depth(dag, t, cb1_n, depth.max(1))
                                {
                                    if let Some(no_ovf) =
                                        self.prove_no_overflow_add_depth(dag, p1, rem, depth.max(1))
                                    {
                                        if let Some(u_p1) = self.prove_ule_depth(dag, p1, p1, 0) {
                                            let lhs_alu =
                                                dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                                            let rhs_alu =
                                                dag.alu_val(Width::W64, AluOp::Add, p1, rem);
                                            if let Some(s_sum) = self.try_emit(
                                                dag,
                                                Constraint::Ult {
                                                    a: lhs_alu,
                                                    b: rhs_alu,
                                                },
                                                ProofRule::AddSubOrder {
                                                    p1: u_p1,
                                                    p2: Some(ult_q_rem),
                                                    p3: Some(no_ovf),
                                                },
                                            ) {
                                                if let (Some(eq_a), Some(eq_t)) = (
                                                    self.prove_eq(dag, lhs_alu, a).or_else(|| {
                                                        let sf = self.try_emit(
                                                            dag,
                                                            Constraint::Eq { a, b: lhs_alu },
                                                            ProofRule::RingAddrId {
                                                                aux_node: None,
                                                            },
                                                        )?;
                                                        self.emit_eq_sym(dag, sf)
                                                    }),
                                                    self.prove_eq(dag, rhs_alu, t),
                                                ) {
                                                    if let Some(ult_a_t) = self
                                                        .transport_binary_constraint(
                                                            dag,
                                                            s_sum,
                                                            lhs_alu,
                                                            a,
                                                            Some(eq_a),
                                                            rhs_alu,
                                                            t,
                                                            Some(eq_t),
                                                            |p, q| Constraint::Ult { a: p, b: q },
                                                        )
                                                    {
                                                        if let Some(ult_a_cb1) = self.try_emit(
                                                            dag,
                                                            Constraint::Ult { a, b: cb1_n },
                                                            ProofRule::OrderBasic {
                                                                p1: Some(ult_a_t),
                                                                p2: Some(u_t),
                                                            },
                                                        ) {
                                                            let const_1 = dag.const_u64(1);
                                                            let sub_pred = dag.alu_val(
                                                                Width::W64,
                                                                AluOp::Sub,
                                                                cb1_n,
                                                                const_1,
                                                            );
                                                            if let (Some(s_sub), Some(eq_sub)) = (
                                                                self.try_emit(
                                                                    dag,
                                                                    Constraint::Ule {
                                                                        a,
                                                                        b: sub_pred,
                                                                    },
                                                                    ProofRule::SuccPredOrder {
                                                                        p_idx: ult_a_cb1,
                                                                        const_node: const_1,
                                                                    },
                                                                ),
                                                                self.try_emit(
                                                                    dag,
                                                                    Constraint::Eq {
                                                                        a: sub_pred,
                                                                        b,
                                                                    },
                                                                    ProofRule::EvalConst {
                                                                        eq1: None,
                                                                        eq2: None,
                                                                        eq3: None,
                                                                    },
                                                                ),
                                                            ) {
                                                                if let Some(res) = self.try_emit(
                                                                    dag,
                                                                    Constraint::Ule { a, b },
                                                                    ProofRule::SubstConstraint {
                                                                        c_idx: s_sub,
                                                                        eq_idx: eq_sub,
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
        }

        let mut pairs = vec![(a1, b1), (b1, a1)];
        if let Some(d) = dag.const_of(b1) {
            if (2..=8).contains(&d) {
                if let Some(c1_idx) = dag.nodes.iter().position(|n| *n == SymNode::Const(1)) {
                    let c1 = c1_idx as u16;
                    if dag.nodes.contains(&SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: b,
                        b: c1,
                        cf_in: AbsFlagPub::Const(false),
                    }) {
                        let a1_dm1 = dag.addr_offset(a1, d - 1);
                        pairs.push((c1, a1_dm1));
                    }
                }
            }
        }
        if let Some((x, y)) = split_add(dag, a1) {
            let yb1 = dag.alu_val(Width::W64, AluOp::Add, y, b1);
            let xb1 = dag.alu_val(Width::W64, AluOp::Add, x, b1);
            pairs.push((x, yb1));
            pairs.push((y, xb1));
        }
        let as_flat_sum = |dag: &SymDag, n: u16| -> Option<(u16, Option<u16>, u64)> {
            match dag.nodes.get(n as usize).copied()? {
                SymNode::AddrVal {
                    base: Some(u),
                    index: v_opt,
                    scale: 1,
                    disp,
                    mask: u64::MAX,
                } => Some((u, v_opt, disp)),
                SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: x,
                    b: y,
                    cf_in: AbsFlagPub::Const(false),
                } => {
                    if let Some(cx) = dag.const_of(x) {
                        let (v, dv) = dag.as_base_plus_disp(y);
                        Some((v, None, cx.wrapping_add(dv)))
                    } else if let Some(cy) = dag.const_of(y) {
                        let (u, du) = dag.as_base_plus_disp(x);
                        Some((u, None, du.wrapping_add(cy)))
                    } else {
                        let (u, du) = dag.as_base_plus_disp(x);
                        let (v, dv) = dag.as_base_plus_disp(y);
                        Some((u, Some(v), du.wrapping_add(dv)))
                    }
                }
                _ => None,
            }
        };
        let (na_flat, _) = self.normalize_node(dag, a);
        let mut flat_av_hint: Option<u16> = None;
        if let Some((au, av_opt, da)) = as_flat_sum(dag, na_flat) {
            if da > 0 && da < (1u64 << 32) {
                if let Some(adj) = self.eq_adj.get(&b).cloned() {
                    for (ea, _, _) in adj {
                        if let Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: x,
                            cf_in: AbsFlagPub::Const(false),
                            ..
                        }) = dag.nodes.get(ea as usize).copied()
                        {
                            let (nx, _) = self.normalize_node(dag, x);
                            let dx_opt = match as_flat_sum(dag, nx) {
                                Some((xu, xv_opt, dx))
                                    if dx <= da
                                        && ((au == xu && av_opt == xv_opt)
                                            || (av_opt == Some(xu) && xv_opt == Some(au))) =>
                                {
                                    Some(dx)
                                }
                                _ if av_opt.is_none() && nx == au => Some(0),
                                _ => None,
                            };
                            if let Some(dx) = dx_opt {
                                let rem_d = dag.const_u64(da - dx);
                                if !pairs.contains(&(x, rem_d)) {
                                    pairs.push((x, rem_d));
                                    if flat_av_hint.is_none() {
                                        flat_av_hint =
                                            Some(dag.addr_val(Some(au), av_opt, 1, da, u64::MAX));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        let eq_b_cands: Vec<(u16, u16, bool)> = self.eq_adj.get(&b).cloned().unwrap_or_default();
        for &(p1, q1) in &pairs {
            if depth > 0 {
                for &(ea, eq_idx, fwd) in &eq_b_cands {
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: x,
                        b: y,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(ea as usize).copied()
                    {
                        if x == p1 || y == p1 {
                            let (rem, rhs_node) = if x == p1 {
                                (y, ea)
                            } else {
                                (x, dag.alu_val(Width::W64, AluOp::Add, p1, x))
                            };
                            if let Some(u_b1_rem) = self.prove_ule_depth(dag, q1, rem, depth - 1) {
                                if let Some(no_ovf) =
                                    self.prove_no_overflow_add_depth(dag, p1, rem, depth - 1)
                                {
                                    if let Some(u_a1) = self.prove_ule_depth(dag, p1, p1, 0) {
                                        let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                                        if let Some(s_sum) = self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: lhs_alu,
                                                b: rhs_node,
                                            },
                                            ProofRule::AddSubOrder {
                                                p1: u_a1,
                                                p2: Some(u_b1_rem),
                                                p3: Some(no_ovf),
                                            },
                                        ) {
                                            let eq_ea_b = if fwd {
                                                self.emit_eq_sym(dag, eq_idx)
                                            } else {
                                                Some(eq_idx)
                                            };
                                            let eq_rhs_b = if rhs_node == ea {
                                                eq_ea_b
                                            } else {
                                                let e_comm = self.prove_eq(dag, rhs_node, ea);
                                                self.chain_eq(dag, e_comm, eq_ea_b)
                                            };
                                            let eq_a_for_transport = if lhs_alu == a {
                                                Some(None)
                                            } else {
                                                self.prove_eq(dag, lhs_alu, a)
                                                    .or_else(|| {
                                                        let av = flat_av_hint?;
                                                        let e1 = self.prove_eq(dag, lhs_alu, av)?;
                                                        let e2 = self.prove_eq(dag, av, a)?;
                                                        self.chain_eq(dag, Some(e1), Some(e2))
                                                    })
                                                    .map(Some)
                                            };
                                            if let (Some(eq_a_opt), Some(eq_rb)) =
                                                (eq_a_for_transport, eq_rhs_b)
                                            {
                                                if let Some(res) = self.transport_binary_constraint(
                                                    dag,
                                                    s_sum,
                                                    lhs_alu,
                                                    a,
                                                    eq_a_opt,
                                                    rhs_node,
                                                    b,
                                                    Some(eq_rb),
                                                    |p, q| Constraint::Ule { a: p, b: q },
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
            // Bounded-sum `AddMono` for `Ule`:
            // `Ule(Add(p1, r), b) + NoOverflowAdd(p1, r) + Ule(q1, r) ==> Ule(Add(p1, q1), b)`.
            if depth > 0 {
                let cb_val = dag.const_of(b);
                let mut sum_ub_cands: Vec<(u16, u16, u16, u16)> = Vec::new();
                let push_cands = |sis: &[u16], ub_rhs: u16, out: &mut Vec<(u16, u16, u16, u16)>| {
                    for &si in sis {
                        if let Constraint::Ule { a: sum_pr, b: ub } = self.steps[si as usize].out {
                            if ub == ub_rhs {
                                let matched = match dag.nodes.get(sum_pr as usize).copied() {
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        a: sx,
                                        b: sy,
                                        cf_in: AbsFlagPub::Const(false),
                                    }) => Some((sx, sy)),
                                    Some(SymNode::AddrVal {
                                        base: Some(sx),
                                        index: Some(sy),
                                        scale: 1,
                                        disp: 0,
                                        mask: u64::MAX,
                                    }) => Some((sx, sy)),
                                    _ => None,
                                };
                                if let Some((sx, sy)) = matched {
                                    if sx == p1 && sy != q1 {
                                        out.push((si, sum_pr, sy, ub_rhs));
                                    } else if sy == p1 && sx != q1 {
                                        out.push((si, sum_pr, sx, ub_rhs));
                                    }
                                }
                            }
                        }
                    }
                };
                if let Some(sis) = self.ule_by_rhs.get(&b) {
                    push_cands(sis, b, &mut sum_ub_cands);
                }
                if let Some(cbv) = cb_val {
                    for (&ub_rhs, sis) in &self.ule_by_rhs {
                        if ub_rhs != b && dag.const_of(ub_rhs).is_some_and(|cv| cv <= cbv) {
                            push_cands(sis, ub_rhs, &mut sum_ub_cands);
                        }
                    }
                }
                for (ule_sum_b, sum_pr, r, ub_rhs) in sum_ub_cands {
                    if let Some(u_q_r) = self.prove_ule_depth(dag, q1, r, depth - 1) {
                        if let Some(no_ovf) =
                            self.prove_no_overflow_add_depth(dag, p1, r, depth - 1)
                        {
                            if let Some(u_p1) = self.prove_ule_depth(dag, p1, p1, 0) {
                                let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                                let rhs_alu = dag.alu_val(Width::W64, AluOp::Add, p1, r);
                                if let Some(s_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: lhs_alu,
                                        b: rhs_alu,
                                    },
                                    ProofRule::AddSubOrder {
                                        p1: u_p1,
                                        p2: Some(u_q_r),
                                        p3: Some(no_ovf),
                                    },
                                ) {
                                    let s_to_sum = if rhs_alu == sum_pr {
                                        Some(s_sum)
                                    } else {
                                        self.prove_eq(dag, rhs_alu, sum_pr).and_then(|eq_r| {
                                            self.try_emit(
                                                dag,
                                                Constraint::Ule {
                                                    a: lhs_alu,
                                                    b: sum_pr,
                                                },
                                                ProofRule::SubstConstraint {
                                                    c_idx: s_sum,
                                                    eq_idx: eq_r,
                                                },
                                            )
                                        })
                                    };
                                    if let Some(s_to_sum) = s_to_sum {
                                        if let Some(s_to_ub) = self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: lhs_alu,
                                                b: ub_rhs,
                                            },
                                            ProofRule::OrderBasic {
                                                p1: Some(s_to_sum),
                                                p2: Some(ule_sum_b),
                                            },
                                        ) {
                                            let s_to_b_opt = if ub_rhs == b {
                                                Some(s_to_ub)
                                            } else {
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a: ub_rhs, b },
                                                    ProofRule::EvalConst {
                                                        eq1: None,
                                                        eq2: None,
                                                        eq3: None,
                                                    },
                                                )
                                                .and_then(|u_ub_b| {
                                                    self.try_emit(
                                                        dag,
                                                        Constraint::Ule { a: lhs_alu, b },
                                                        ProofRule::OrderBasic {
                                                            p1: Some(s_to_ub),
                                                            p2: Some(u_ub_b),
                                                        },
                                                    )
                                                })
                                            };
                                            if let Some(s_to_b) = s_to_b_opt {
                                                if lhs_alu == a {
                                                    return Some(s_to_b);
                                                }
                                                let eq_a_opt =
                                                    self.prove_eq(dag, lhs_alu, a).or_else(|| {
                                                        let av = flat_av_hint?;
                                                        let e1 = self.prove_eq(dag, lhs_alu, av)?;
                                                        let e2 = self.prove_eq(dag, av, a)?;
                                                        self.chain_eq(dag, Some(e1), Some(e2))
                                                    });
                                                if let Some(eq_a) = eq_a_opt {
                                                    if let Some(res) = self.try_emit(
                                                        dag,
                                                        Constraint::Ule { a, b },
                                                        ProofRule::SubstConstraint {
                                                            c_idx: s_to_b,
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
                }
                // Generalize: `Ule(Add(sx, sy), b) + NoOverflowAdd(sx, sy) + Ule(p1, sx) + Ule(q1, sy) ==> Ule(Add(p1, q1), b)`.
                let gen_sum_cands: Vec<(u16, u16, u16, u16)> = self
                    .ule_by_rhs
                    .get(&b)
                    .into_iter()
                    .flatten()
                    .filter_map(|&si| {
                        if let Constraint::Ule { a: sum_pr, b: ub } = self.steps[si as usize].out {
                            if ub == b {
                                let matched = match dag.nodes.get(sum_pr as usize).copied() {
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        a: sx,
                                        b: sy,
                                        cf_in: AbsFlagPub::Const(false),
                                    }) => Some((sx, sy)),
                                    Some(SymNode::AddrVal {
                                        base: Some(sx),
                                        index: Some(sy),
                                        scale: 1,
                                        disp: 0,
                                        mask: u64::MAX,
                                    }) => Some((sx, sy)),
                                    _ => None,
                                };
                                if let Some((sx, sy)) = matched {
                                    return Some((si, sum_pr, sx, sy));
                                }
                            }
                        }
                        None
                    })
                    .collect();
                for (ule_sum_b, sum_pr, sx0, sy0) in gen_sum_cands {
                    for (sx, sy) in [(sx0, sy0), (sy0, sx0)] {
                        if let (Some(u_p_sx), Some(u_q_sy), Some(no_ovf)) = (
                            self.prove_ule_depth(dag, p1, sx, depth - 1),
                            self.prove_ule_depth(dag, q1, sy, depth - 1),
                            self.prove_no_overflow_add_depth(dag, sx, sy, depth - 1),
                        ) {
                            let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                            let rhs_alu = dag.alu_val(Width::W64, AluOp::Add, sx, sy);
                            if let Some(s_sum) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: lhs_alu,
                                    b: rhs_alu,
                                },
                                ProofRule::AddSubOrder {
                                    p1: u_p_sx,
                                    p2: Some(u_q_sy),
                                    p3: Some(no_ovf),
                                },
                            ) {
                                let s_to_sum = if rhs_alu == sum_pr {
                                    Some(s_sum)
                                } else {
                                    self.prove_eq(dag, rhs_alu, sum_pr).and_then(|eq_r| {
                                        self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: lhs_alu,
                                                b: sum_pr,
                                            },
                                            ProofRule::SubstConstraint {
                                                c_idx: s_sum,
                                                eq_idx: eq_r,
                                            },
                                        )
                                    })
                                };
                                if let Some(s_to_sum) = s_to_sum {
                                    if let Some(s_to_b) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: lhs_alu, b },
                                        ProofRule::OrderBasic {
                                            p1: Some(s_to_sum),
                                            p2: Some(ule_sum_b),
                                        },
                                    ) {
                                        if lhs_alu == a {
                                            return Some(s_to_b);
                                        }
                                        let eq_a_opt =
                                            self.prove_eq(dag, lhs_alu, a).or_else(|| {
                                                let av = flat_av_hint?;
                                                let e1 = self.prove_eq(dag, lhs_alu, av)?;
                                                let e2 = self.prove_eq(dag, av, a)?;
                                                self.chain_eq(dag, Some(e1), Some(e2))
                                            });
                                        if let Some(eq_a) = eq_a_opt {
                                            if let Some(res) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a, b },
                                                ProofRule::SubstConstraint {
                                                    c_idx: s_to_b,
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
            if let Some(SymNode::AluVal {
                bin_op: AluOp::And,
                w: Width::W64,
                a: x_and,
                b: m1_n,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(p1 as usize).copied()
            {
                if let Some(cm1) = dag.const_of(m1_n) {
                    let comp_masks =
                        self.collect_disjoint_and_masks(dag, x_and, cm1, x_and == b, depth);
                    if !comp_masks.is_empty() {
                        let u_x_b_opt = if x_and == b {
                            Some(None)
                        } else {
                            self.prove_ule_depth(dag, x_and, b, depth - 1).map(Some)
                        };
                        if let Some(u_x_b) = u_x_b_opt {
                            for cand_cm2 in comp_masks {
                                let comp_m = dag.const_u64(cand_cm2);
                                let rem_and = dag.alu_val(Width::W64, AluOp::And, x_and, comp_m);
                                let u_q_rem_opt = if depth > 0 {
                                    self.prove_ule_depth(dag, q1, rem_and, depth - 1)
                                } else {
                                    self.prove_ule_depth(dag, q1, rem_and, 0)
                                };
                                if let Some(u_q_rem) = u_q_rem_opt {
                                    let sum_split =
                                        dag.alu_val(Width::W64, AluOp::Add, p1, rem_and);
                                    if let Some(no_ovf) = self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd { a: p1, b: rem_and },
                                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                    ) {
                                        if let Some(u_p1) = self.prove_ule_depth(dag, p1, p1, 0) {
                                            let lhs_alu =
                                                dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                                            if let Some(s_sum) = self.try_emit(
                                                dag,
                                                Constraint::Ule {
                                                    a: lhs_alu,
                                                    b: sum_split,
                                                },
                                                ProofRule::AddSubOrder {
                                                    p1: u_p1,
                                                    p2: Some(u_q_rem),
                                                    p3: Some(no_ovf),
                                                },
                                            ) {
                                                if let Some(res) = self.finish_disjoint_and_sum(
                                                    dag, a, b, x_and, cm1, cand_cm2, p1, q1,
                                                    rem_and, u_x_b, s_sum, false,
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

        if depth > 0
            && !matches!(
                dag.nodes.get(b as usize).copied(),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    ..
                })
            )
        {
            for &(p1, q1) in &pairs {
                let mut totals = Vec::new();
                let b_has_sub = dag.nodes.contains(&SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: b,
                    b: p1,
                    cf_in: AbsFlagPub::Const(false),
                });
                if dag.const_of(b).is_none() || b_has_sub {
                    totals.push(b);
                }
                if depth >= 2 && dag.const_of(p1).is_none() {
                    for nd in &dag.nodes {
                        if let SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: cand,
                            b: sb,
                            cf_in: AbsFlagPub::Const(false),
                        } = *nd
                        {
                            if sb == p1 && cand != b && !totals.contains(&cand) {
                                totals.push(cand);
                            }
                        }
                    }
                }
                for tot in totals {
                    if self.steps.len() >= 15_000 {
                        break;
                    }
                    let u_tot_b_opt = if tot == b {
                        Some(None)
                    } else {
                        self.prove_ule_depth(dag, tot, b, 1).map(Some)
                    };
                    let Some(u_tot_b) = u_tot_b_opt else {
                        continue;
                    };
                    if let Some(u_a1_tot) = self.prove_ule_depth(dag, p1, tot, depth - 1) {
                        let rem = dag.alu_val(Width::W64, AluOp::Sub, tot, p1);
                        let rem_depth = if dag.const_of(tot).is_some() || b_has_sub {
                            depth - 1
                        } else {
                            (depth - 1).min(1)
                        };
                        if let Some(u_b1_rem) = self.prove_ule_depth(dag, q1, rem, rem_depth) {
                            if let Some(no_ovf) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a: p1, b: rem },
                                ProofRule::AddSubOrder {
                                    p1: u_a1_tot,
                                    p2: None,
                                    p3: None,
                                },
                            ) {
                                let Some(u_a1) = self.prove_ule_depth(dag, p1, p1, 0) else {
                                    continue;
                                };
                                let ea = dag.alu_val(Width::W64, AluOp::Add, p1, rem);
                                let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                                let Some(s_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: lhs_alu, b: ea },
                                    ProofRule::AddSubOrder {
                                        p1: u_a1,
                                        p2: Some(u_b1_rem),
                                        p3: Some(no_ovf),
                                    },
                                ) else {
                                    continue;
                                };
                                let eq_a_opt = self.prove_eq(dag, lhs_alu, a).or_else(|| {
                                    let lhs_comm = dag.alu_val(Width::W64, AluOp::Add, q1, p1);
                                    let s_comm = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: lhs_alu,
                                            b: lhs_comm,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )?;
                                    if let Some(eq_ca) = self.prove_eq(dag, lhs_comm, a) {
                                        return self.chain_eq(dag, Some(s_comm), Some(eq_ca));
                                    }
                                    let addr_qp = dag.addr_val(Some(q1), Some(p1), 1, 0, u64::MAX);
                                    if let Some(s_addr) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: lhs_comm,
                                            b: addr_qp,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        if let Some(eq_aa) = self.prove_eq(dag, addr_qp, a) {
                                            let s12 =
                                                self.chain_eq(dag, Some(s_comm), Some(s_addr));
                                            return self.chain_eq(dag, s12, Some(eq_aa));
                                        }
                                    }
                                    None
                                });
                                let Some(eq_a) = eq_a_opt else {
                                    continue;
                                };
                                let Some(eq_tot) = self.prove_eq(dag, ea, tot) else {
                                    continue;
                                };
                                if let Some(u_a_tot) = self.transport_binary_constraint(
                                    dag,
                                    s_sum,
                                    lhs_alu,
                                    a,
                                    Some(eq_a),
                                    ea,
                                    tot,
                                    Some(eq_tot),
                                    |p, q| Constraint::Ule { a: p, b: q },
                                ) {
                                    if let Some(utb) = u_tot_b {
                                        if let Some(res) = self.try_emit(
                                            dag,
                                            Constraint::Ule { a, b },
                                            ProofRule::OrderBasic {
                                                p1: Some(u_a_tot),
                                                p2: Some(utb),
                                            },
                                        ) {
                                            return Some(res);
                                        }
                                    } else {
                                        return Some(u_a_tot);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if depth > 0 {
            thread_local! {
                static REASSOC_DEPTH: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
            }
            let rd = REASSOC_DEPTH.with(|c| c.get());
            if rd < 2 {
                if let Some((pos, inner)) = split_add(dag, a1) {
                    let inner_wb = dag.alu_val(Width::W64, AluOp::Add, inner, b1);
                    let reassoc = dag.alu_val(Width::W64, AluOp::Add, pos, inner_wb);
                    let next_d = if rd == 0 {
                        depth.max(1)
                    } else {
                        depth.saturating_sub(1)
                    };
                    REASSOC_DEPTH.with(|c| c.set(rd + 1));
                    struct ResetReassoc;
                    impl Drop for ResetReassoc {
                        fn drop(&mut self) {
                            REASSOC_DEPTH.with(|c| c.set(c.get().saturating_sub(1)));
                        }
                    }
                    let _reassoc_guard = ResetReassoc;
                    if let (Some(eq_re), Some(u_re)) = (
                        self.prove_eq(dag, reassoc, a),
                        self.prove_ule_depth(dag, reassoc, b, next_d),
                    ) {
                        if let Some(res) = self.try_emit(
                            dag,
                            Constraint::Ule { a, b },
                            ProofRule::SubstConstraint {
                                c_idx: u_re,
                                eq_idx: eq_re,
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
}
