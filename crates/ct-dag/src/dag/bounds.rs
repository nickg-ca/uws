//! Inequality (`Ne`) proofs and tight constant lower/upper bound extraction.

use super::{ProofCtx, SymDag, prof};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{
    AbsBytePub, AbsFlag, AbsFlagPub, Constraint, FlagId, ProofRule, SymNode,
};

impl ProofCtx {
    pub fn prove_ne(&mut self, dag: &mut SymDag, a: u16, b: u16) -> Option<u16> {
        self.prove_ne_depth(dag, a, b, 2)
    }
    pub(super) fn as_neg64_arg(
        &mut self,
        dag: &mut SymDag,
        n: u16,
    ) -> Option<(u16, u16, Option<u16>)> {
        match dag.nodes.get(n as usize).copied()? {
            SymNode::UnaryVal {
                un_op: UnaryOp::Neg,
                w: Width::W64,
                a: inner,
            } => Some((inner, n, None)),
            SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: x,
                b: y,
                cf_in: AbsFlagPub::Const(false),
            } => {
                // `x - y == -(y - x)` via `RingAddrId { aux_node: Some(x) }`
                let y_minus_x = dag.alu_val(Width::W64, AluOp::Sub, y, x);
                let neg_ymx = dag.unary_val(Width::W64, UnaryOp::Neg, y_minus_x);
                let eq_n_to_neg = self.prove_eq(dag, n, neg_ymx)?;
                Some((y_minus_x, neg_ymx, Some(eq_n_to_neg)))
            }
            SymNode::AddrVal {
                base: Some(x),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            } if disp != 0 && (disp as i64) < 0 => {
                // `x + (-c) == -(c - x)` (e.g. `add $-4096, %r14` vs `dec %r12` loop bounds check).
                let c_node = dag.const_u64(0u64.wrapping_sub(disp));
                let c_minus_x = dag.alu_val(Width::W64, AluOp::Sub, c_node, x);
                let neg_cmx = dag.unary_val(Width::W64, UnaryOp::Neg, c_minus_x);
                let eq_n_to_neg = if let Some(eq) = self.prove_eq(dag, n, neg_cmx) {
                    eq
                } else {
                    let x_minus_c = dag.alu_val(Width::W64, AluOp::Sub, x, c_node);
                    let eq1 = self.prove_eq(dag, n, x_minus_c)?;
                    let eq2 = self.prove_eq(dag, x_minus_c, neg_cmx)?;
                    self.try_emit(
                        dag,
                        Constraint::Eq { a: n, b: neg_cmx },
                        ProofRule::EqTrans {
                            idx1: eq1,
                            idx2: eq2,
                        },
                    )?
                };
                Some((c_minus_x, neg_cmx, Some(eq_n_to_neg)))
            }
            SymNode::AddrVal {
                base: Some(a1),
                index: Some(a2),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            }
            | SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: a1,
                b: a2,
                cf_in: AbsFlagPub::Const(false),
            } => {
                // `(-y) + x == -(y - x)` (e.g. `neg %r8; lea (%r8, %rcx, 1), %r15` vs `dec %r12`).
                let mut pair = None;
                for (neg_cand, other_x) in [(a1, a2), (a2, a1)] {
                    if let Some(SymNode::UnaryVal {
                        un_op: UnaryOp::Neg,
                        w: Width::W64,
                        a: y,
                    }) = dag.nodes.get(neg_cand as usize).copied()
                    {
                        pair = Some((y, other_x));
                        break;
                    }
                }
                let (y, x) = pair?;
                let y_minus_x = dag.alu_val(Width::W64, AluOp::Sub, y, x);
                let neg_ymx = dag.unary_val(Width::W64, UnaryOp::Neg, y_minus_x);
                let eq_n_to_neg = if let Some(eq) = self.prove_eq(dag, n, neg_ymx) {
                    eq
                } else {
                    let x_minus_y = dag.alu_val(Width::W64, AluOp::Sub, x, y);
                    let eq1 = self.prove_eq(dag, n, x_minus_y)?;
                    let eq2 = self.prove_eq(dag, x_minus_y, neg_ymx)?;
                    self.try_emit(
                        dag,
                        Constraint::Eq { a: n, b: neg_ymx },
                        ProofRule::EqTrans {
                            idx1: eq1,
                            idx2: eq2,
                        },
                    )?
                };
                Some((y_minus_x, neg_ymx, Some(eq_n_to_neg)))
            }
            SymNode::Const(c) => {
                let neg_c_const = dag.const_u64(0u64.wrapping_sub(c));
                let neg_node = dag.unary_val(Width::W64, UnaryOp::Neg, neg_c_const);
                let eq_neg_to_n = if c == 0 {
                    self.try_emit(
                        dag,
                        Constraint::Eq { a: neg_node, b: n },
                        ProofRule::RingAddrId { aux_node: None },
                    )?
                } else {
                    self.try_emit(
                        dag,
                        Constraint::Eq { a: neg_node, b: n },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    )?
                };
                let eq_n_to_neg = self.emit_eq_sym(dag, eq_neg_to_n)?;
                Some((neg_c_const, neg_node, Some(eq_n_to_neg)))
            }
            _ => None,
        }
    }
    fn prove_ne_depth(&mut self, dag: &mut SymDag, a: u16, b: u16, depth: u8) -> Option<u16> {
        let key = (3u8, a, b);
        let d = depth;
        if self.fail_cache_hit(key, d) {
            return None;
        }
        let n0 = dag.nodes.len();
        let s0 = self.steps.len();
        let res = self.prove_ne_depth_inner(dag, a, b, depth);
        if res.is_none() {
            if self.active_goals.is_empty() && (self.steps.len() > s0 || dag.nodes.len() > n0) {
                self.rollback_to(dag, s0, n0);
            }
            self.fail_cache_insert(key, d);
        }
        res
    }
    fn prove_ne_depth_inner(&mut self, dag: &mut SymDag, a: u16, b: u16, depth: u8) -> Option<u16> {
        let target = Constraint::Ne { a, b };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        if let Some(rev) = self.find_step(&Constraint::Ne { a: b, b: a }) {
            return self.try_emit(dag, target, ProofRule::NeSym { idx: rev });
        }
        if let Some(s) = self.try_emit(
            dag,
            target,
            ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        ) {
            return Some(s);
        }
        if let Some(ult_s) = self.prove_ult(dag, a, b) {
            return self.try_emit(
                dag,
                target,
                ProofRule::OrderBasic {
                    p1: Some(ult_s),
                    p2: None,
                },
            );
        }
        if let Some(ult_rev) = self.prove_ult(dag, b, a) {
            let rev_ne = self.try_emit(
                dag,
                Constraint::Ne { a: b, b: a },
                ProofRule::OrderBasic {
                    p1: Some(ult_rev),
                    p2: None,
                },
            )?;
            return self.try_emit(dag, target, ProofRule::NeSym { idx: rev_ne });
        }

        let (ca, eq_a) = self.normalize_node(dag, a);
        let (cb, eq_b) = self.normalize_node(dag, b);
        if ca != a || cb != b {
            if let Some(s_canon) = self.prove_ne_depth(dag, ca, cb, depth) {
                let eq_ca_a = match eq_a {
                    Some(ea) => Some(self.emit_eq_sym(dag, ea)?),
                    None => None,
                };
                let eq_cb_b = match eq_b {
                    Some(eb) => Some(self.emit_eq_sym(dag, eb)?),
                    None => None,
                };
                if let Some(res) = self.transport_binary_constraint(
                    dag,
                    s_canon,
                    ca,
                    a,
                    eq_ca_a,
                    cb,
                    b,
                    eq_cb_b,
                    |x, y| Constraint::Ne { a: x, b: y },
                ) {
                    return Some(res);
                }
            }
        }

        if depth > 0 && !(dag.const_of(a).is_some() && dag.const_of(b).is_some()) {
            if let (Some((ia, neg_ia, eq_a_neg)), Some((ib, neg_ib, eq_b_neg))) =
                (self.as_neg64_arg(dag, a), self.as_neg64_arg(dag, b))
            {
                if let Some(ne_inner) = self.prove_ne_depth(dag, ia, ib, depth - 1) {
                    if let Some(ne_negs) = self.try_emit(
                        dag,
                        Constraint::Ne {
                            a: neg_ia,
                            b: neg_ib,
                        },
                        ProofRule::SubEqAddIff { p_idx: ne_inner },
                    ) {
                        let eq_neg_to_a = match eq_a_neg {
                            Some(ea) => Some(self.emit_eq_sym(dag, ea)?),
                            None => None,
                        };
                        let eq_neg_to_b = match eq_b_neg {
                            Some(eb) => Some(self.emit_eq_sym(dag, eb)?),
                            None => None,
                        };
                        if let Some(res) = self.transport_binary_constraint(
                            dag,
                            ne_negs,
                            neg_ia,
                            a,
                            eq_neg_to_a,
                            neg_ib,
                            b,
                            eq_neg_to_b,
                            |x, y| Constraint::Ne { a: x, b: y },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
            let sub_pair = |dag: &SymDag, n: u16| -> Option<(u16, u16)> {
                match dag.nodes.get(n as usize).copied()? {
                    SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: sx,
                        b: sy,
                        cf_in: AbsFlagPub::Const(false),
                    } => Some((sx, sy)),
                    SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: lhs_a,
                        b: lhs_b,
                        cf_in: AbsFlagPub::Const(false),
                    } => {
                        for (neg_cand, other_x) in [(lhs_a, lhs_b), (lhs_b, lhs_a)] {
                            if let Some(SymNode::UnaryVal {
                                un_op: UnaryOp::Neg,
                                w: Width::W64,
                                a: sy,
                            }) = dag.nodes.get(neg_cand as usize).copied()
                            {
                                return Some((other_x, sy));
                            }
                        }
                        None
                    }
                    _ => None,
                }
            };
            if let Some((sx, sy)) = sub_pair(dag, a) {
                let y_plus_b = dag.alu_val(Width::W64, AluOp::Add, sy, b);
                if let Some(ne_add) = self.prove_ne_depth(dag, sx, y_plus_b, depth - 1) {
                    if let Some(s) =
                        self.try_emit(dag, target, ProofRule::SubEqAddIff { p_idx: ne_add })
                    {
                        return Some(s);
                    }
                }
            }
            if let Some((sx, sy)) = sub_pair(dag, b) {
                let y_plus_a = dag.alu_val(Width::W64, AluOp::Add, sy, a);
                if let Some(ne_add) = self.prove_ne_depth(dag, sx, y_plus_a, depth - 1) {
                    if let Some(ne_sub) = self.try_emit(
                        dag,
                        Constraint::Ne { a: b, b: a },
                        ProofRule::SubEqAddIff { p_idx: ne_add },
                    ) {
                        return self.try_emit(dag, target, ProofRule::NeSym { idx: ne_sub });
                    }
                }
            }
            let extract_neg_disp_base = |dag: &mut SymDag, node: u16| -> Option<(u16, u64)> {
                match dag.nodes.get(node as usize).copied()? {
                    SymNode::AddrVal {
                        base: Some(u),
                        index: None,
                        disp: d,
                        mask: u64::MAX,
                        ..
                    } if d >= (1u64 << 63) => Some((u, d)),
                    SymNode::AddrVal {
                        base: Some(bx),
                        index: Some(ix),
                        scale: 1,
                        disp: d,
                        mask: u64::MAX,
                    } if d >= (1u64 << 63) => {
                        Some((dag.alu_val(Width::W64, AluOp::Add, bx, ix), d))
                    }
                    SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: ax,
                        b: ay,
                        cf_in: AbsFlagPub::Const(false),
                    } => {
                        if let Some(SymNode::AddrVal {
                            base: Some(by),
                            index: None,
                            disp: d,
                            mask: u64::MAX,
                            ..
                        }) = dag.nodes.get(ay as usize).copied()
                        {
                            if d >= (1u64 << 63) {
                                return Some((dag.alu_val(Width::W64, AluOp::Add, ax, by), d));
                            }
                        }
                        if let Some(SymNode::AddrVal {
                            base: Some(bx),
                            index: None,
                            disp: d,
                            mask: u64::MAX,
                            ..
                        }) = dag.nodes.get(ax as usize).copied()
                        {
                            if d >= (1u64 << 63) {
                                return Some((dag.alu_val(Width::W64, AluOp::Add, bx, ay), d));
                            }
                        }
                        None
                    }
                    _ => None,
                }
            };
            let addr_vs_const = if let Some(cv) = dag.const_of(b) {
                extract_neg_disp_base(dag, a).map(|(u, d)| (a, b, u, d, cv, true))
            } else if let Some(cv) = dag.const_of(a) {
                extract_neg_disp_base(dag, b).map(|(u, d)| (b, a, u, d, cv, false))
            } else {
                None
            };
            if let Some((x_node, c_node, u, d, cv, x_is_a)) = addr_vs_const {
                let c_rem_n = dag.const_u64(cv.wrapping_sub(d));
                if let Some(ne_u_rem) = self.prove_ne_depth(dag, u, c_rem_n, depth - 1) {
                    let neg_d_n = dag.const_u64(0u64.wrapping_sub(d));
                    let rhs_add = dag.alu_val(Width::W64, AluOp::Add, neg_d_n, c_node);
                    if let Some(eq_add_rem) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: rhs_add,
                            b: c_rem_n,
                        },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) {
                        if let Some(eq_rem_add) = self.emit_eq_sym(dag, eq_add_rem) {
                            if let Some(ne_u_rhs) = self.try_emit(
                                dag,
                                Constraint::Ne { a: u, b: rhs_add },
                                ProofRule::SubstConstraint {
                                    c_idx: ne_u_rem,
                                    eq_idx: eq_rem_add,
                                },
                            ) {
                                let u_sub = dag.alu_val(Width::W64, AluOp::Sub, u, neg_d_n);
                                if let Some(ne_sub_c) = self.try_emit(
                                    dag,
                                    Constraint::Ne {
                                        a: u_sub,
                                        b: c_node,
                                    },
                                    ProofRule::SubEqAddIff { p_idx: ne_u_rhs },
                                ) {
                                    if let Some(eq_sub_x) = self.prove_eq(dag, u_sub, x_node) {
                                        if let Some(ne_x_c) = self.try_emit(
                                            dag,
                                            Constraint::Ne {
                                                a: x_node,
                                                b: c_node,
                                            },
                                            ProofRule::SubstConstraint {
                                                c_idx: ne_sub_c,
                                                eq_idx: eq_sub_x,
                                            },
                                        ) {
                                            return if x_is_a {
                                                Some(ne_x_c)
                                            } else {
                                                self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::NeSym { idx: ne_x_c },
                                                )
                                            };
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // General negative-disp `AddrVal(u, -m) != other` (non-const `other`):
            // rewrite via `SubEqAddIff` to `Ne(u, Add(m, other))` (e.g. `buf.len - 8 != pos + k`
            // <== `pos + (k + 8) < buf.len` in unrolled slice bounds checks).
            let addr_neg_vs_sym = if dag.const_of(a).is_none() && dag.const_of(b).is_none() {
                let neg_m_of = |dag: &SymDag, node: u16| -> Option<(u16, u64)> {
                    if let Some(SymNode::AddrVal {
                        base: Some(u),
                        index: None,
                        disp: d,
                        mask: u64::MAX,
                        ..
                    }) = dag.nodes.get(node as usize).copied()
                    {
                        let m = 0u64.wrapping_sub(d);
                        if m >= 1 && m < (1u64 << 48) {
                            return Some((u, m));
                        }
                    }
                    None
                };
                if let Some((u, m)) = neg_m_of(dag, a) {
                    Some((a, b, u, m, true))
                } else if let Some((u, m)) = neg_m_of(dag, b) {
                    Some((b, a, u, m, false))
                } else {
                    None
                }
            } else {
                None
            };
            if let Some((x_node, other, u, m, x_is_a)) = addr_neg_vs_sym {
                let m_n = dag.const_u64(m);
                let rhs_add = dag.alu_val(Width::W64, AluOp::Add, m_n, other);
                if let Some(ne_u_rhs) = self.prove_ne_depth(dag, u, rhs_add, depth - 1) {
                    let u_sub = dag.alu_val(Width::W64, AluOp::Sub, u, m_n);
                    if let Some(ne_sub_other) = self.try_emit(
                        dag,
                        Constraint::Ne { a: u_sub, b: other },
                        ProofRule::SubEqAddIff { p_idx: ne_u_rhs },
                    ) {
                        if let Some(eq_sub_x) = self.prove_eq(dag, u_sub, x_node) {
                            if let Some(ne_x_other) = self.try_emit(
                                dag,
                                Constraint::Ne {
                                    a: x_node,
                                    b: other,
                                },
                                ProofRule::SubstConstraint {
                                    c_idx: ne_sub_other,
                                    eq_idx: eq_sub_x,
                                },
                            ) {
                                return if x_is_a {
                                    Some(ne_x_other)
                                } else {
                                    self.try_emit(dag, target, ProofRule::NeSym { idx: ne_x_other })
                                };
                            }
                        }
                    }
                }
            }
            // `Sub`-inside-sum `AddRightCancel`: if `a` (or `b`) is `Add(Sub(u, y), z)` or
            // `AddrVal(Sub(u, y), index: z, scale: 1, disp: d)`, add `y` to both sides:
            // `Add(sum, y) == Add(u, z_eff)` and `Ne(Add(a, y), Add(b, y)) ==> Ne(a, b)` via `SubEqAddIff`.
            let sub_inside_sum = |dag: &SymDag, n: u16| -> Option<(u16, u16, u16, bool, u64)> {
                let (p, q, is_addr, disp) = match dag.nodes.get(n as usize).copied()? {
                    SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: x,
                        b: y,
                        cf_in: AbsFlagPub::Const(false),
                    } => (x, y, false, 0u64),
                    SymNode::AddrVal {
                        base: Some(x),
                        index: Some(y),
                        scale: 1,
                        disp,
                        mask: u64::MAX,
                    } if disp < (1u64 << 62) => (x, y, true, disp),
                    _ => return None,
                };
                for (sub_cand, other) in [(p, q), (q, p)] {
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: sub_u,
                        b: sub_y,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(sub_cand as usize).copied()
                    {
                        return Some((sub_u, sub_y, other, is_addr, disp));
                    }
                }
                None
            };
            let emit_add_sub_cancel = |ctx: &mut ProofCtx,
                                       dag: &mut SymDag,
                                       sum_node: u16,
                                       u: u16,
                                       y: u16,
                                       z: u16,
                                       is_addr: bool,
                                       disp: u64|
             -> Option<(u16, u16)> {
                let sub_uy = dag.alu_val(Width::W64, AluOp::Sub, u, y);
                let sum_py = dag.alu_val(Width::W64, AluOp::Add, sum_node, y);
                let z_eff = if disp == 0 {
                    z
                } else {
                    dag.addr_offset(z, disp)
                };
                let z_plus_sub = dag.alu_val(Width::W64, AluOp::Add, z_eff, sub_uy);
                let eq_sum_zsub = if sum_node == z_plus_sub {
                    None
                } else if is_addr {
                    let sub_plus_z = dag.alu_val(Width::W64, AluOp::Add, sub_uy, z_eff);
                    let e1 = ctx.prove_eq(dag, sum_node, sub_plus_z)?;
                    let e2 = ctx.try_emit(
                        dag,
                        Constraint::Eq {
                            a: sub_plus_z,
                            b: z_plus_sub,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    )?;
                    ctx.chain_eq(dag, Some(e1), Some(e2))
                } else {
                    ctx.try_emit(
                        dag,
                        Constraint::Eq {
                            a: sum_node,
                            b: z_plus_sub,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    )
                };
                let lhs1 = dag.alu_val(Width::W64, AluOp::Add, z_plus_sub, y);
                let eq_1 = if let Some(es) = eq_sum_zsub {
                    ctx.try_emit(
                        dag,
                        Constraint::Eq { a: sum_py, b: lhs1 },
                        ProofRule::Congruence {
                            eq1: Some(es),
                            eq2: None,
                            eq3: None,
                            feq: None,
                        },
                    )?
                } else {
                    ctx.prove_eq(dag, sum_py, lhs1)?
                };
                let sub_plus_y = dag.alu_val(Width::W64, AluOp::Add, sub_uy, y);
                let z_plus_sub_y = dag.alu_val(Width::W64, AluOp::Add, z_eff, sub_plus_y);
                let eq_2 = ctx.try_emit(
                    dag,
                    Constraint::Eq {
                        a: lhs1,
                        b: z_plus_sub_y,
                    },
                    ProofRule::RingAddrId { aux_node: None },
                )?;
                let eq_sub_y_u = ctx.try_emit(
                    dag,
                    Constraint::Eq {
                        a: sub_plus_y,
                        b: u,
                    },
                    ProofRule::RingAddrId { aux_node: None },
                )?;
                let z_plus_u = dag.alu_val(Width::W64, AluOp::Add, z_eff, u);
                let eq_3 = ctx.try_emit(
                    dag,
                    Constraint::Eq {
                        a: z_plus_sub_y,
                        b: z_plus_u,
                    },
                    ProofRule::Congruence {
                        eq1: None,
                        eq2: Some(eq_sub_y_u),
                        eq3: None,
                        feq: None,
                    },
                )?;
                let u_plus_z = dag.alu_val(Width::W64, AluOp::Add, u, z_eff);
                let eq_4 = if z_plus_u == u_plus_z {
                    None
                } else {
                    ctx.try_emit(
                        dag,
                        Constraint::Eq {
                            a: z_plus_u,
                            b: u_plus_z,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    )
                };
                let eq_12 = ctx.chain_eq(dag, Some(eq_1), Some(eq_2))?;
                let eq_123 = ctx.chain_eq(dag, Some(eq_12), Some(eq_3))?;
                let eq_all = ctx.chain_eq(dag, Some(eq_123), eq_4)?;
                Some((u_plus_z, eq_all))
            };
            for (is_a_side, hit_opt) in [
                (true, sub_inside_sum(dag, a)),
                (false, sub_inside_sum(dag, b)),
            ] {
                if let Some((sub_u, sub_y, other_z, is_addr, disp)) = hit_opt {
                    let sum_node = if is_a_side { a } else { b };
                    let peer_node = if is_a_side { b } else { a };
                    if let Some((u_plus_z, eq_sum_py_uz)) = emit_add_sub_cancel(
                        self, dag, sum_node, sub_u, sub_y, other_z, is_addr, disp,
                    ) {
                        let sum_py = dag.alu_val(Width::W64, AluOp::Add, sum_node, sub_y);
                        let peer_py = dag.alu_val(Width::W64, AluOp::Add, peer_node, sub_y);
                        let (lhs_rec, rhs_rec) = if is_a_side {
                            (u_plus_z, peer_py)
                        } else {
                            (peer_py, u_plus_z)
                        };
                        if let Some(ne_rec) = self.prove_ne_depth(dag, lhs_rec, rhs_rec, depth - 1)
                        {
                            let eq_uz_sum_py = self.emit_eq_sym(dag, eq_sum_py_uz);
                            let (a_py, b_py, eq_l, eq_r) = if is_a_side {
                                (sum_py, peer_py, eq_uz_sum_py, None)
                            } else {
                                (peer_py, sum_py, None, eq_uz_sum_py)
                            };
                            if let Some(ne_py) = self.transport_binary_constraint(
                                dag,
                                ne_rec,
                                lhs_rec,
                                a_py,
                                eq_l,
                                rhs_rec,
                                b_py,
                                eq_r,
                                |x, y| Constraint::Ne { a: x, b: y },
                            ) {
                                if let Some(res) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::SubEqAddIff { p_idx: ne_py },
                                ) {
                                    return Some(res);
                                }
                            }
                        }
                    }
                }
            }
            // Negative-disp `AddrVal` shift via `SubEqAddIff`: if `x = AddrVal(b, i, s, -d)`
            // matches a bounded `x_pos = AddrVal(b, i, s, pd)` in `ule_by_rhs` with small
            // `k = pd - (-d)`, prove `Ne(x_pos, Add(k, y)) ==> Ne(Sub(x_pos, k) == x, y)`.
            for (x_node, y_node, x_is_a) in [(a, b, true), (b, a, false)] {
                if let Some(SymNode::AddrVal {
                    base: xb,
                    index: xi,
                    scale: xs,
                    disp: xd,
                    mask: u64::MAX,
                }) = dag.nodes.get(x_node as usize).copied()
                {
                    if xd >= (1u64 << 63) {
                        let cands: Vec<(u16, u64)> = self
                            .ule_by_rhs
                            .keys()
                            .filter_map(|&cand| {
                                if let Some(SymNode::AddrVal {
                                    base: cb,
                                    index: ci,
                                    scale: cs,
                                    disp: cd,
                                    mask: u64::MAX,
                                }) = dag.nodes.get(cand as usize).copied()
                                {
                                    if cb == xb && ci == xi && cs == xs {
                                        let k = cd.wrapping_sub(xd);
                                        if k > 0 && k < 65536 {
                                            return Some((cand, k));
                                        }
                                    }
                                }
                                None
                            })
                            .collect();
                        for (x_pos, k) in cands {
                            let ck = dag.const_u64(k);
                            let rhs_add = dag.alu_val(Width::W64, AluOp::Add, ck, y_node);
                            if let Some(ne_pos) =
                                self.prove_ne_depth(dag, x_pos, rhs_add, depth - 1)
                            {
                                let x_sub = dag.alu_val(Width::W64, AluOp::Sub, x_pos, ck);
                                if let Some(ne_sub) = self.try_emit(
                                    dag,
                                    Constraint::Ne {
                                        a: x_sub,
                                        b: y_node,
                                    },
                                    ProofRule::SubEqAddIff { p_idx: ne_pos },
                                ) {
                                    if let Some(eq_sub_x) = self.prove_eq(dag, x_sub, x_node) {
                                        if let Some(ne_xy) = self.try_emit(
                                            dag,
                                            Constraint::Ne {
                                                a: x_node,
                                                b: y_node,
                                            },
                                            ProofRule::SubstConstraint {
                                                c_idx: ne_sub,
                                                eq_idx: eq_sub_x,
                                            },
                                        ) {
                                            return if x_is_a {
                                                Some(ne_xy)
                                            } else {
                                                self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::NeSym { idx: ne_xy },
                                                )
                                            };
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Common small-constant cancellation via `SubEqAddIff`: if one side is `Add(c, x)` /
        // `AddrVal(x, c)` (`0 < c < 65536`) and the other side normalizes to an `AddrVal` whose
        // `-c`-shifted partner `y` already exists in `dag` with `Ne(x, y)` (e.g. `3 + 421 != 3 + 97`
        // from `421 < 97`), lift `Ne(x, y) ==> Ne(Add(x, c), Add(c, y))` and transport.
        for (l_node, r_node, l_is_a) in [(a, b, true), (b, a, false)] {
            let split_const = match dag.nodes.get(l_node as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: x,
                    b: y,
                    cf_in: AbsFlagPub::Const(false),
                }) => match (dag.const_of(x), dag.const_of(y)) {
                    (Some(c), None) if c > 0 && c < 65536 => Some((y, x, c)),
                    (None, Some(c)) if c > 0 && c < 65536 => Some((x, y, c)),
                    _ => None,
                },
                Some(SymNode::AddrVal {
                    base: Some(x),
                    index: None,
                    scale: 1,
                    disp: c,
                    mask: u64::MAX,
                }) if c > 0 && c < 65536 => Some((x, dag.const_u64(c), c)),
                _ => None,
            };
            let Some((x_inner, c_node, c_val)) = split_const else {
                continue;
            };
            let (nr, _) = self.normalize_node(dag, r_node);
            let y_cand = match dag.nodes.get(nr as usize).copied() {
                Some(SymNode::AddrVal {
                    base,
                    index,
                    scale,
                    disp: bd,
                    mask: u64::MAX,
                }) if bd >= c_val && bd < (1u64 << 62) => dag.find(SymNode::AddrVal {
                    base,
                    index,
                    scale,
                    disp: bd - c_val,
                    mask: u64::MAX,
                }),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: ra,
                    b: rb,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    let mut found = None;
                    for (p, q) in [(ra, rb), (rb, ra)] {
                        if let Some(SymNode::AddrVal {
                            base: Some(qb),
                            index: None,
                            scale: 1,
                            disp: bd,
                            mask: u64::MAX,
                        }) = dag.nodes.get(q as usize).copied()
                        {
                            if bd >= c_val && bd < (1u64 << 62) {
                                let d_rem = bd - c_val;
                                found = dag
                                    .find(SymNode::AddrVal {
                                        base: Some(p),
                                        index: Some(qb),
                                        scale: 1,
                                        disp: d_rem,
                                        mask: u64::MAX,
                                    })
                                    .or_else(|| {
                                        dag.find(SymNode::AddrVal {
                                            base: Some(qb),
                                            index: Some(p),
                                            scale: 1,
                                            disp: d_rem,
                                            mask: u64::MAX,
                                        })
                                    });
                                if found.is_some() {
                                    break;
                                }
                            }
                        }
                    }
                    found
                }
                _ => None,
            };
            let Some(y_inner) = y_cand else {
                continue;
            };
            if let Some(ne_xy) = self.prove_ne_depth(dag, x_inner, y_inner, 0) {
                let x_plus_c = dag.alu_val(Width::W64, AluOp::Add, x_inner, c_node);
                let sub_xc_c = dag.alu_val(Width::W64, AluOp::Sub, x_plus_c, c_node);
                let c_plus_y = dag.alu_val(Width::W64, AluOp::Add, c_node, y_inner);
                let eq_sub_x = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: sub_xc_c,
                        b: x_inner,
                    },
                    ProofRule::RingAddrId { aux_node: None },
                );
                let eq_x_sub = eq_sub_x.and_then(|e| self.emit_eq_sym(dag, e));
                if let (Some(eq_x_sub), Some(eq_xc_l), Some(eq_cy_r)) = (
                    eq_x_sub,
                    self.prove_eq(dag, x_plus_c, l_node),
                    self.prove_eq(dag, c_plus_y, r_node),
                ) {
                    if let Some(ne_sub_y) = self.try_emit(
                        dag,
                        Constraint::Ne {
                            a: sub_xc_c,
                            b: y_inner,
                        },
                        ProofRule::SubstConstraint {
                            c_idx: ne_xy,
                            eq_idx: eq_x_sub,
                        },
                    ) {
                        if let Some(ne_adds) = self.try_emit(
                            dag,
                            Constraint::Ne {
                                a: x_plus_c,
                                b: c_plus_y,
                            },
                            ProofRule::SubEqAddIff { p_idx: ne_sub_y },
                        ) {
                            if let Some(ne_lr) = self.transport_binary_constraint(
                                dag,
                                ne_adds,
                                x_plus_c,
                                l_node,
                                Some(eq_xc_l),
                                c_plus_y,
                                r_node,
                                Some(eq_cy_r),
                                |p, q| Constraint::Ne { a: p, b: q },
                            ) {
                                return if l_is_a {
                                    Some(ne_lr)
                                } else {
                                    self.try_emit(dag, target, ProofRule::NeSym { idx: ne_lr })
                                };
                            }
                        }
                    }
                }
            }
        }

        // `Ult(MulLo(x, Const(k)), Const(ub))` (with `cv * k >= ub`) or
        // `Ule(MulLo(x, Const(k)), Const(ub))` (with `cv * k > ub`) ==> `Ne(x, Const(cv))`
        // via `OrderBasic` + `EvalConst` + `SubstConstraint` + `BitwiseShiftMul` (`MulNeCancel`).
        let x_and_c = match (dag.const_of(a), dag.const_of(b)) {
            (None, Some(cv)) => Some((a, b, cv)),
            (Some(cv), None) => Some((b, a, cv)),
            _ => None,
        };
        if let Some((x_node, c_node, cv)) = x_and_c {
            let mut found: Option<(u16, bool, u16, u16, u64, bool, u16, u64)> = None;
            for (idx, st) in self.steps.iter().enumerate() {
                let (m, ub_n, is_ult) = match st.out {
                    Constraint::Ult { a: m, b: ub_n } => (m, ub_n, true),
                    Constraint::Ule { a: m, b: ub_n } => (m, ub_n, false),
                    _ => continue,
                };
                let Some(ub) = dag.const_of(ub_n) else {
                    continue;
                };
                if let Some(SymNode::MulLo {
                    signed,
                    w: Width::W64,
                    a: mx,
                    b: mkn,
                }) = dag.nodes.get(m as usize).copied()
                {
                    if mx == x_node {
                        if let Some(k) = dag.const_of(mkn) {
                            if let Some(prod) = cv.checked_mul(k) {
                                if (is_ult && prod >= ub) || (!is_ult && prod > ub) {
                                    found =
                                        Some((idx as u16, signed, m, mkn, prod, is_ult, ub_n, ub));
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if let Some((step_idx, signed, m, mkn, prod, is_ult, ub_n, ub)) = found {
                let prod_n = dag.const_u64(prod);
                let ult_m_prod = if is_ult && prod == ub && prod_n == ub_n {
                    Some(step_idx)
                } else if is_ult {
                    self.try_emit(
                        dag,
                        Constraint::Ule { a: ub_n, b: prod_n },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    )
                    .and_then(|ule_s| {
                        self.try_emit(
                            dag,
                            Constraint::Ult { a: m, b: prod_n },
                            ProofRule::OrderBasic {
                                p1: Some(step_idx),
                                p2: Some(ule_s),
                            },
                        )
                    })
                } else {
                    self.try_emit(
                        dag,
                        Constraint::Ult { a: ub_n, b: prod_n },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    )
                    .and_then(|ult_s| {
                        self.try_emit(
                            dag,
                            Constraint::Ult { a: m, b: prod_n },
                            ProofRule::OrderBasic {
                                p1: Some(step_idx),
                                p2: Some(ult_s),
                            },
                        )
                    })
                };
                if let Some(ult_mp) = ult_m_prod {
                    if let Some(ne_m_prod) = self.try_emit(
                        dag,
                        Constraint::Ne { a: m, b: prod_n },
                        ProofRule::OrderBasic {
                            p1: Some(ult_mp),
                            p2: None,
                        },
                    ) {
                        let m_cv = dag.mul_lo(Width::W64, signed, c_node, mkn);
                        if let Some(eq_mcv_prod) = self.try_emit(
                            dag,
                            Constraint::Eq { a: m_cv, b: prod_n },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ) {
                            if let Some(eq_prod_mcv) = self.emit_eq_sym(dag, eq_mcv_prod) {
                                if let Some(ne_m_mcv) = self.transport_binary_constraint(
                                    dag,
                                    ne_m_prod,
                                    m,
                                    m,
                                    None,
                                    prod_n,
                                    m_cv,
                                    Some(eq_prod_mcv),
                                    |x, y| Constraint::Ne { a: x, b: y },
                                ) {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::BitwiseShiftMul {
                                            p1: Some(ne_m_mcv),
                                            p2: None,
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

        None
    }
    /// Returns the tightest (largest) constant `c` already proven `c <= n` (via `Ule(c, n)` or
    /// `Ult(c - 1, n)`) in `self.steps`.
    pub fn proven_const_lb_of(&self, dag: &SymDag, n: u16) -> Option<u64> {
        if let Some(c) = dag.const_of(n) {
            return Some(c);
        }
        let mut best: Option<u64> = None;
        if let Some(idxs) = self.ule_by_rhs.get(&n) {
            for &idx in idxs {
                if let Constraint::Ule { a, b } = self.steps[idx as usize].out {
                    if b == n {
                        if let Some(c) = dag.const_of(a) {
                            best = Some(best.map_or(c, |cur| cur.max(c)));
                        }
                    }
                }
            }
        }
        if let Some(idxs) = self.ult_by_rhs.get(&n) {
            for &idx in idxs {
                if let Constraint::Ult { a, b } = self.steps[idx as usize].out {
                    if b == n {
                        if let Some(c) = dag.const_of(a).and_then(|v| v.checked_add(1)) {
                            best = Some(best.map_or(c, |cur| cur.max(c)));
                        }
                    }
                }
            }
        }
        best
    }
    pub fn tight_const_max_of(&self, dag: &SymDag, n: u16) -> Option<u64> {
        let _g = prof::Guard::new(&prof::MAX_NS, &prof::MAX_CNT);
        if let Some(c) = dag.const_of(n) {
            return Some(c);
        }
        let cur_epoch = self.max_epoch;
        {
            let mc = self.max_cache.borrow();
            if let Some(&(ep, cached)) = mc.get(n as usize) {
                if ep == cur_epoch {
                    return cached;
                }
            }
        }
        let mut mm = self.max_memo.borrow_mut();
        mm.0 = mm.0.wrapping_add(1);
        if mm.0 == 0 {
            mm.0 = 1;
            mm.1.clear();
        }
        let memo_gen = mm.0;
        let need_len = dag.nodes.len() * 3;
        if mm.1.len() < need_len {
            mm.1.resize(need_len, (0, None));
        }
        let res = {
            let mut mc = self.max_cache.borrow_mut();
            if mc.len() < dag.nodes.len() {
                mc.resize(dag.nodes.len(), (0, None));
            }
            self.tight_const_max_of_depth(dag, n, 2, memo_gen, &mut mm.1, cur_epoch, &mut mc)
        };
        drop(mm);
        let mut mc = self.max_cache.borrow_mut();
        let nu = n as usize;
        if mc.len() <= nu {
            mc.resize(dag.nodes.len().max(nu + 1), (0, None));
        }
        mc[nu] = (cur_epoch, res);
        res
    }
    #[allow(clippy::too_many_arguments)]
    fn tight_const_max_of_depth(
        &self,
        dag: &SymDag,
        n: u16,
        depth: u8,
        memo_gen: u32,
        memo: &mut [(u32, Option<u64>)],
        cur_epoch: u32,
        cached_d2: &mut Vec<(u32, Option<u64>)>,
    ) -> Option<u64> {
        if let Some(c) = dag.const_of(n) {
            return Some(c);
        }
        if depth == 2 {
            if let Some(&(ep, cached)) = cached_d2.get(n as usize) {
                if ep == cur_epoch {
                    return cached;
                }
            }
        }
        let slot = (n as usize) * 3 + (depth as usize);
        if let Some(&(g, cached)) = memo.get(slot) {
            if g == memo_gen {
                return cached;
            }
            memo[slot] = (memo_gen, None);
        }
        let mut best: Option<u64> = None;
        let mut upd = |v: u64| {
            best = Some(match best {
                Some(cur) => cur.min(v),
                None => v,
            });
        };
        if let Some(nd) = dag.nodes.get(n as usize).copied() {
            match nd {
                SymNode::AluVal { w, .. }
                | SymNode::UnaryVal { w, .. }
                | SymNode::ShiftVal { w, .. }
                | SymNode::SignExt { dst_w: w, .. }
                | SymNode::BitSetVal { w, .. }
                | SymNode::LoadPub { w, .. }
                    if w != Width::W64 =>
                {
                    upd(super::width_mask(w));
                }
                SymNode::SetccVal { .. } => {
                    upd(1u64);
                }
                _ => {}
            }
            match nd {
                SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                } => {
                    if let (Some(ma), Some(mb)) = (
                        self.tight_const_max_of_depth(
                            dag, a, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ),
                        self.tight_const_max_of_depth(
                            dag, b, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ),
                    ) {
                        if let Some(sum) = ma.checked_add(mb) {
                            upd(sum);
                        }
                    }
                    // Wrapping difference plus constant: `Add(Sub(u, v), Const(cv))` (or commuted)
                    // equals `cv - (v - u) <= cv` whenever `u <= v <= cv < 2^48`.
                    for (sub_cand, c_cand) in [(a, b), (b, a)] {
                        if let Some(cv) = dag.const_of(c_cand).filter(|&cv| cv < (1u64 << 48)) {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: u,
                                b: v,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(sub_cand as usize).copied()
                            {
                                if self.is_known_ule_o1(dag, u, v)
                                    && self
                                        .tight_const_max_of_depth(
                                            dag, v, depth, memo_gen, memo, cur_epoch, cached_d2,
                                        )
                                        .is_some_and(|mv| mv <= cv)
                                {
                                    upd(cv);
                                }
                            }
                        }
                    }
                }
                SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                } => {
                    if let Some(ma) = self.tight_const_max_of_depth(
                        dag, a, depth, memo_gen, memo, cur_epoch, cached_d2,
                    ) {
                        if let Some(cb) = dag.const_of(b) {
                            if cb <= ma {
                                upd(ma - cb);
                            }
                        } else {
                            upd(ma);
                        }
                    }
                }
                SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: w_and @ (Width::W64 | Width::W32),
                    a,
                    b,
                    ..
                } => {
                    let wmask = if w_and == Width::W32 {
                        0xffff_ffffu64
                    } else {
                        u64::MAX
                    };
                    if let Some(cm) = dag.const_of(b) {
                        let cm_w = cm & wmask;
                        upd(cm_w);
                        if let Some(ma) = self.tight_const_max_of_depth(
                            dag, a, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ) {
                            upd(ma.min(cm_w));
                        }
                        if w_and == Width::W64 && cm == 0xffff_ffffu64 {
                            if let Some(SymNode::Ite {
                                cond: AbsFlagPub::Sym(fn_idx),
                                t_val,
                                f_val,
                            }) = dag.nodes.get(a as usize).copied()
                            {
                                if let Some(SymNode::CondCode {
                                    cc,
                                    cf: AbsFlag::Sym(cfn),
                                    ..
                                }) = dag.nodes.get(fn_idx as usize).copied()
                                {
                                    let cc_low = cc & 0xf;
                                    if cc_low == 0x2 || cc_low == 0x3 {
                                        if let Some(SymNode::AluFlag {
                                            bin_op: AluOp::Cmp,
                                            w: Width::W32,
                                            a: x,
                                            b: y,
                                            which: FlagId::Cf,
                                            ..
                                        }) = dag.nodes.get(cfn as usize).copied()
                                        {
                                            if (cc_low == 0x2 && x == t_val && y == f_val)
                                                || (cc_low == 0x3 && x == f_val && y == t_val)
                                            {
                                                if let Some(mt) = self.tight_const_max_of_depth(
                                                    dag, t_val, depth, memo_gen, memo, cur_epoch,
                                                    cached_d2,
                                                ) {
                                                    upd(mt.min(cm));
                                                }
                                                if let Some(mf) = self.tight_const_max_of_depth(
                                                    dag, f_val, depth, memo_gen, memo, cur_epoch,
                                                    cached_d2,
                                                ) {
                                                    upd(mf.min(cm));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    } else if let Some(cm) = dag.const_of(a) {
                        let cm_w = cm & wmask;
                        upd(cm_w);
                        if let Some(mb) = self.tight_const_max_of_depth(
                            dag, b, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ) {
                            upd(mb.min(cm_w));
                        }
                    }
                }
                SymNode::Ite { cond, t_val, f_val } => {
                    let mut is_min64 = false;
                    if let AbsFlagPub::Sym(fn_idx) = cond {
                        match dag.nodes.get(fn_idx as usize).copied() {
                            Some(SymNode::AluFlag {
                                bin_op: AluOp::Cmp,
                                w: Width::W64,
                                a: x,
                                b: y,
                                which: FlagId::Cf,
                                ..
                            }) if x == t_val && y == f_val => {
                                is_min64 = true;
                            }
                            Some(SymNode::CondCode {
                                cc,
                                cf: AbsFlag::Sym(cfn),
                                ..
                            }) if (cc & 0xf) == 0x2 || (cc & 0xf) == 0x3 => {
                                if let Some(SymNode::AluFlag {
                                    bin_op: AluOp::Cmp,
                                    w: Width::W64,
                                    a: x,
                                    b: y,
                                    which: FlagId::Cf,
                                    ..
                                }) = dag.nodes.get(cfn as usize).copied()
                                {
                                    let cc_low = cc & 0xf;
                                    if (cc_low == 0x2 && x == t_val && y == f_val)
                                        || (cc_low == 0x3 && x == f_val && y == t_val)
                                    {
                                        is_min64 = true;
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if is_min64 {
                        if let Some(mt) = self.tight_const_max_of_depth(
                            dag, t_val, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ) {
                            upd(mt);
                        }
                        if let Some(mf) = self.tight_const_max_of_depth(
                            dag, f_val, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ) {
                            upd(mf);
                        }
                    } else if let (Some(mt), Some(mf)) = (
                        self.tight_const_max_of_depth(
                            dag, t_val, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ),
                        self.tight_const_max_of_depth(
                            dag, f_val, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ),
                    ) {
                        upd(mt.max(mf));
                    }
                }
                SymNode::ShiftVal {
                    sh_op: ShiftOp::Shr,
                    w: Width::W64,
                    a,
                    cnt,
                } => {
                    if let Some(ck) = dag.const_of(cnt) {
                        if ck > 0 && ck < 64 {
                            if let Some(ma) = self.tight_const_max_of_depth(
                                dag, a, depth, memo_gen, memo, cur_epoch, cached_d2,
                            ) {
                                upd(ma >> ck);
                            } else {
                                upd(u64::MAX >> ck);
                            }
                        }
                    }
                }
                SymNode::ShiftVal {
                    sh_op: ShiftOp::Shl,
                    w,
                    a,
                    cnt,
                } if matches!(w, Width::W64 | Width::W32) => {
                    let (max_k, max_v) = if w == Width::W64 {
                        (64u64, u64::MAX)
                    } else {
                        (32u64, 0xffff_ffffu64)
                    };
                    if let Some(ck) = dag.const_of(cnt) {
                        if ck > 0 && ck < max_k {
                            if let Some(ma) = self.tight_const_max_of_depth(
                                dag, a, depth, memo_gen, memo, cur_epoch, cached_d2,
                            ) {
                                if ma <= (max_v >> ck) {
                                    upd(ma << ck);
                                }
                            }
                        }
                    }
                }
                SymNode::MulLo {
                    w: Width::W64,
                    a,
                    b,
                    ..
                } => {
                    if let (Some(ma), Some(mb)) = (
                        self.tight_const_max_of_depth(
                            dag, a, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ),
                        self.tight_const_max_of_depth(
                            dag, b, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ),
                    ) {
                        if let Some(prod) = ma.checked_mul(mb) {
                            upd(prod);
                        }
                    }
                }
                SymNode::AddrVal {
                    base,
                    index,
                    scale,
                    disp,
                    mask,
                } if disp < (1u64 << 48) => {
                    let b_max = match base {
                        None => Some(0u64),
                        Some(bn) => self.tight_const_max_of_depth(
                            dag, bn, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ),
                    };
                    let ix_max = match index {
                        None => Some(0u64),
                        Some(ixn) => self
                            .tight_const_max_of_depth(
                                dag, ixn, depth, memo_gen, memo, cur_epoch, cached_d2,
                            )
                            .and_then(|m| m.checked_mul(scale as u64)),
                    };
                    if let (Some(bm), Some(im)) = (b_max, ix_max) {
                        if let Some(sum) = bm.checked_add(im).and_then(|s| s.checked_add(disp)) {
                            upd(sum.min(mask));
                        }
                    }
                    if index.is_none() && mask == u64::MAX {
                        if let Some(bn) = base {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: u,
                                b: v,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(bn as usize).copied()
                            {
                                if self.is_known_ule_o1(dag, u, v)
                                    && self
                                        .tight_const_max_of_depth(
                                            dag, v, depth, memo_gen, memo, cur_epoch, cached_d2,
                                        )
                                        .is_some_and(|mv| mv <= disp)
                                {
                                    upd(disp);
                                }
                            }
                        }
                    }
                }
                SymNode::AddrVal {
                    base: Some(bn),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                } if 0u64.wrapping_sub(disp) > 0 && 0u64.wrapping_sub(disp) < (1u64 << 48) => {
                    let c = 0u64.wrapping_sub(disp);
                    if let Some(ma) = self.tight_const_max_of_depth(
                        dag, bn, depth, memo_gen, memo, cur_epoch, cached_d2,
                    ) {
                        if c <= ma {
                            upd(ma - c);
                        }
                    }
                }
                SymNode::DivRem {
                    signed: false, div, ..
                } => {
                    if let Some(md) = self.tight_const_max_of_depth(
                        dag, div, depth, memo_gen, memo, cur_epoch, cached_d2,
                    ) {
                        if md > 0 {
                            upd(md - 1);
                        }
                    }
                }
                SymNode::PackBytes {
                    b0:
                        AbsBytePub::SymByte {
                            node: src,
                            byte_idx: 0,
                        },
                    b1,
                    b2,
                    b3,
                    b4: AbsBytePub::Const(0),
                    b5: AbsBytePub::Const(0),
                    b6: AbsBytePub::Const(0),
                    b7: AbsBytePub::Const(0),
                } => {
                    let mask_opt = match (b1, b2, b3) {
                        (AbsBytePub::Const(0), AbsBytePub::Const(0), AbsBytePub::Const(0)) => {
                            Some(0xffu64)
                        }
                        (
                            AbsBytePub::SymByte {
                                node: s1,
                                byte_idx: 1,
                            },
                            AbsBytePub::Const(0),
                            AbsBytePub::Const(0),
                        ) if s1 == src => Some(0xffffu64),
                        (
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
                        ) if s1 == src && s2 == src && s3 == src => Some(0xffff_ffffu64),
                        _ => None,
                    };
                    if let Some(mask) = mask_opt {
                        upd(mask);
                        if let Some(ms) = self.tight_const_max_of_depth(
                            dag, src, depth, memo_gen, memo, cur_epoch, cached_d2,
                        ) {
                            upd(ms.min(mask));
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(ule_cands) = self.ule_by_lhs.get(&n) {
            for &idx in ule_cands {
                if let Constraint::Ule { a, b } = self.steps[idx as usize].out {
                    if a == n {
                        if let Some(cb) = dag.const_of(b) {
                            upd(cb);
                        } else if depth > 0 && b != n {
                            if let Some(mb) = self.tight_const_max_of_depth(
                                dag,
                                b,
                                depth - 1,
                                memo_gen,
                                memo,
                                cur_epoch,
                                cached_d2,
                            ) {
                                upd(mb);
                            }
                        }
                    }
                }
            }
        }
        if let Some(ult_cands) = self.ult_by_lhs.get(&n) {
            for &idx in ult_cands {
                if let Constraint::Ult { a, b } = self.steps[idx as usize].out {
                    if a == n {
                        if let Some(cb) = dag.const_of(b) {
                            if cb > 0 {
                                upd(cb - 1);
                            }
                        } else if depth > 0 && b != n {
                            if let Some(mb) = self.tight_const_max_of_depth(
                                dag,
                                b,
                                depth - 1,
                                memo_gen,
                                memo,
                                cur_epoch,
                                cached_d2,
                            ) {
                                if mb > 0 {
                                    upd(mb - 1);
                                }
                            }
                        }
                    }
                }
            }
        }
        drop(upd);
        if let Some(eq_cands) = self.eq_adj.get(&n) {
            let n_is_add_or_addr = matches!(
                dag.nodes.get(n as usize),
                Some(
                    SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        cf_in: AbsFlagPub::Const(false),
                        ..
                    } | SymNode::AddrVal { mask: u64::MAX, .. }
                )
            );
            for &(m, _, _) in eq_cands {
                if let Some(cm) = dag.const_of(m) {
                    best = Some(best.map_or(cm, |cur| cur.min(cm)));
                } else if depth > 0 && m != n {
                    let eq_d = if matches!(
                        dag.nodes.get(m as usize),
                        Some(SymNode::AddrVal {
                            base: Some(x),
                            index: None,
                            mask: u64::MAX,
                            ..
                        }) if self.ule_by_lhs.contains_key(x)
                    ) || (n_is_add_or_addr
                        && self.ule_by_lhs.contains_key(&m)
                        && (best.is_none()
                            || matches!(
                                dag.nodes.get(m as usize),
                                Some(
                                    SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        cf_in: AbsFlagPub::Const(false),
                                        ..
                                    } | SymNode::AddrVal { mask: u64::MAX, .. }
                                )
                            ))) {
                        (depth - 1).min(2)
                    } else {
                        0
                    };
                    if let Some(mm) = self.tight_const_max_of_depth(
                        dag, m, eq_d, memo_gen, memo, cur_epoch, cached_d2,
                    ) {
                        best = Some(best.map_or(mm, |cur| cur.min(mm)));
                    }
                }
            }
        }
        if let Some(cell) = memo.get_mut(slot) {
            *cell = (memo_gen, best);
        }
        if depth == 2 && best.is_some() {
            if let Some(mc_cell) = cached_d2.get_mut(n as usize) {
                *mc_cell = (cur_epoch, best);
            }
        }
        best
    }

    /// O(1) check whether `u <= v` is directly known (identical node, existing `Ule`/`Ult`
    /// step, or `u` is a 64-bit unsigned `min(_, v)` `Ite` node). Zero linear scans.
    fn is_known_ule_o1(&self, dag: &SymDag, u: u16, v: u16) -> bool {
        if u == v
            || self.find_step(&Constraint::Ule { a: u, b: v }).is_some()
            || self.find_step(&Constraint::Ult { a: u, b: v }).is_some()
        {
            return true;
        }
        if let Some(SymNode::Ite {
            cond: AbsFlagPub::Sym(fn_idx),
            t_val,
            f_val,
        }) = dag.nodes.get(u as usize).copied()
        {
            if t_val == v || f_val == v {
                match dag.nodes.get(fn_idx as usize).copied() {
                    Some(SymNode::AluFlag {
                        bin_op: AluOp::Cmp,
                        w: Width::W64,
                        a: x,
                        b: y,
                        which: FlagId::Cf,
                        ..
                    }) if x == t_val && y == f_val => return true,
                    Some(SymNode::CondCode {
                        cc,
                        cf: AbsFlag::Sym(cfn),
                        ..
                    }) if (cc & 0xf) == 0x2 || (cc & 0xf) == 0x3 => {
                        if let Some(SymNode::AluFlag {
                            bin_op: AluOp::Cmp,
                            w: Width::W64,
                            a: x,
                            b: y,
                            which: FlagId::Cf,
                            ..
                        }) = dag.nodes.get(cfn as usize).copied()
                        {
                            let cc_low = cc & 0xf;
                            if (cc_low == 0x2 && x == t_val && y == f_val)
                                || (cc_low == 0x3 && x == f_val && y == t_val)
                            {
                                return true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        false
    }
}
