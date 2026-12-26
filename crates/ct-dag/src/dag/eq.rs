//! Equality proofs, AC addition canonicalization, and ring/bitwise rewrites.

use super::FxHashMap;
use super::{ProofCtx, SymDag, prof};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub fn emit_eq_refl(&mut self, dag: &SymDag, a: u16) -> u16 {
        self.try_emit(dag, Constraint::Eq { a, b: a }, ProofRule::EqRefl)
            .unwrap_or_else(|| {
                panic!(
                    "EqRefl failed: a={a} nodes={} steps={} assumps={}",
                    dag.nodes.len(),
                    self.steps.len(),
                    self.assumptions.len()
                )
            })
    }
    pub fn emit_eq_sym(&mut self, dag: &SymDag, eq_ab: u16) -> Option<u16> {
        let Constraint::Eq { a, b } = self.steps.get(eq_ab as usize)?.out else {
            return None;
        };
        if a == b {
            return Some(eq_ab);
        }
        self.try_emit(
            dag,
            Constraint::Eq { a: b, b: a },
            ProofRule::EqSym { idx: eq_ab },
        )
    }
    pub fn chain_eq(&mut self, dag: &SymDag, eq1: Option<u16>, eq2: Option<u16>) -> Option<u16> {
        match (eq1, eq2) {
            (None, None) => None,
            (Some(s), None) | (None, Some(s)) => Some(s),
            (Some(s1), Some(s2)) => {
                let Constraint::Eq { a: a1, b: b1 } = self.steps.get(s1 as usize)?.out else {
                    return None;
                };
                let Constraint::Eq { a: a2, b: b2 } = self.steps.get(s2 as usize)?.out else {
                    return None;
                };
                if a1 == b1 {
                    return Some(s2);
                }
                if a2 == b2 {
                    return Some(s1);
                }
                debug_assert_eq!(b1, a2);
                self.try_emit(
                    dag,
                    Constraint::Eq { a: a1, b: b2 },
                    ProofRule::EqTrans { idx1: s1, idx2: s2 },
                )
            }
        }
    }
    pub(super) fn try_emit_ring_or_const_eq(
        &mut self,
        dag: &SymDag,
        a: u16,
        b: u16,
    ) -> Option<u16> {
        if a == b {
            return Some(self.emit_eq_refl(dag, a));
        }
        let na = dag.nodes.get(a as usize).copied();
        let nb = dag.nodes.get(b as usize).copied();
        if let (Some(SymNode::Const(va)), Some(SymNode::Const(vb))) = (na, nb) {
            if va != vb {
                return None;
            }
        }
        let target = Constraint::Eq { a, b };
        if let Some(existing) = self.find_step(&target) {
            return Some(existing);
        }
        let try_ring = matches!(
            na,
            Some(
                SymNode::AluVal {
                    bin_op: AluOp::Add | AluOp::Sub,
                    ..
                } | SymNode::AddrVal { .. }
                    | SymNode::UnaryVal { .. }
                    | SymNode::MulLo { .. }
            )
        ) || matches!(
            nb,
            Some(
                SymNode::AluVal {
                    bin_op: AluOp::Add | AluOp::Sub,
                    ..
                } | SymNode::AddrVal { .. }
                    | SymNode::UnaryVal { .. }
                    | SymNode::MulLo { .. }
            )
        );
        if try_ring {
            if let Some(s) = self.try_emit(dag, target, ProofRule::RingAddrId { aux_node: None }) {
                return Some(s);
            }
        }
        if matches!(na, Some(SymNode::Const(_))) || matches!(nb, Some(SymNode::Const(_))) {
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
        }
        let try_bw = matches!(
            na,
            Some(
                SymNode::AluVal {
                    bin_op: AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Sub,
                    ..
                } | SymNode::ShiftVal { .. }
                    | SymNode::MulLo { .. }
                    | SymNode::PackBytes { .. }
                    | SymNode::UnaryVal { .. }
                    | SymNode::Ite { .. }
            )
        ) || matches!(
            nb,
            Some(
                SymNode::AluVal {
                    bin_op: AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Sub,
                    ..
                } | SymNode::ShiftVal { .. }
                    | SymNode::MulLo { .. }
                    | SymNode::PackBytes { .. }
                    | SymNode::UnaryVal { .. }
                    | SymNode::Ite { .. }
            )
        );
        if try_bw {
            if let Some(s) = self.try_emit(
                dag,
                target,
                ProofRule::BitwiseShiftMul { p1: None, p2: None },
            ) {
                return Some(s);
            }
        }
        None
    }
    /// Prove `Constraint::Eq { a, b }` (returning `Some(step_idx)`).
    pub fn prove_eq(&mut self, dag: &mut SymDag, a: u16, b: u16) -> Option<u16> {
        let _g = prof::Guard::new(&prof::EQ_NS, &prof::EQ_CNT);
        if a == b {
            return Some(self.emit_eq_refl(dag, a));
        }
        if let (Some(ca), Some(cb)) = (dag.const_of(a), dag.const_of(b)) {
            if ca != cb && ca != 0 && cb != 0 {
                return None;
            }
        }
        if let Some(s) = self.find_step(&Constraint::Eq { a, b }) {
            return Some(s);
        }
        let key = (0u8, a, b);
        let d = 0u8;
        if let Some(&(ep, fd)) = self.fail_cache.get(&key) {
            if ep == self.fail_epoch() && d <= fd {
                return None;
            }
        }
        let res = self.prove_eq_inner(dag, a, b);
        if res.is_none() {
            self.fail_cache.insert(key, (self.fail_epoch(), d));
        }
        res
    }
    fn prove_eq_inner(&mut self, dag: &mut SymDag, a: u16, b: u16) -> Option<u16> {
        thread_local! {
            static EQ_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        let d = EQ_DEPTH.with(|c| {
            let v = c.get();
            c.set(v + 1);
            v
        });
        if d > 64 {
            EQ_DEPTH.with(|c| c.set(0));
            panic!(
                "prove_eq recursion depth > 64:\n{}",
                std::backtrace::Backtrace::force_capture()
            );
        }
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                EQ_DEPTH.with(|c| c.set(c.get().saturating_sub(1)));
            }
        }
        let _guard = Reset;

        if a == b {
            return Some(self.emit_eq_refl(dag, a));
        }
        let target = Constraint::Eq { a, b };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        if let Some(rev) = self.find_step(&Constraint::Eq { a: b, b: a }) {
            return self.emit_eq_sym(dag, rev);
        }
        if let Some(s) = self.try_emit_ring_or_const_eq(dag, a, b) {
            return Some(s);
        }
        if let Some(rev) = self.try_emit_ring_or_const_eq(dag, b, a) {
            return self.emit_eq_sym(dag, rev);
        }
        // Direct `Add(x, Sub(y, x)) == y` before normalizing `Sub(y, x)` away!
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: xa,
            b: xb,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        {
            if let Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: sy,
                b: sx,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(xb as usize).copied()
            {
                if sy == b && sx == xa {
                    let comm = dag.alu_val(Width::W64, AluOp::Add, xb, xa);
                    if let (Some(s1), Some(s2)) = (
                        self.try_emit(
                            dag,
                            Constraint::Eq { a, b: comm },
                            ProofRule::RingAddrId { aux_node: None },
                        ),
                        self.try_emit(
                            dag,
                            Constraint::Eq { a: comm, b },
                            ProofRule::RingAddrId { aux_node: None },
                        ),
                    ) {
                        return self.chain_eq(dag, Some(s1), Some(s2));
                    }
                }
            }
        }
        // Direct `Sub(x, y) == x` / `Add(x, y) == x` / `Add(y, x) == x` when `y == 0` is proven,
        // before `normalize_node` rewrites constant LHS/RHS subtrees away.
        let c0_pre = dag.const_u64(0);
        for &(expr_n, other_n, flip) in &[(a, b, false), (b, a, true)] {
            if let Some(SymNode::AluVal {
                bin_op,
                w: Width::W64,
                a: sx,
                b: sy,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(expr_n as usize).copied()
            {
                let zero_other = if bin_op == AluOp::Sub && sx == other_n {
                    Some((sy, false))
                } else if bin_op == AluOp::Add && sx == other_n {
                    Some((sy, true))
                } else if bin_op == AluOp::Add && sy == other_n {
                    Some((sx, true))
                } else {
                    None
                };
                if let Some((zn, is_add)) = zero_other {
                    let eq_z0 = self
                        .find_step(&Constraint::Eq { a: zn, b: c0_pre })
                        .or_else(|| {
                            self.find_step(&Constraint::Eq { a: c0_pre, b: zn })
                                .and_then(|s| self.emit_eq_sym(dag, s))
                        })
                        .or_else(|| {
                            if zn != c0_pre
                                && !matches!(
                                    dag.nodes.get(zn as usize),
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Sub,
                                        ..
                                    })
                                )
                            {
                                self.prove_eq(dag, zn, c0_pre)
                            } else {
                                None
                            }
                        });
                    if let Some(eq_z0) = eq_z0 {
                        let e_other = self.emit_eq_refl(dag, other_n);
                        let (zeroed_n, eq1, eq2) = if is_add && sx == zn {
                            (
                                dag.alu_val(Width::W64, AluOp::Add, c0_pre, other_n),
                                Some(eq_z0),
                                Some(e_other),
                            )
                        } else {
                            (
                                dag.alu_val(Width::W64, bin_op, other_n, c0_pre),
                                Some(e_other),
                                Some(eq_z0),
                            )
                        };
                        if let Some(s_cong) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: expr_n,
                                b: zeroed_n,
                            },
                            ProofRule::Congruence {
                                eq1,
                                eq2,
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            if let Some(s_id) = self
                                .try_emit_ring_or_const_eq(dag, zeroed_n, other_n)
                                .or_else(|| {
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: zeroed_n,
                                            b: other_n,
                                        },
                                        ProofRule::EvalConst {
                                            eq1: None,
                                            eq2: None,
                                            eq3: None,
                                        },
                                    )
                                })
                            {
                                if let Some(s_tot) = self.chain_eq(dag, Some(s_cong), Some(s_id)) {
                                    return if flip {
                                        self.emit_eq_sym(dag, s_tot)
                                    } else {
                                        Some(s_tot)
                                    };
                                }
                            }
                        }
                    }
                }
            }
        }
        // Pre-normalization `And(x, Const(m)) == Const(tv)` / `Shr(x, Const(s)) == Const(tv)` when
        // `x` is `Const(n) +- y` (provably `== Const(n)` via `y == 0`) and `(n & m) == tv` / `(n >> s) == tv`.
        for &(expr_n, target_n, flip) in &[(a, b, false), (b, a, true)] {
            if let Some(tv) = dag.const_of(target_n) {
                let inner_x = match dag.nodes.get(expr_n as usize).copied() {
                    Some(SymNode::AluVal {
                        bin_op: AluOp::And,
                        w: Width::W64,
                        a: x,
                        b: mn,
                        cf_in: AbsFlagPub::Const(false),
                    }) => dag.const_of(mn).map(|m| (x, true, m, mn)),
                    Some(SymNode::ShiftVal {
                        sh_op: uws_x86_ct::isa::model::ShiftOp::Shr,
                        w: Width::W64,
                        a: x,
                        cnt: sn,
                    }) => dag
                        .const_of(sn)
                        .filter(|&s| s < 64)
                        .map(|s| (x, false, s, sn)),
                    _ => None,
                };
                if let Some((x, is_and, param_v, param_n)) = inner_x {
                    let cand_n = match dag.nodes.get(x as usize).copied() {
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub | AluOp::Add,
                            w: Width::W64,
                            a: lhs,
                            b: rhs,
                            cf_in: AbsFlagPub::Const(false),
                        }) => dag.const_of(lhs).or_else(|| {
                            dag.const_of(rhs).filter(|_| {
                                matches!(
                                    dag.nodes[x as usize],
                                    SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        ..
                                    }
                                )
                            })
                        }),
                        _ => None,
                    };
                    if let Some(n_val) = cand_n {
                        let matches_tv = if is_and {
                            (n_val & param_v) == tv
                        } else {
                            (n_val >> param_v) == tv
                        };
                        if matches_tv {
                            let cn = dag.const_u64(n_val);
                            if x != cn {
                                if let Some(eq_x) = self.prove_eq(dag, x, cn) {
                                    let folded = if is_and {
                                        dag.alu_val(Width::W64, AluOp::And, cn, param_n)
                                    } else {
                                        dag.shift_val(
                                            Width::W64,
                                            uws_x86_ct::isa::model::ShiftOp::Shr,
                                            cn,
                                            param_n,
                                        )
                                    };
                                    if let (Some(s_cong), Some(s_eval)) = (
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: expr_n,
                                                b: folded,
                                            },
                                            ProofRule::Congruence {
                                                eq1: Some(eq_x),
                                                eq2: None,
                                                eq3: None,
                                                feq: None,
                                            },
                                        ),
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: folded,
                                                b: target_n,
                                            },
                                            ProofRule::EvalConst {
                                                eq1: None,
                                                eq2: None,
                                                eq3: None,
                                            },
                                        ),
                                    ) {
                                        if let Some(s_tot) =
                                            self.chain_eq(dag, Some(s_cong), Some(s_eval))
                                        {
                                            return if flip {
                                                self.emit_eq_sym(dag, s_tot)
                                            } else {
                                                Some(s_tot)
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
        // `Add(x, Const(d)) == AddrVal(Some(x), None, _, d, MAX)` (either direction/order),
        // avoiding `RingAddrId`'s `c_d < av` node-id ordering restriction by going through
        // `AddrVal(Some(x), Some(Const(d)), 1, 0, MAX)`.
        for &(add_n, av_n, flip) in &[(a, b, false), (b, a, true)] {
            if let (
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: xa,
                    b: xb,
                    cf_in: AbsFlagPub::Const(false),
                }),
                Some(SymNode::AddrVal {
                    base: Some(ab),
                    index: None,
                    disp: ad,
                    mask: u64::MAX,
                    ..
                }),
            ) = (
                dag.nodes.get(add_n as usize).copied(),
                dag.nodes.get(av_n as usize).copied(),
            ) {
                let matched_comm = if xa == ab && dag.const_of(xb) == Some(ad) {
                    Some(false)
                } else if xb == ab && dag.const_of(xa) == Some(ad) {
                    Some(true)
                } else {
                    None
                };
                if let Some(need_comm) = matched_comm {
                    let s_comm = if need_comm {
                        let comm = dag.alu_val(Width::W64, AluOp::Add, xb, xa);
                        self.try_emit(
                            dag,
                            Constraint::Eq { a: add_n, b: comm },
                            ProofRule::RingAddrId { aux_node: None },
                        )
                    } else {
                        None
                    };
                    if !need_comm || s_comm.is_some() {
                        if let Some(s_eq) = self.prove_add_const_eq_addr_offset(dag, ab, ad, av_n) {
                            if let Some(s_tot) = self.chain_eq(dag, s_comm, Some(s_eq)) {
                                if flip {
                                    if let Some(s_rev) = self.emit_eq_sym(dag, s_tot) {
                                        return Some(s_rev);
                                    }
                                } else {
                                    return Some(s_tot);
                                }
                            }
                        }
                    }
                }
            }
        }
        // Direct `Add(sb, off) == p` or `Add(sb, off) == p + delta` where `off` shifts an
        // existential sub-slice offset `Sub(p, sub_base)` by `sd` (and optional `delta`) and
        // `sub_base == sb + sd`.
        for &(add_n, other_n, flip) in &[(a, b, false), (b, a, true)] {
            if let Some(s) = self.try_prove_add_base_sub_offset_eq(dag, add_n, other_n) {
                if flip {
                    if let Some(s_rev) = self.emit_eq_sym(dag, s) {
                        return Some(s_rev);
                    }
                } else {
                    return Some(s);
                }
            }
        }
        // Direct `Add(x, AddrVal(Some(ix), None, _, d)) == AddrVal(Some(x), Some(ix), 1, d)`
        // (and symmetric / commuted order) via two `RingAddrId` steps:
        // `Add(x, y) == AddrVal(Some(x), Some(y), 1, 0) == AddrVal(Some(x), Some(ix), 1, d)`.
        for &(add_n, av_n, flip) in &[(a, b, false), (b, a, true)] {
            if let (
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: xa,
                    b: xb,
                    cf_in: AbsFlagPub::Const(false),
                }),
                Some(SymNode::AddrVal {
                    base: Some(ab),
                    index: Some(aix),
                    scale: 1,
                    disp: ad,
                    mask: u64::MAX,
                }),
            ) = (
                dag.nodes.get(add_n as usize).copied(),
                dag.nodes.get(av_n as usize).copied(),
            ) {
                let match_order =
                    |nodes: &[SymNode], p: u16, q: u16, target_b: u16, target_ix: u16| -> bool {
                        if p != target_b {
                            return false;
                        }
                        matches!(
                            nodes.get(q as usize).copied(),
                            Some(SymNode::AddrVal {
                                base: Some(qix),
                                index: None,
                                disp: qd,
                                mask: u64::MAX,
                                ..
                            }) if qix == target_ix && qd == ad
                        )
                    };
                for &(tb, tix, need_swap_av) in &[(ab, aix, false), (aix, ab, true)] {
                    let (ord_add, s_comm) = if match_order(&dag.nodes, xa, xb, tb, tix) {
                        (add_n, None)
                    } else if match_order(&dag.nodes, xb, xa, tb, tix) {
                        let comm = dag.alu_val(Width::W64, AluOp::Add, xb, xa);
                        if let Some(sc) = self.try_emit(
                            dag,
                            Constraint::Eq { a: add_n, b: comm },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            (comm, Some(sc))
                        } else {
                            continue;
                        }
                    } else {
                        continue;
                    };
                    let q_node = if s_comm.is_none() { xb } else { xa };
                    let mid = dag.addr_val(Some(tb), Some(q_node), 1, 0, u64::MAX);
                    let target_av = if need_swap_av {
                        dag.addr_val(Some(tb), Some(tix), 1, ad, u64::MAX)
                    } else {
                        av_n
                    };
                    if let (Some(s1), Some(s2)) = (
                        self.try_emit(
                            dag,
                            Constraint::Eq { a: ord_add, b: mid },
                            ProofRule::RingAddrId { aux_node: None },
                        ),
                        self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: mid,
                                b: target_av,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        ),
                    ) {
                        let s12 = self.chain_eq(dag, Some(s1), Some(s2));
                        let s_with_swap = if need_swap_av {
                            if let Some(s_sw) = self.prove_addr_swap_base_index(dag, tb, tix, ad) {
                                self.chain_eq(dag, s12, Some(s_sw))
                            } else {
                                None
                            }
                        } else {
                            s12
                        };
                        if let Some(s_tot) = self.chain_eq(dag, s_comm, s_with_swap) {
                            if flip {
                                if let Some(s_rev) = self.emit_eq_sym(dag, s_tot) {
                                    return Some(s_rev);
                                }
                            } else {
                                return Some(s_tot);
                            }
                        }
                    }
                }
            }
        }

        // Fast structural check BEFORE `normalize_node` collapses shared prefixes
        // (e.g. `Add(rdi_0, end_off_n)` vs `Add(rdi_0, step_off_n)` or `rdi_0` on `Rep` `done_edge`!).
        let c0 = dag.const_u64(0);
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: x,
            b: y,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        {
            if x == b {
                if let Some(eq_y_0) = self.prove_eq(dag, y, c0) {
                    let e1 = self.emit_eq_refl(dag, x);
                    let add_0 = dag.alu_val(Width::W64, AluOp::Add, x, c0);
                    if let Some(s_cong) = self.try_emit(
                        dag,
                        Constraint::Eq { a, b: add_0 },
                        ProofRule::Congruence {
                            eq1: Some(e1),
                            eq2: Some(eq_y_0),
                            eq3: None,
                            feq: None,
                        },
                    ) {
                        if let Some(s_id) = self.try_emit(
                            dag,
                            Constraint::Eq { a: add_0, b: x },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            if let Some(s_tot) = self.chain_eq(dag, Some(s_cong), Some(s_id)) {
                                return Some(s_tot);
                            }
                        }
                    }
                }
            }
        }
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: x,
            b: y,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(b as usize).copied()
        {
            if x == a {
                if let Some(eq_y_0) = self.prove_eq(dag, y, c0) {
                    let e1 = self.emit_eq_refl(dag, x);
                    let add_0 = dag.alu_val(Width::W64, AluOp::Add, x, c0);
                    if let Some(s_cong) = self.try_emit(
                        dag,
                        Constraint::Eq { a: b, b: add_0 },
                        ProofRule::Congruence {
                            eq1: Some(e1),
                            eq2: Some(eq_y_0),
                            eq3: None,
                            feq: None,
                        },
                    ) {
                        if let Some(s_id) = self.try_emit(
                            dag,
                            Constraint::Eq { a: add_0, b: x },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            if let Some(s_ba) = self.chain_eq(dag, Some(s_cong), Some(s_id)) {
                                if let Some(s_ab) = self.emit_eq_sym(dag, s_ba) {
                                    return Some(s_ab);
                                }
                            }
                        }
                    }
                }
            }
        }
        if let (
            Some(SymNode::AluVal {
                bin_op: op1,
                w: w1,
                a: a1,
                b: b1,
                cf_in: AbsFlagPub::Const(false),
            }),
            Some(SymNode::AluVal {
                bin_op: op2,
                w: w2,
                a: a2,
                b: b2,
                cf_in: AbsFlagPub::Const(false),
            }),
        ) = (
            dag.nodes.get(a as usize).copied(),
            dag.nodes.get(b as usize).copied(),
        ) {
            if op1 == op2 && w1 == w2 && a1 == a2 {
                if let Some(e2) = self.prove_eq(dag, b1, b2) {
                    let e1 = self.emit_eq_refl(dag, a1);
                    if let Some(s) = self.try_emit(
                        dag,
                        Constraint::Eq { a, b },
                        ProofRule::Congruence {
                            eq1: Some(e1),
                            eq2: Some(e2),
                            eq3: None,
                            feq: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }

        let (ca, eq_a) = self.normalize_node(dag, a);
        let (cb, eq_b) = self.normalize_node(dag, b);
        if let (Some(va), Some(vb)) = (dag.const_of(ca), dag.const_of(cb)) {
            if va != vb && va != 0 && vb != 0 {
                return None;
            }
        }
        let eq_mid = if ca == cb {
            None
        } else if let Some(s) = self.prove_eq_between_canons(dag, ca, cb, ca == a && cb == b) {
            Some(s)
        } else {
            for cand_a in [a, ca] {
                if cand_a == ca && ca == a {
                    continue;
                }
                if let Some((sa, eq_sa)) = self.simplify_base_off_eq(dag, cand_a) {
                    if let Some(s_tail) = self.prove_eq(dag, sa, b) {
                        let eq_a_pre = if cand_a == a { None } else { eq_a };
                        let left = self.chain_eq(dag, eq_a_pre, Some(eq_sa));
                        return self.chain_eq(dag, left, Some(s_tail));
                    }
                }
            }
            for cand_b in [b, cb] {
                if cand_b == cb && cb == b {
                    continue;
                }
                if let Some((sb, eq_sb)) = self.simplify_base_off_eq(dag, cand_b) {
                    if let Some(s_tail) = self.prove_eq(dag, a, sb) {
                        let eq_b_pre = if cand_b == b { None } else { eq_b };
                        let eq_b_tot = self.chain_eq(dag, eq_b_pre, Some(eq_sb))?;
                        let eq_b_sym = self.emit_eq_sym(dag, eq_b_tot)?;
                        return self.chain_eq(dag, Some(s_tail), Some(eq_b_sym));
                    }
                }
            }
            return None;
        };
        let left = self.chain_eq(dag, eq_a, eq_mid);
        let eq_b_sym = match eq_b {
            Some(sb) => Some(self.emit_eq_sym(dag, sb)?),
            None => None,
        };
        Some(
            self.chain_eq(dag, left, eq_b_sym)
                .unwrap_or_else(|| self.emit_eq_refl(dag, a)),
        )
    }
    fn prove_eq_between_canons(
        &mut self,
        dag: &mut SymDag,
        ca: u16,
        cb: u16,
        already_tried_direct: bool,
    ) -> Option<u16> {
        if ca == cb {
            return Some(self.emit_eq_refl(dag, ca));
        }
        if let (Some(va), Some(vb)) = (dag.const_of(ca), dag.const_of(cb)) {
            if va != vb {
                if va == 0 {
                    if let Some(s) = self.try_prove_rep_split_eq(dag, ca, cb) {
                        return Some(s);
                    }
                } else if vb == 0 {
                    if let Some(s) = self.try_prove_rep_split_eq(dag, cb, ca) {
                        return self.emit_eq_sym(dag, s);
                    }
                }
                return None;
            }
        }
        if !already_tried_direct {
            if let Some(s) = self.try_emit_ring_or_const_eq(dag, ca, cb) {
                return Some(s);
            }
            if let Some(rev) = self.try_emit_ring_or_const_eq(dag, cb, ca) {
                return self.emit_eq_sym(dag, rev);
            }
        }
        if let Some(path) = self.bfs_eq_steps(dag, ca, cb) {
            return Some(path);
        }
        // Antisymmetry (`Ule(ca, cb) && Ule(cb, ca) ==> Eq(ca, cb)`), e.g. pruning the
        // 15th back-edge of a `< 16` tail-padding loop once `15 <= rem` and `rem <= 15`.
        let u1 = self
            .find_step(&Constraint::Ule { a: ca, b: cb })
            .or_else(|| self.prove_ule_for_norm(dag, ca, cb));
        if let Some(s1) = u1 {
            let u2 = self
                .find_step(&Constraint::Ule { a: cb, b: ca })
                .or_else(|| self.prove_ule_for_norm(dag, cb, ca));
            if let Some(s2) = u2 {
                if let Some(eq_s) = self.try_emit(
                    dag,
                    Constraint::Eq { a: ca, b: cb },
                    ProofRule::OrderBasic {
                        p1: Some(s1),
                        p2: Some(s2),
                    },
                ) {
                    return Some(eq_s);
                }
            }
        }
        // Scaled `AddrVal` <-> `MulLo`:
        // - `AddrVal(None, Some(x), s, 0, MAX) == MulLo(signed, W64, ma, Const(s))` (via `x == ma`)
        // - `AddrVal(None, Some(x), s, d, MAX) == (MulLo(signed, W64, ma, Const(s)) + d)`
        for &(av_n, mul_n, flip) in &[(ca, cb, false), (cb, ca, true)] {
            if let Some(SymNode::AddrVal {
                base: None,
                index: Some(x),
                scale: sc,
                disp: d,
                mask: u64::MAX,
            }) = dag.nodes.get(av_n as usize).copied()
            {
                if sc > 1 {
                    let av0 = if d == 0 {
                        av_n
                    } else {
                        dag.addr_val(None, Some(x), sc, 0, u64::MAX)
                    };
                    let (m_base, m_disp) = if d == 0 {
                        (mul_n, 0)
                    } else {
                        dag.as_base_plus_disp(mul_n)
                    };
                    if m_disp == d {
                        if let Some(SymNode::MulLo {
                            signed,
                            w: Width::W64,
                            a: ma,
                            b: mb,
                        }) = dag.nodes.get(m_base as usize).copied()
                        {
                            if dag.const_of(mb) == Some(sc as u64) {
                                let mul_x = dag.mul_lo(Width::W64, signed, x, mb);
                                if let Some(s_av0_mx) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: av0, b: mul_x },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    let eq_av0_mb = if x == ma {
                                        Some(s_av0_mx)
                                    } else if let Some(eq_x_ma) = self.prove_eq(dag, x, ma) {
                                        let e_mb = self.emit_eq_refl(dag, mb);
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: mul_x,
                                                b: m_base,
                                            },
                                            ProofRule::Congruence {
                                                eq1: Some(eq_x_ma),
                                                eq2: Some(e_mb),
                                                eq3: None,
                                                feq: None,
                                            },
                                        )
                                        .and_then(|s_c| {
                                            self.chain_eq(dag, Some(s_av0_mx), Some(s_c))
                                        })
                                    } else {
                                        None
                                    };
                                    if let Some(eq0) = eq_av0_mb {
                                        let eq_tot = if d == 0 {
                                            Some(eq0)
                                        } else {
                                            let wrap0 = dag.addr_offset(av0, d);
                                            let wrap_m = dag.addr_offset(m_base, d);
                                            let eq_av_w0 = self
                                                .try_emit(
                                                    dag,
                                                    Constraint::Eq { a: wrap0, b: av_n },
                                                    ProofRule::RingAddrId { aux_node: None },
                                                )
                                                .and_then(|s| self.emit_eq_sym(dag, s));
                                            let eq_w0_wm = if wrap0 == wrap_m {
                                                Some(self.emit_eq_refl(dag, wrap0))
                                            } else {
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Eq {
                                                        a: wrap0,
                                                        b: wrap_m,
                                                    },
                                                    ProofRule::Congruence {
                                                        eq1: Some(eq0),
                                                        eq2: None,
                                                        eq3: None,
                                                        feq: None,
                                                    },
                                                )
                                            };
                                            let eq_wm_mul = if wrap_m == mul_n {
                                                None
                                            } else {
                                                self.prove_add_const_eq_addr_offset(
                                                    dag, m_base, d, wrap_m,
                                                )
                                                .and_then(|s| self.emit_eq_sym(dag, s))
                                            };
                                            let s12 = self.chain_eq(dag, eq_av_w0, eq_w0_wm);
                                            if wrap_m == mul_n {
                                                s12
                                            } else {
                                                self.chain_eq(dag, s12, eq_wm_mul)
                                            }
                                        };
                                        if let Some(eq_res) = eq_tot {
                                            return if flip {
                                                self.emit_eq_sym(dag, eq_res)
                                            } else {
                                                Some(eq_res)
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
        // `AddrVal(Some(b), Some(ix), 1, d) == AddrVal(Some(s), None, 1, d)` when `Add(b, ix) == s`!
        for (bi_side, s_side, flip) in [(ca, cb, false), (cb, ca, true)] {
            if let (
                Some(SymNode::AddrVal {
                    base: Some(b0),
                    index: Some(ix0),
                    scale: 1,
                    disp: d1,
                    mask: u64::MAX,
                }),
                Some(SymNode::AddrVal {
                    base: Some(s0),
                    index: None,
                    disp: d2,
                    mask: u64::MAX,
                    ..
                }),
            ) = (
                dag.nodes.get(bi_side as usize).copied(),
                dag.nodes.get(s_side as usize).copied(),
            ) {
                if d1 == d2 {
                    let av0 = dag.addr_val(Some(b0), Some(ix0), 1, 0, u64::MAX);
                    let av_wrap = dag.addr_offset(av0, d1);
                    let add0 = dag.alu_val(Width::W64, AluOp::Add, b0, ix0);
                    if let Some(eq_add_s) = self.prove_eq(dag, add0, s0) {
                        if let Some(eq_av0_add) = self
                            .try_emit(
                                dag,
                                Constraint::Eq { a: add0, b: av0 },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                            .and_then(|s| self.emit_eq_sym(dag, s))
                        {
                            if let Some(eq_av0_s) =
                                self.chain_eq(dag, Some(eq_av0_add), Some(eq_add_s))
                            {
                                if let Some(eq_bi_wrap) = self
                                    .try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: av_wrap,
                                            b: bi_side,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )
                                    .and_then(|s| self.emit_eq_sym(dag, s))
                                {
                                    if let Some(eq_wrap_s) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: av_wrap,
                                            b: s_side,
                                        },
                                        ProofRule::Congruence {
                                            eq1: Some(eq_av0_s),
                                            eq2: None,
                                            eq3: None,
                                            feq: None,
                                        },
                                    ) {
                                        if let Some(eq_bi_s) =
                                            self.chain_eq(dag, Some(eq_bi_wrap), Some(eq_wrap_s))
                                        {
                                            return if flip {
                                                self.emit_eq_sym(dag, eq_bi_s)
                                            } else {
                                                Some(eq_bi_s)
                                            };
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // `AddrVal(Some(b0), Some(ix0), 1, d, MAX) == AluVal(Add, b0, AddrVal(Some(ix0), None, _, d, MAX))`
            // (and commuted operand orders)!
            if let (
                Some(SymNode::AddrVal {
                    base: Some(b0),
                    index: Some(ix0),
                    scale: 1,
                    disp: d1,
                    mask: u64::MAX,
                }),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: add_a,
                    b: add_b,
                    cf_in: AbsFlagPub::Const(false),
                }),
            ) = (
                dag.nodes.get(bi_side as usize).copied(),
                dag.nodes.get(s_side as usize).copied(),
            ) {
                // Convert `s_side = Add(add_a, add_b)` -> `AddrVal(Some(add_a), Some(add_b), 1, 0)`
                // and normalize it (which flattens nested `AddrVal` in either base or index!).
                let av_ab = dag.addr_val(Some(add_a), Some(add_b), 1, 0, u64::MAX);
                if let Some(e_add_av) = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: s_side,
                        b: av_ab,
                    },
                    ProofRule::RingAddrId { aux_node: None },
                ) {
                    let (av_norm, e_av_norm) = self.normalize_node(dag, av_ab);
                    let e_s_norm = self.chain_eq(dag, Some(e_add_av), e_av_norm);
                    let target_swapped = dag.addr_val(Some(ix0), Some(b0), 1, d1, u64::MAX);
                    if av_norm == bi_side {
                        if let Some(eq_s_bi) = e_s_norm {
                            return if flip {
                                Some(eq_s_bi)
                            } else {
                                self.emit_eq_sym(dag, eq_s_bi)
                            };
                        }
                    } else if av_norm == target_swapped {
                        if let Some(e_swap) = self.prove_addr_swap_base_index(dag, ix0, b0, d1) {
                            if let Some(eq_s_bi) = self.chain_eq(dag, e_s_norm, Some(e_swap)) {
                                return if flip {
                                    Some(eq_s_bi)
                                } else {
                                    self.emit_eq_sym(dag, eq_s_bi)
                                };
                            }
                        }
                    }
                }
            }
        }
        // `rep stos/movs` 2-phase or 3-phase byte-count sum identity:
        // `c1 + ((r - c1) >> k) * (1 << k) + ((r - c1) & ((1 << k) - 1)) == r` (and 2-phase `c1 = 0`).
        for &(expr, target, flip) in &[(ca, cb, false), (cb, ca, true)] {
            if let Some(s_rep) = self.try_prove_rep_split_eq(dag, expr, target) {
                return if flip {
                    self.emit_eq_sym(dag, s_rep)
                } else {
                    Some(s_rep)
                };
            }
            if matches!(dag.nodes.get(expr as usize), Some(SymNode::Var(_))) {
                let adj_cands: Vec<(u16, u16, bool)> = self
                    .eq_adj
                    .get(&expr)
                    .map(|nbrs| {
                        nbrs.iter()
                            .copied()
                            .filter(|&(rhs, _, _)| {
                                rhs != expr
                                    && matches!(
                                        dag.nodes.get(rhs as usize),
                                        Some(SymNode::AluVal { .. } | SymNode::MulLo { .. })
                                    )
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                for (rhs, st_idx, dir) in adj_cands {
                    if let Some(s_rep) = self.try_prove_rep_split_eq(dag, rhs, target) {
                        let eq_expr_rhs = if dir {
                            Some(st_idx)
                        } else {
                            self.emit_eq_sym(dag, st_idx)
                        };
                        if let Some(tot) = self.chain_eq(dag, eq_expr_rhs, Some(s_rep)) {
                            return if flip {
                                self.emit_eq_sym(dag, tot)
                            } else {
                                Some(tot)
                            };
                        }
                    }
                }
            }
        }
        // Structural Congruence on binary `AluVal(cf_in = false)` and `MulLo`,
        // plus `x * 0 == 0` / `x + 0 == x` when an assumption equates an operand to `0`!
        let c0 = dag.const_u64(0);
        if ca == c0 || cb == c0 {
            let (mul_side, is_ca_mul) = if ca == c0 { (cb, false) } else { (ca, true) };
            if let Some(SymNode::MulLo {
                signed,
                w: Width::W64,
                a: ma,
                b: mb,
            }) = dag.nodes.get(mul_side as usize).copied()
            {
                if dag.const_of(mb).is_some() {
                    if let Some(eq_ma_0) = self.prove_eq(dag, ma, c0) {
                        let e2 = self.emit_eq_refl(dag, mb);
                        let mul_0 = dag.mul_lo(Width::W64, signed, c0, mb);
                        if let Some(s_cong) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: mul_side,
                                b: mul_0,
                            },
                            ProofRule::Congruence {
                                eq1: Some(eq_ma_0),
                                eq2: Some(e2),
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            if let Some(s_eval) = self.try_emit(
                                dag,
                                Constraint::Eq { a: mul_0, b: c0 },
                                ProofRule::EvalConst {
                                    eq1: None,
                                    eq2: None,
                                    eq3: None,
                                },
                            ) {
                                if let Some(s_tot) = self.chain_eq(dag, Some(s_cong), Some(s_eval))
                                {
                                    return if is_ca_mul {
                                        Some(s_tot)
                                    } else {
                                        self.emit_eq_sym(dag, s_tot)
                                    };
                                }
                            }
                        }
                    }
                }
                if dag.const_of(ma).is_some() {
                    if let Some(eq_mb_0) = self.prove_eq(dag, mb, c0) {
                        let e1 = self.emit_eq_refl(dag, ma);
                        let mul_0 = dag.mul_lo(Width::W64, signed, ma, c0);
                        if let Some(s_cong) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: mul_side,
                                b: mul_0,
                            },
                            ProofRule::Congruence {
                                eq1: Some(e1),
                                eq2: Some(eq_mb_0),
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            if let Some(s_eval) = self.try_emit(
                                dag,
                                Constraint::Eq { a: mul_0, b: c0 },
                                ProofRule::EvalConst {
                                    eq1: None,
                                    eq2: None,
                                    eq3: None,
                                },
                            ) {
                                if let Some(s_tot) = self.chain_eq(dag, Some(s_cong), Some(s_eval))
                                {
                                    return if is_ca_mul {
                                        Some(s_tot)
                                    } else {
                                        self.emit_eq_sym(dag, s_tot)
                                    };
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: x,
            b: y,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(ca as usize).copied()
        {
            if x == cb {
                if let Some(eq_y_0) = self.prove_eq(dag, y, c0) {
                    let e1 = self.emit_eq_refl(dag, x);
                    let add_0 = dag.alu_val(Width::W64, AluOp::Add, x, c0);
                    if let Some(s_cong) = self.try_emit(
                        dag,
                        Constraint::Eq { a: ca, b: add_0 },
                        ProofRule::Congruence {
                            eq1: Some(e1),
                            eq2: Some(eq_y_0),
                            eq3: None,
                            feq: None,
                        },
                    ) {
                        if let Some(s_id) = self.try_emit(
                            dag,
                            Constraint::Eq { a: add_0, b: x },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            if let Some(s_tot) = self.chain_eq(dag, Some(s_cong), Some(s_id)) {
                                return Some(s_tot);
                            }
                        }
                    }
                }
            } else if y == cb {
                if let Some(eq_x_0) = self.prove_eq(dag, x, c0) {
                    let e2 = self.emit_eq_refl(dag, y);
                    let add_0 = dag.alu_val(Width::W64, AluOp::Add, c0, y);
                    if let Some(s_cong) = self.try_emit(
                        dag,
                        Constraint::Eq { a: ca, b: add_0 },
                        ProofRule::Congruence {
                            eq1: Some(eq_x_0),
                            eq2: Some(e2),
                            eq3: None,
                            feq: None,
                        },
                    ) {
                        if let Some(s_id) = self.try_emit(
                            dag,
                            Constraint::Eq { a: add_0, b: y },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            if let Some(s_tot) = self.chain_eq(dag, Some(s_cong), Some(s_id)) {
                                return Some(s_tot);
                            }
                        }
                    }
                }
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
            if x == cb {
                if let Some(eq_y_0) = self.prove_eq(dag, y, c0) {
                    let e1 = self.emit_eq_refl(dag, x);
                    let sub_0 = dag.alu_val(Width::W64, AluOp::Sub, x, c0);
                    if let Some(s_cong) = self.try_emit(
                        dag,
                        Constraint::Eq { a: ca, b: sub_0 },
                        ProofRule::Congruence {
                            eq1: Some(e1),
                            eq2: Some(eq_y_0),
                            eq3: None,
                            feq: None,
                        },
                    ) {
                        if let Some(s_id) = self.try_emit(
                            dag,
                            Constraint::Eq { a: sub_0, b: x },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            if let Some(s_tot) = self.chain_eq(dag, Some(s_cong), Some(s_id)) {
                                return Some(s_tot);
                            }
                        }
                    }
                }
            }
        }
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add | AluOp::Sub,
            w: Width::W64,
            a: x,
            b: y,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(cb as usize).copied()
        {
            if x == ca || y == ca {
                if let Some(rev) = self.prove_eq_between_canons(dag, cb, ca, true) {
                    return self.emit_eq_sym(dag, rev);
                }
            }
        }
        // Bridge `And(W64, x, !(ck - 1))` (and `And(W32, x, 0xffff_ffff & !(ck - 1))` when `x <= u32::MAX`)
        // == `MulLo(false, W64, Shr(x, sh), ck)` when comparing against `Const(0)` or `MulLo(false, W64, v, ck)`!
        for (and_side, other_side, forward) in [(ca, cb, true), (cb, ca, false)] {
            if other_side != c0
                && !matches!(
                    dag.nodes.get(other_side as usize),
                    Some(SymNode::MulLo {
                        signed: false,
                        w: Width::W64,
                        ..
                    })
                )
            {
                continue;
            }
            if !matches!(
                dag.nodes.get(and_side as usize),
                Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    ..
                })
            ) {
                continue;
            }
            let (and_w64, eq_and_to_w64) = match self.prove_and_w32_to_w64_eq(dag, and_side, 1) {
                Some((w64_n, eq_st)) => (w64_n, Some(eq_st)),
                None => (and_side, None),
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
                        if ck.is_power_of_two() && ck > 1 {
                            let sh = ck.trailing_zeros() as u64;
                            let sh_n = dag.const_u64(sh);
                            let q_n = dag.shift_val(Width::W64, ShiftOp::Shr, x_and, sh_n);
                            let k_n = dag.const_u64(ck);
                            let mul_q = dag.mul_lo(Width::W64, false, q_n, k_n);
                            if other_side == c0 {
                                if let Some(eq_q_0) = self.prove_eq(dag, q_n, c0) {
                                    let e2 = self.emit_eq_refl(dag, k_n);
                                    let mul_0 = dag.mul_lo(Width::W64, false, c0, k_n);
                                    if let Some(eq_mq_and) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: mul_q,
                                            b: and_w64,
                                        },
                                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                    ) {
                                        if let Some(eq_w64_mq) = self.emit_eq_sym(dag, eq_mq_and) {
                                            let eq_and_mq =
                                                self.chain_eq(dag, eq_and_to_w64, Some(eq_w64_mq));
                                            if let Some(eq_mq_m0) = self.try_emit(
                                                dag,
                                                Constraint::Eq { a: mul_q, b: mul_0 },
                                                ProofRule::Congruence {
                                                    eq1: Some(eq_q_0),
                                                    eq2: Some(e2),
                                                    eq3: None,
                                                    feq: None,
                                                },
                                            ) {
                                                if let Some(eq_m0_0) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq { a: mul_0, b: c0 },
                                                    ProofRule::EvalConst {
                                                        eq1: None,
                                                        eq2: None,
                                                        eq3: None,
                                                    },
                                                ) {
                                                    let s12 = self.chain_eq(
                                                        dag,
                                                        eq_and_mq,
                                                        Some(eq_mq_m0),
                                                    );
                                                    if let Some(s_tot) =
                                                        self.chain_eq(dag, s12, Some(eq_m0_0))
                                                    {
                                                        return if forward {
                                                            Some(s_tot)
                                                        } else {
                                                            self.emit_eq_sym(dag, s_tot)
                                                        };
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            } else if let Some(SymNode::MulLo {
                                signed: false,
                                w: Width::W64,
                                a: v,
                                b: k2,
                            }) = dag.nodes.get(other_side as usize).copied()
                            {
                                if k2 == k_n {
                                    if let Some(eq_q_v) = self.prove_eq(dag, q_n, v) {
                                        let e2 = self.emit_eq_refl(dag, k_n);
                                        if let Some(eq_mq_and) = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: mul_q,
                                                b: and_w64,
                                            },
                                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                        ) {
                                            if let Some(eq_w64_mq) =
                                                self.emit_eq_sym(dag, eq_mq_and)
                                            {
                                                let eq_and_mq = self.chain_eq(
                                                    dag,
                                                    eq_and_to_w64,
                                                    Some(eq_w64_mq),
                                                );
                                                if let Some(eq_mq_other) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq {
                                                        a: mul_q,
                                                        b: other_side,
                                                    },
                                                    ProofRule::Congruence {
                                                        eq1: Some(eq_q_v),
                                                        eq2: Some(e2),
                                                        eq3: None,
                                                        feq: None,
                                                    },
                                                ) {
                                                    if let Some(s_tot) = self.chain_eq(
                                                        dag,
                                                        eq_and_mq,
                                                        Some(eq_mq_other),
                                                    ) {
                                                        return if forward {
                                                            Some(s_tot)
                                                        } else {
                                                            self.emit_eq_sym(dag, s_tot)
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
                }
            }
        }
        match (
            dag.nodes.get(ca as usize).copied(),
            dag.nodes.get(cb as usize).copied(),
        ) {
            (
                Some(SymNode::AluVal {
                    bin_op: op1,
                    w: w1,
                    a: a1,
                    b: b1,
                    cf_in: AbsFlagPub::Const(false),
                }),
                Some(SymNode::AluVal {
                    bin_op: op2,
                    w: w2,
                    a: a2,
                    b: b2,
                    cf_in: AbsFlagPub::Const(false),
                }),
            ) if op1 == op2 && w1 == w2 && (a1 == a2 || b1 == b2) => {
                if let (Some(e1), Some(e2)) =
                    (self.prove_eq(dag, a1, a2), self.prove_eq(dag, b1, b2))
                {
                    if let Some(s) = self.try_emit(
                        dag,
                        Constraint::Eq { a: ca, b: cb },
                        ProofRule::Congruence {
                            eq1: Some(e1),
                            eq2: Some(e2),
                            eq3: None,
                            feq: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
            (
                Some(SymNode::MulLo {
                    signed: s1,
                    w: w1,
                    a: a1,
                    b: b1,
                }),
                Some(SymNode::MulLo {
                    signed: s2,
                    w: w2,
                    a: a2,
                    b: b2,
                }),
            ) if s1 == s2 && w1 == w2 && (a1 == a2 || b1 == b2) => {
                if let (Some(e1), Some(e2)) =
                    (self.prove_eq(dag, a1, a2), self.prove_eq(dag, b1, b2))
                {
                    if let Some(s) = self.try_emit(
                        dag,
                        Constraint::Eq { a: ca, b: cb },
                        ProofRule::Congruence {
                            eq1: Some(e1),
                            eq2: Some(e2),
                            eq3: None,
                            feq: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
            _ => {}
        }
        let (ra, da) = dag.as_base_plus_disp(ca);
        let (rb, db) = dag.as_base_plus_disp(cb);
        if ra != rb && da == db && ra != ca && rb != cb {
            if let Some(eq_roots) = self.bfs_eq_steps(dag, ra, rb) {
                let rebuilt_a = dag.addr_offset(ra, da);
                let rebuilt_b = dag.addr_offset(rb, db);
                let s_cong = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: rebuilt_a,
                        b: rebuilt_b,
                    },
                    ProofRule::Congruence {
                        eq1: Some(eq_roots),
                        eq2: None,
                        eq3: None,
                        feq: None,
                    },
                )?;
                let ea = self.prove_eq(dag, ca, rebuilt_a)?;
                let eb = self.prove_eq(dag, rebuilt_b, cb)?;
                let mid = self.chain_eq(dag, Some(ea), Some(s_cong));
                return self.chain_eq(dag, mid, Some(eb));
            }
        }
        if let Some(s_ac) = self.prove_ac_add_eq(dag, ca, cb) {
            return Some(s_ac);
        }
        let needs_aux = matches!(
            dag.nodes.get(ca as usize),
            Some(
                SymNode::AluVal {
                    bin_op: AluOp::Add | AluOp::Sub,
                    ..
                } | SymNode::AddrVal { .. }
                    | SymNode::UnaryVal { .. }
                    | SymNode::MulLo { .. }
            )
        ) || matches!(
            dag.nodes.get(cb as usize),
            Some(
                SymNode::AluVal {
                    bin_op: AluOp::Add | AluOp::Sub,
                    ..
                } | SymNode::AddrVal { .. }
                    | SymNode::UnaryVal { .. }
                    | SymNode::MulLo { .. }
            )
        );
        if needs_aux {
            let const_1 = dag.const_u64(1);
            let mut aux_cands: Vec<u16> = Vec::with_capacity(10);
            let mut push_aux = |u: u16| {
                if !aux_cands.contains(&u) {
                    aux_cands.push(u);
                }
            };
            for u in [ca, cb, ra, rb, const_1] {
                push_aux(u);
            }
            for n in [ca, cb] {
                match dag.nodes.get(n as usize).copied() {
                    Some(SymNode::AluVal { a: u, b: v, .. }) => {
                        push_aux(u);
                        push_aux(v);
                    }
                    Some(SymNode::AddrVal { base, index, .. }) => {
                        if let Some(u) = base {
                            push_aux(u);
                        }
                        if let Some(v) = index {
                            push_aux(v);
                        }
                    }
                    _ => {}
                }
            }
            for cand_aux in aux_cands {
                if let Some(s) = self.try_emit(
                    dag,
                    Constraint::Eq { a: ca, b: cb },
                    ProofRule::RingAddrId {
                        aux_node: Some(cand_aux),
                    },
                ) {
                    return Some(s);
                }
                if let Some(rev) = self.try_emit(
                    dag,
                    Constraint::Eq { a: cb, b: ca },
                    ProofRule::RingAddrId {
                        aux_node: Some(cand_aux),
                    },
                ) {
                    return self.emit_eq_sym(dag, rev);
                }
            }
        }
        let (fa, eq_ca_fa) = match self.try_fold_add_sub_const(dag, ca) {
            Some((f, eq_f)) => (f, Some(eq_f)),
            None => (ca, None),
        };
        let (fb, eq_cb_fb) = match self.try_fold_add_sub_const(dag, cb) {
            Some((f, eq_f)) => (f, Some(eq_f)),
            None => (cb, None),
        };
        if (fa, fb) != (ca, cb) {
            if let Some(eq_mid) = self.prove_eq(dag, fa, fb) {
                let left = self.chain_eq(dag, eq_ca_fa, Some(eq_mid));
                let eq_cb_sym = match eq_cb_fb {
                    Some(s) => Some(self.emit_eq_sym(dag, s)?),
                    None => None,
                };
                if let Some(tot) = self.chain_eq(dag, left, eq_cb_sym) {
                    return Some(tot);
                }
            }
        }
        thread_local! {
            static SHIFT_DEPTH: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
        }
        let sd = SHIFT_DEPTH.with(|c| c.get());
        if sd < 2 {
            SHIFT_DEPTH.with(|c| c.set(sd + 1));
            struct ShiftReset;
            impl Drop for ShiftReset {
                fn drop(&mut self) {
                    SHIFT_DEPTH.with(|c| c.set(c.get().saturating_sub(1)));
                }
            }
            let _shift_guard = ShiftReset;
            for &(side_n, other_n, flip) in &[(ca, cb, false), (cb, ca, true)] {
                if let Some(SymNode::AddrVal {
                    base: Some(v),
                    index: None,
                    disp: d,
                    mask: u64::MAX,
                    ..
                }) = dag.nodes.get(side_n as usize).copied()
                {
                    if d >= 1 {
                        let mut shift_cands: Vec<(u16, u16, u16, bool)> = Vec::new();
                        for (si, st) in self.steps.iter().enumerate() {
                            let Constraint::Eq { a: ea, b: eb } = st.out else {
                                continue;
                            };
                            for &(u_inc, rhs, fwd) in &[(ea, eb, true), (eb, ea, false)] {
                                let is_v_p1 = match dag.nodes.get(u_inc as usize).copied() {
                                    Some(SymNode::UnaryVal {
                                        un_op: uws_x86_ct::isa::model::UnaryOp::Inc,
                                        w: Width::W64,
                                        a,
                                    }) if a == v => true,
                                    Some(SymNode::AddrVal {
                                        base: Some(a),
                                        index: None,
                                        disp: 1,
                                        mask: u64::MAX,
                                        ..
                                    }) if a == v => true,
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        a,
                                        b: c1,
                                        cf_in: AbsFlagPub::Const(false),
                                    }) if a == v && dag.const_of(c1) == Some(1) => true,
                                    _ => false,
                                };
                                if !is_v_p1 {
                                    continue;
                                }
                                if matches!(
                                    dag.nodes.get(rhs as usize).copied(),
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Sub,
                                        w: Width::W64,
                                        a: sc1,
                                        ..
                                    }) if dag.const_of(sc1).is_some()
                                ) {
                                    shift_cands.push((u_inc, rhs, si as u16, fwd));
                                }
                            }
                        }
                        for (u_inc, rhs, eq_si, fwd) in shift_cands {
                            let Some(eq_u_rhs) = (if fwd {
                                Some(eq_si)
                            } else {
                                self.emit_eq_sym(dag, eq_si)
                            }) else {
                                continue;
                            };
                            let v_p1 = dag.addr_offset(v, 1);
                            let eq_vp1_u = if v_p1 == u_inc {
                                Some(self.emit_eq_refl(dag, v_p1))
                            } else {
                                self.prove_eq(dag, v_p1, u_inc)
                            };
                            let Some(eq_vp1_u) = eq_vp1_u else {
                                continue;
                            };
                            let Some(eq_vp1_rhs) =
                                self.chain_eq(dag, Some(eq_vp1_u), Some(eq_u_rhs))
                            else {
                                continue;
                            };
                            let rem = d.wrapping_sub(1);
                            let nested = dag.addr_offset(v_p1, rem);
                            let shifted = dag.addr_offset(rhs, rem);
                            let e_nest = if nested == side_n {
                                Some(self.emit_eq_refl(dag, side_n))
                            } else {
                                self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: nested,
                                        b: side_n,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                            };
                            let Some(e_nest) = e_nest else {
                                continue;
                            };
                            let Some(e_side_nest) = self.emit_eq_sym(dag, e_nest) else {
                                continue;
                            };
                            let Some(e_cong) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: nested,
                                    b: shifted,
                                },
                                ProofRule::Congruence {
                                    eq1: Some(eq_vp1_rhs),
                                    eq2: None,
                                    eq3: None,
                                    feq: None,
                                },
                            ) else {
                                continue;
                            };
                            let Some(eq_shift_other) = self.prove_eq(dag, shifted, other_n) else {
                                continue;
                            };
                            let s12 = self.chain_eq(dag, Some(e_side_nest), Some(e_cong));
                            if let Some(tot) = self.chain_eq(dag, s12, Some(eq_shift_other)) {
                                return if flip {
                                    self.emit_eq_sym(dag, tot)
                                } else {
                                    Some(tot)
                                };
                            }
                        }
                    }
                }
            }
        }
        None
    }
    fn try_fold_add_sub_const(&mut self, dag: &mut SymDag, n: u16) -> Option<(u16, u16)> {
        let parsed = match dag.nodes.get(n as usize).copied()? {
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            } => {
                let mut found = None;
                for &(sub_cand, c2_cand) in &[(a, b), (b, a)] {
                    if let (
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: c1_n,
                            b: z,
                            cf_in: AbsFlagPub::Const(false),
                        }),
                        Some(c2),
                    ) = (
                        dag.nodes.get(sub_cand as usize).copied(),
                        dag.const_of(c2_cand),
                    ) {
                        if let Some(c1) = dag.const_of(c1_n) {
                            found = Some((false, sub_cand, c1_n, z, c1, c2_cand, c2));
                            break;
                        }
                    }
                }
                found
            }
            SymNode::AddrVal {
                base: Some(sub_n),
                index: None,
                disp: c2,
                mask: u64::MAX,
                ..
            } if c2 > 0 => match dag.nodes.get(sub_n as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: c1_n,
                    b: z,
                    cf_in: AbsFlagPub::Const(false),
                }) => dag
                    .const_of(c1_n)
                    .map(|c1| (true, sub_n, c1_n, z, c1, dag.const_u64(c2), c2)),
                _ => None,
            },
            _ => None,
        };
        let (is_addr, sub_n, c1_n, z, c1, c2_n, c2) = parsed?;
        let add_c2_sub = dag.alu_val(Width::W64, AluOp::Add, c2_n, sub_n);
        let e1 = if n == add_c2_sub {
            Some(self.emit_eq_refl(dag, n))
        } else if is_addr {
            let e1a_rev = self.prove_add_const_eq_addr_offset(dag, sub_n, c2, n)?;
            let e1a = self.emit_eq_sym(dag, e1a_rev)?;
            let add_sub_c2 = dag.alu_val(Width::W64, AluOp::Add, sub_n, c2_n);
            if add_sub_c2 == add_c2_sub {
                Some(e1a)
            } else {
                let e1b = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: add_sub_c2,
                        b: add_c2_sub,
                    },
                    ProofRule::RingAddrId { aux_node: None },
                )?;
                self.chain_eq(dag, Some(e1a), Some(e1b))
            }
        } else {
            self.try_emit(
                dag,
                Constraint::Eq {
                    a: n,
                    b: add_c2_sub,
                },
                ProofRule::RingAddrId { aux_node: None },
            )
        }?;
        let add_c2_c1 = dag.alu_val(Width::W64, AluOp::Add, c2_n, c1_n);
        let sub_sum_z = dag.alu_val(Width::W64, AluOp::Sub, add_c2_c1, z);
        let e2_rev = self.try_emit(
            dag,
            Constraint::Eq {
                a: sub_sum_z,
                b: add_c2_sub,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let e2 = self.emit_eq_sym(dag, e2_rev)?;
        let sum_c = dag.const_u64(c1.wrapping_add(c2));
        let folded = dag.alu_val(Width::W64, AluOp::Sub, sum_c, z);
        let e_fold = if add_c2_c1 == sum_c {
            self.emit_eq_refl(dag, sum_c)
        } else {
            self.try_emit(
                dag,
                Constraint::Eq {
                    a: add_c2_c1,
                    b: sum_c,
                },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?
        };
        let r_z = self.emit_eq_refl(dag, z);
        let e3 = if sub_sum_z == folded {
            self.emit_eq_refl(dag, folded)
        } else {
            self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_sum_z,
                    b: folded,
                },
                ProofRule::Congruence {
                    eq1: Some(e_fold),
                    eq2: Some(r_z),
                    eq3: None,
                    feq: None,
                },
            )?
        };
        let s12 = self.chain_eq(dag, Some(e1), Some(e2))?;
        let tot = self.chain_eq(dag, Some(s12), Some(e3))?;
        Some((folded, tot))
    }
    fn bfs_eq_steps(&mut self, dag: &SymDag, src: u16, dst: u16) -> Option<u16> {
        if src == dst {
            return Some(self.emit_eq_refl(dag, src));
        }
        if !self.eq_adj.contains_key(&src) || !self.eq_adj.contains_key(&dst) {
            return None;
        }
        let mut prev: FxHashMap<u16, (u16, u16, bool)> = FxHashMap::default();
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(src);
        prev.insert(src, (src, 0, true));

        while let Some(u) = queue.pop_front() {
            if u == dst {
                break;
            }
            if let Some(neighbors) = self.eq_adj.get(&u) {
                for &(v, step_idx, forward) in neighbors {
                    if !prev.contains_key(&v) {
                        prev.insert(v, (u, step_idx, forward));
                        queue.push_back(v);
                    }
                }
            }
        }
        if !prev.contains_key(&dst) {
            return None;
        }
        let mut hops = Vec::new();
        let mut cur = dst;
        while cur != src {
            let (p, step_idx, forward) = prev[&cur];
            hops.push((step_idx, forward));
            cur = p;
        }
        hops.reverse();
        let mut acc: Option<u16> = None;
        for (step_idx, forward) in hops {
            let dir_step = if forward {
                step_idx
            } else {
                self.emit_eq_sym(dag, step_idx)?
            };
            acc = self.chain_eq(dag, acc, Some(dir_step));
        }
        acc
    }
    #[allow(clippy::too_many_arguments)]
    pub fn transport_binary_constraint<F>(
        &mut self,
        dag: &SymDag,
        c_step: u16,
        from_a: u16,
        to_a: u16,
        eq_from_to_a: Option<u16>,
        from_b: u16,
        to_b: u16,
        eq_from_to_b: Option<u16>,
        mk: F,
    ) -> Option<u16>
    where
        F: Fn(u16, u16) -> Constraint,
    {
        let mut cur_step = c_step;
        let mut cur_a = from_a;
        if cur_a != to_a {
            let eq_a = eq_from_to_a?;
            cur_step = self.try_emit(
                dag,
                mk(to_a, from_b),
                ProofRule::SubstConstraint {
                    c_idx: cur_step,
                    eq_idx: eq_a,
                },
            )?;
            cur_a = to_a;
        }
        if from_b != to_b {
            let eq_b = eq_from_to_b?;
            cur_step = self.try_emit(
                dag,
                mk(cur_a, to_b),
                ProofRule::SubstConstraint {
                    c_idx: cur_step,
                    eq_idx: eq_b,
                },
            )?;
        }
        Some(cur_step)
    }

    /// Prove `expr == target` when `expr` is a 2-phase or 3-phase `rep stos`/`rep movs` byte
    /// sum `((c1 + ((rem >> k) * (1 << k))) + tail)` (or degenerate 1/2-term zero arms) where
    /// `tail` is `rem & ((1 << k) - 1)` (possibly 32-bit masked / `PackBytes_low32`) and
    /// `c1 + rem == target`.
    fn try_prove_rep_split_eq(&mut self, dag: &mut SymDag, expr: u16, target: u16) -> Option<u16> {
        thread_local! {
            static IN_REP_SPLIT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
        }
        if IN_REP_SPLIT.with(|c| c.get()) {
            return None;
        }
        IN_REP_SPLIT.with(|c| c.set(true));
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                IN_REP_SPLIT.with(|c| c.set(false));
            }
        }
        let _guard = Reset;

        use uws_x86_ct::isa::model::ShiftOp;
        use uws_x86_ct::symbolic::domain::AbsBytePub;

        #[derive(Clone, Copy)]
        enum TailShape {
            DirectW64,
            DirectW32(u16),
            PackW32(u16),
        }

        fn unwrap_pack_low32(dag: &SymDag, n: u16) -> Option<u16> {
            match dag.nodes.get(n as usize).copied()? {
                SymNode::PackBytes {
                    b0:
                        AbsBytePub::SymByte {
                            node: n0,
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
                } if n0 == n1 && n1 == n2 && n2 == n3 => Some(n0),
                _ => None,
            }
        }

        fn parse_mid(dag: &SymDag, n: u16) -> Option<(u16, u64, u64)> {
            match dag.nodes.get(n as usize).copied()? {
                SymNode::MulLo {
                    w: Width::W64,
                    a: shr_n,
                    b: mul_c,
                    ..
                } => {
                    let ck = dag.const_of(mul_c)?;
                    if !ck.is_power_of_two() || !(2..=64).contains(&ck) {
                        return None;
                    }
                    let k = ck.trailing_zeros() as u64;
                    let SymNode::ShiftVal {
                        sh_op: ShiftOp::Shr,
                        w: Width::W64,
                        a: rem,
                        cnt,
                    } = dag.nodes.get(shr_n as usize).copied()?
                    else {
                        return None;
                    };
                    (dag.const_of(cnt) == Some(k)).then_some((rem, k, ck))
                }
                SymNode::ShiftVal {
                    sh_op: ShiftOp::Shl,
                    w: Width::W64,
                    a: shr_n,
                    cnt: cnt2,
                } => {
                    let k = dag.const_of(cnt2)?;
                    if !(1..=6).contains(&k) {
                        return None;
                    }
                    let SymNode::ShiftVal {
                        sh_op: ShiftOp::Shr,
                        w: Width::W64,
                        a: rem,
                        cnt: cnt1,
                    } = dag.nodes.get(shr_n as usize).copied()?
                    else {
                        return None;
                    };
                    (dag.const_of(cnt1) == Some(k)).then_some((rem, k, 1u64 << k))
                }
                SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64,
                    a: rem,
                    b: mask_n,
                    cf_in: AbsFlagPub::Const(false),
                } => {
                    let mv = dag.const_of(mask_n)?;
                    let mask_lo = !mv;
                    if !(1..=63).contains(&mask_lo) || !(mask_lo + 1).is_power_of_two() {
                        return None;
                    }
                    let ck = mask_lo + 1;
                    Some((rem, ck.trailing_zeros() as u64, ck))
                }
                _ => None,
            }
        }

        fn parse_tail(dag: &SymDag, n: u16) -> Option<(u16, u64, TailShape)> {
            match dag.nodes.get(n as usize).copied()? {
                SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64,
                    a: xt,
                    b: mt,
                    cf_in: AbsFlagPub::Const(false),
                } => {
                    let mask_lo = dag.const_of(mt)?;
                    if !(1..=63).contains(&mask_lo) || !(mask_lo + 1).is_power_of_two() {
                        return None;
                    }
                    Some((xt, mask_lo, TailShape::DirectW64))
                }
                SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W32,
                    a: xt,
                    b: mt,
                    cf_in: AbsFlagPub::Const(false),
                } => {
                    let mask_lo = dag.const_of(mt)?;
                    if !(1..=63).contains(&mask_lo) || !(mask_lo + 1).is_power_of_two() {
                        return None;
                    }
                    let rem = unwrap_pack_low32(dag, xt).unwrap_or(xt);
                    Some((rem, mask_lo, TailShape::DirectW32(n)))
                }
                SymNode::PackBytes { .. } => {
                    let and_w32 = unwrap_pack_low32(dag, n)?;
                    let SymNode::AluVal {
                        bin_op: AluOp::And,
                        w: Width::W32,
                        a: xt,
                        b: mt,
                        cf_in: AbsFlagPub::Const(false),
                    } = dag.nodes.get(and_w32 as usize).copied()?
                    else {
                        return None;
                    };
                    let mask_lo = dag.const_of(mt)?;
                    if !(1..=63).contains(&mask_lo) || !(mask_lo + 1).is_power_of_two() {
                        return None;
                    }
                    let rem = unwrap_pack_low32(dag, xt).unwrap_or(xt);
                    Some((rem, mask_lo, TailShape::PackW32(and_w32)))
                }
                _ => None,
            }
        }

        fn prove_tail_eq_and_lo(
            ctx: &mut ProofCtx,
            dag: &mut SymDag,
            tail_side: u16,
            and_lo: u16,
            tshape: TailShape,
        ) -> Option<u16> {
            match tshape {
                TailShape::DirectW64 => Some(ctx.emit_eq_refl(dag, and_lo)),
                TailShape::DirectW32(and_w32) => ctx.try_emit(
                    dag,
                    Constraint::Eq {
                        a: and_w32,
                        b: and_lo,
                    },
                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                ),
                TailShape::PackW32(and_w32) => {
                    let mask32_n = dag.const_u64(0xffff_ffff);
                    let wrap32 = dag.alu_val(Width::W64, AluOp::And, and_w32, mask32_n);
                    let wrap64 = dag.alu_val(Width::W64, AluOp::And, and_lo, mask32_n);
                    let e1 = ctx.try_emit(
                        dag,
                        Constraint::Eq {
                            a: tail_side,
                            b: wrap32,
                        },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    );
                    let e2 = ctx.try_emit(
                        dag,
                        Constraint::Eq {
                            a: and_w32,
                            b: and_lo,
                        },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    );
                    let r_m32 = ctx.emit_eq_refl(dag, mask32_n);
                    let e3 = e2.and_then(|s2| {
                        ctx.try_emit(
                            dag,
                            Constraint::Eq {
                                a: wrap32,
                                b: wrap64,
                            },
                            ProofRule::Congruence {
                                eq1: Some(s2),
                                eq2: Some(r_m32),
                                eq3: None,
                                feq: None,
                            },
                        )
                    });
                    let e4 = ctx.try_emit(
                        dag,
                        Constraint::Eq {
                            a: wrap64,
                            b: and_lo,
                        },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    );
                    let s13 = ctx.chain_eq(dag, e1, e3);
                    ctx.chain_eq(dag, s13, e4)
                }
            }
        }

        fn find_zero_eq_step(ctx: &mut ProofCtx, dag: &SymDag, node: u16, c0: u16) -> Option<u16> {
            if let Some(s) = ctx.find_step(&Constraint::Eq { a: node, b: c0 }) {
                return Some(s);
            }
            if let Some(rev) = ctx.find_step(&Constraint::Eq { a: c0, b: node }) {
                return ctx.emit_eq_sym(dag, rev);
            }
            None
        }

        fn prove_and_lo_zero(
            ctx: &mut ProofCtx,
            dag: &mut SymDag,
            rem: u16,
            mask_lo: u64,
            and_lo: u16,
        ) -> Option<u16> {
            let c0 = dag.const_u64(0);
            if let Some(s) = find_zero_eq_step(ctx, dag, and_lo, c0) {
                return Some(s);
            }
            let zero_cands: Vec<(u16, u16)> = ctx
                .steps
                .iter()
                .enumerate()
                .filter_map(|(si, st)| match st.out {
                    Constraint::Eq { a, b } if b == c0 => Some((a, si as u16)),
                    Constraint::Eq { a, b } if a == c0 => Some((b, si as u16)),
                    _ => None,
                })
                .collect();
            for (cand, si) in zero_cands {
                if let Some((r2, m2, ts2)) = parse_tail(dag, cand) {
                    if r2 == rem && m2 == mask_lo {
                        let eq_cand_0 = match ctx.steps[si as usize].out {
                            Constraint::Eq { b, .. } if b == c0 => Some(si),
                            _ => ctx.emit_eq_sym(dag, si),
                        }?;
                        let eq_cand_and = prove_tail_eq_and_lo(ctx, dag, cand, and_lo, ts2)?;
                        let eq_and_cand = ctx.emit_eq_sym(dag, eq_cand_and)?;
                        if let Some(tot) = ctx.chain_eq(dag, Some(eq_and_cand), Some(eq_cand_0)) {
                            return Some(tot);
                        }
                    }
                }
            }
            None
        }

        fn prove_and_hi_zero(
            ctx: &mut ProofCtx,
            dag: &mut SymDag,
            rem: u16,
            k: u64,
            and_hi: u16,
        ) -> Option<u16> {
            let c0 = dag.const_u64(0);
            if let Some(s) = find_zero_eq_step(ctx, dag, and_hi, c0) {
                return Some(s);
            }
            let zero_cands: Vec<(u16, u16)> = ctx
                .steps
                .iter()
                .enumerate()
                .filter_map(|(si, st)| match st.out {
                    Constraint::Eq { a, b } if b == c0 => Some((a, si as u16)),
                    Constraint::Eq { a, b } if a == c0 => Some((b, si as u16)),
                    _ => None,
                })
                .collect();
            for (cand, si) in zero_cands {
                if let Some(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shr,
                    w: Width::W64,
                    a: r2,
                    cnt,
                }) = dag.nodes.get(cand as usize).copied()
                {
                    if r2 == rem && dag.const_of(cnt) == Some(k) {
                        let e_shr_0 = match ctx.steps[si as usize].out {
                            Constraint::Eq { b, .. } if b == c0 => Some(si),
                            _ => ctx.emit_eq_sym(dag, si),
                        }?;
                        let ck_n = dag.const_u64(1u64 << k);
                        let mul_n = dag.mul_lo(Width::W64, false, cand, ck_n);
                        let mul_0 = dag.mul_lo(Width::W64, false, c0, ck_n);
                        let r_ck = ctx.emit_eq_refl(dag, ck_n);
                        let eq_mul_m0 = ctx.try_emit(
                            dag,
                            Constraint::Eq { a: mul_n, b: mul_0 },
                            ProofRule::Congruence {
                                eq1: Some(e_shr_0),
                                eq2: Some(r_ck),
                                eq3: None,
                                feq: None,
                            },
                        )?;
                        let eq_m0_0 = ctx.try_emit(
                            dag,
                            Constraint::Eq { a: mul_0, b: c0 },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        )?;
                        let eq_mul_0 = ctx.chain_eq(dag, Some(eq_mul_m0), Some(eq_m0_0))?;
                        let eq_mul_hi = ctx.try_emit(
                            dag,
                            Constraint::Eq {
                                a: mul_n,
                                b: and_hi,
                            },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        )?;
                        let eq_hi_mul = ctx.emit_eq_sym(dag, eq_mul_hi)?;
                        if let Some(tot) = ctx.chain_eq(dag, Some(eq_hi_mul), Some(eq_mul_0)) {
                            return Some(tot);
                        }
                    }
                } else if let Some((r2, k2, _)) = parse_mid(dag, cand) {
                    if r2 == rem && k2 == k {
                        let e_mid_0 = match ctx.steps[si as usize].out {
                            Constraint::Eq { b, .. } if b == c0 => Some(si),
                            _ => ctx.emit_eq_sym(dag, si),
                        }?;
                        let eq_mid_hi = ctx.try_emit(
                            dag,
                            Constraint::Eq { a: cand, b: and_hi },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        )?;
                        let eq_hi_mid = ctx.emit_eq_sym(dag, eq_mid_hi)?;
                        if let Some(tot) = ctx.chain_eq(dag, Some(eq_hi_mid), Some(e_mid_0)) {
                            return Some(tot);
                        }
                    }
                }
            }
            if (1..=6).contains(&k) {
                let s0 = ctx.steps.len();
                let n0 = dag.nodes.len();
                let cnt_n = dag.const_u64(k);
                let shr_n = dag.intern(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shr,
                    w: Width::W64,
                    a: rem,
                    cnt: cnt_n,
                });
                if let Some(e_shr_0) = ctx.try_prove_shr_eq_zero(dag, shr_n, c0) {
                    let ck_n = dag.const_u64(1u64 << k);
                    let mul_n = dag.mul_lo(Width::W64, false, shr_n, ck_n);
                    let mul_0 = dag.mul_lo(Width::W64, false, c0, ck_n);
                    let r_ck = ctx.emit_eq_refl(dag, ck_n);
                    if let (Some(eq_mul_m0), Some(eq_m0_0), Some(eq_mul_hi)) = (
                        ctx.try_emit(
                            dag,
                            Constraint::Eq { a: mul_n, b: mul_0 },
                            ProofRule::Congruence {
                                eq1: Some(e_shr_0),
                                eq2: Some(r_ck),
                                eq3: None,
                                feq: None,
                            },
                        ),
                        ctx.try_emit(
                            dag,
                            Constraint::Eq { a: mul_0, b: c0 },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ),
                        ctx.try_emit(
                            dag,
                            Constraint::Eq {
                                a: mul_n,
                                b: and_hi,
                            },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        ),
                    ) {
                        if let (Some(eq_mul_0), Some(eq_hi_mul)) = (
                            ctx.chain_eq(dag, Some(eq_mul_m0), Some(eq_m0_0)),
                            ctx.emit_eq_sym(dag, eq_mul_hi),
                        ) {
                            if let Some(tot) = ctx.chain_eq(dag, Some(eq_hi_mul), Some(eq_mul_0)) {
                                return Some(tot);
                            }
                        }
                    }
                }
                ctx.rollback_to(dag, s0, n0);
            }
            None
        }

        // Helper to finish `c1_opt + rem_expr == target` given `eq_rem_expr_rem: Eq(rem_expr, rem)`.
        #[allow(clippy::too_many_arguments)]
        fn finish_c1_rem(
            ctx: &mut ProofCtx,
            dag: &mut SymDag,
            expr: u16,
            target: u16,
            c1_opt: Option<u16>,
            rem_expr: u16,
            rem: u16,
            eq_re_rem: u16,
        ) -> Option<u16> {
            if let Some(c1) = c1_opt {
                let add_c1_re = dag.alu_val(Width::W64, AluOp::Add, c1, rem_expr);
                let eq_expr_c1_re = if expr == add_c1_re {
                    Some(ctx.emit_eq_refl(dag, expr))
                } else {
                    let (na, e_a) = ctx.normalize_node(dag, expr);
                    let (nb, e_b) = ctx.normalize_node(dag, add_c1_re);
                    if na == nb {
                        let e_b_sym = e_b.and_then(|s| ctx.emit_eq_sym(dag, s));
                        if e_b.is_some() && e_b_sym.is_none() {
                            None
                        } else {
                            ctx.chain_eq(dag, e_a, e_b_sym)
                                .or_else(|| Some(ctx.emit_eq_refl(dag, expr)))
                        }
                    } else {
                        ctx.try_emit(
                            dag,
                            Constraint::Eq {
                                a: expr,
                                b: add_c1_re,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        )
                    }
                }?;
                let add_c1_rem = dag.alu_val(Width::W64, AluOp::Add, c1, rem);
                let r_c1 = ctx.emit_eq_refl(dag, c1);
                let eq_cong_c1 = ctx.try_emit(
                    dag,
                    Constraint::Eq {
                        a: add_c1_re,
                        b: add_c1_rem,
                    },
                    ProofRule::Congruence {
                        eq1: Some(r_c1),
                        eq2: Some(eq_re_rem),
                        eq3: None,
                        feq: None,
                    },
                )?;
                let eq_expr_c1_rem = ctx.chain_eq(dag, Some(eq_expr_c1_re), Some(eq_cong_c1))?;
                let eq_c1_rem_target = ctx.prove_eq(dag, add_c1_rem, target)?;
                ctx.chain_eq(dag, Some(eq_expr_c1_rem), Some(eq_c1_rem_target))
            } else {
                let eq_expr_rem = if expr == rem_expr {
                    eq_re_rem
                } else {
                    let eq_comm = ctx.try_emit(
                        dag,
                        Constraint::Eq {
                            a: expr,
                            b: rem_expr,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    )?;
                    ctx.chain_eq(dag, Some(eq_comm), Some(eq_re_rem))?
                };
                let eq_rem_target = ctx.prove_eq(dag, rem, target)?;
                ctx.chain_eq(dag, Some(eq_expr_rem), Some(eq_rem_target))
            }
        }

        // Case 1: 2-phase or 3-phase `expr = Add(ea, eb)` containing both `mid` and `tail`.
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: ea,
            b: eb,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(expr as usize).copied()
        {
            for &(prefix_side, tail_side) in &[(ea, eb), (eb, ea)] {
                let mut prefix_cands: [(Option<u16>, u16); 3] = [(None, 0); 3];
                let mut n_p = 0usize;
                if let Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: pa,
                    b: pb,
                    cf_in: AbsFlagPub::Const(false),
                }) = dag.nodes.get(prefix_side as usize).copied()
                {
                    prefix_cands[n_p] = (Some(pa), pb);
                    n_p += 1;
                    prefix_cands[n_p] = (Some(pb), pa);
                    n_p += 1;
                }
                prefix_cands[n_p] = (None, prefix_side);
                n_p += 1;

                for &(c1_opt, mid_node) in &prefix_cands[..n_p] {
                    let Some((rem, _k, ck)) = parse_mid(dag, mid_node) else {
                        continue;
                    };
                    let mask_lo = ck - 1;
                    let tshape = match parse_tail(dag, tail_side) {
                        Some((r2, m2, ts)) if r2 == rem && m2 == mask_lo => ts,
                        _ => continue,
                    };

                    let hi_mask_n = dag.const_u64(!mask_lo);
                    let lo_mask_n = dag.const_u64(mask_lo);
                    let and_hi = dag.alu_val(Width::W64, AluOp::And, rem, hi_mask_n);
                    let and_lo = dag.alu_val(Width::W64, AluOp::And, rem, lo_mask_n);

                    let Some(eq_mid) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: mid_node,
                            b: and_hi,
                        },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    ) else {
                        continue;
                    };
                    let Some(eq_tail) = prove_tail_eq_and_lo(self, dag, tail_side, and_lo, tshape)
                    else {
                        continue;
                    };
                    let mid_tail = dag.alu_val(Width::W64, AluOp::Add, mid_node, tail_side);
                    let split_sum = dag.alu_val(Width::W64, AluOp::Add, and_hi, and_lo);
                    let Some(eq_mt_split) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: mid_tail,
                            b: split_sum,
                        },
                        ProofRule::Congruence {
                            eq1: Some(eq_mid),
                            eq2: Some(eq_tail),
                            eq3: None,
                            feq: None,
                        },
                    ) else {
                        continue;
                    };
                    let Some(eq_split_rem) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: split_sum,
                            b: rem,
                        },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    ) else {
                        continue;
                    };
                    let Some(eq_mt_rem) = self.chain_eq(dag, Some(eq_mt_split), Some(eq_split_rem))
                    else {
                        continue;
                    };
                    if let Some(tot) =
                        finish_c1_rem(self, dag, expr, target, c1_opt, mid_tail, rem, eq_mt_rem)
                    {
                        return Some(tot);
                    }
                }
            }
        }

        // Case 2: Degenerate 1/2-term (`c1? + mid` with `tail == 0`, or `c1? + tail` with `mid == 0`).
        let mut deg_cands: [(Option<u16>, u16); 3] = [(None, expr); 3];
        let mut n_d = 1usize;
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: ea,
            b: eb,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(expr as usize).copied()
        {
            deg_cands[1] = (Some(ea), eb);
            deg_cands[2] = (Some(eb), ea);
            n_d = 3;
        }
        let c0 = dag.const_u64(0);
        for &(c1_opt, term_node) in &deg_cands[..n_d] {
            if let Some((rem, _k, ck)) = parse_mid(dag, term_node) {
                let mask_lo = ck - 1;
                let hi_mask_n = dag.const_u64(!mask_lo);
                let lo_mask_n = dag.const_u64(mask_lo);
                let and_hi = dag.alu_val(Width::W64, AluOp::And, rem, hi_mask_n);
                let and_lo = dag.alu_val(Width::W64, AluOp::And, rem, lo_mask_n);
                let eq_mh_opt = if term_node == and_hi {
                    Some(self.emit_eq_refl(dag, and_hi))
                } else {
                    self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: term_node,
                            b: and_hi,
                        },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    )
                };
                let eq_l0_opt = prove_and_lo_zero(self, dag, rem, mask_lo, and_lo);
                if let (Some(eq_mid_hi), Some(eq_lo_0)) = (eq_mh_opt, eq_l0_opt) {
                    let split_sum = dag.alu_val(Width::W64, AluOp::Add, and_hi, and_lo);
                    let sum_0 = dag.alu_val(Width::W64, AluOp::Add, and_hi, c0);
                    let r_hi = self.emit_eq_refl(dag, and_hi);
                    if let (Some(e_s_s0), Some(e_s0_hi), Some(e_split_rem)) = (
                        self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: split_sum,
                                b: sum_0,
                            },
                            ProofRule::Congruence {
                                eq1: Some(r_hi),
                                eq2: Some(eq_lo_0),
                                eq3: None,
                                feq: None,
                            },
                        ),
                        self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: sum_0,
                                b: and_hi,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        ),
                        self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: split_sum,
                                b: rem,
                            },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        ),
                    ) {
                        if let Some(e_split_hi) = self.chain_eq(dag, Some(e_s_s0), Some(e_s0_hi)) {
                            if let Some(e_hi_split) = self.emit_eq_sym(dag, e_split_hi) {
                                let e_mid_split =
                                    self.chain_eq(dag, Some(eq_mid_hi), Some(e_hi_split));
                                if let Some(eq_term_rem) =
                                    self.chain_eq(dag, e_mid_split, Some(e_split_rem))
                                {
                                    if let Some(tot) = finish_c1_rem(
                                        self,
                                        dag,
                                        expr,
                                        target,
                                        c1_opt,
                                        term_node,
                                        rem,
                                        eq_term_rem,
                                    ) {
                                        return Some(tot);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Some((rem, mask_lo, tshape)) = parse_tail(dag, term_node) {
                let k = (mask_lo + 1).trailing_zeros() as u64;
                let hi_mask_n = dag.const_u64(!mask_lo);
                let lo_mask_n = dag.const_u64(mask_lo);
                let and_hi = dag.alu_val(Width::W64, AluOp::And, rem, hi_mask_n);
                let and_lo = dag.alu_val(Width::W64, AluOp::And, rem, lo_mask_n);
                if let (Some(eq_tail_lo), Some(eq_hi_0)) = (
                    prove_tail_eq_and_lo(self, dag, term_node, and_lo, tshape),
                    prove_and_hi_zero(self, dag, rem, k, and_hi),
                ) {
                    let split_sum = dag.alu_val(Width::W64, AluOp::Add, and_hi, and_lo);
                    let sum_0 = dag.alu_val(Width::W64, AluOp::Add, c0, and_lo);
                    let r_lo = self.emit_eq_refl(dag, and_lo);
                    if let (Some(e_s_s0), Some(e_s0_lo), Some(e_split_rem)) = (
                        self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: split_sum,
                                b: sum_0,
                            },
                            ProofRule::Congruence {
                                eq1: Some(eq_hi_0),
                                eq2: Some(r_lo),
                                eq3: None,
                                feq: None,
                            },
                        ),
                        self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: sum_0,
                                b: and_lo,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        ),
                        self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: split_sum,
                                b: rem,
                            },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        ),
                    ) {
                        if let Some(e_split_lo) = self.chain_eq(dag, Some(e_s_s0), Some(e_s0_lo)) {
                            if let Some(e_lo_split) = self.emit_eq_sym(dag, e_split_lo) {
                                let e_tail_split =
                                    self.chain_eq(dag, Some(eq_tail_lo), Some(e_lo_split));
                                if let Some(eq_term_rem) =
                                    self.chain_eq(dag, e_tail_split, Some(e_split_rem))
                                {
                                    if let Some(tot) = finish_c1_rem(
                                        self,
                                        dag,
                                        expr,
                                        target,
                                        c1_opt,
                                        term_node,
                                        rem,
                                        eq_term_rem,
                                    ) {
                                        return Some(tot);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Case 3: Both Phase 2 (`mid == 0`) and Phase 3 (`tail == 0`) took zero-iteration arms,
        // so `expr` is `c1` (with `rem = Sub(target, expr)`) or `0` (with `rem` provably `== target`).
        let mut zero_shr_cands: Vec<(u16, u64)> = self
            .steps
            .iter()
            .filter_map(|st| {
                let cand = match st.out {
                    Constraint::Eq { a, b } if b == c0 => a,
                    Constraint::Eq { a, b } if a == c0 => b,
                    _ => return None,
                };
                match dag.nodes.get(cand as usize).copied()? {
                    SymNode::ShiftVal {
                        sh_op: ShiftOp::Shr,
                        w: Width::W64,
                        a: rem,
                        cnt,
                    } => {
                        let k = dag.const_of(cnt)?;
                        (1..=6).contains(&k).then_some((rem, k))
                    }
                    _ => {
                        let (rem, mask_lo, _) = parse_tail(dag, cand)?;
                        let k = (mask_lo + 1).trailing_zeros() as u64;
                        (1..=6).contains(&k).then_some((rem, k))
                    }
                }
            })
            .collect();
        zero_shr_cands.sort_unstable();
        zero_shr_cands.dedup();
        for (rem, k) in zero_shr_cands {
            let rem_matches = expr == c0
                || matches!(
                    dag.nodes.get(rem as usize).copied(),
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: rt,
                        b: rc,
                        cf_in: AbsFlagPub::Const(false),
                    }) if rt == target && rc == expr
                );
            if !rem_matches {
                continue;
            }
            let mask_lo = (1u64 << k) - 1;
            let hi_mask_n = dag.const_u64(!mask_lo);
            let lo_mask_n = dag.const_u64(mask_lo);
            let and_hi = dag.alu_val(Width::W64, AluOp::And, rem, hi_mask_n);
            let and_lo = dag.alu_val(Width::W64, AluOp::And, rem, lo_mask_n);
            if let (Some(eq_hi_0), Some(eq_lo_0)) = (
                prove_and_hi_zero(self, dag, rem, k, and_hi),
                prove_and_lo_zero(self, dag, rem, mask_lo, and_lo),
            ) {
                let split_sum = dag.alu_val(Width::W64, AluOp::Add, and_hi, and_lo);
                let add_00 = dag.alu_val(Width::W64, AluOp::Add, c0, c0);
                if let (Some(e_s_00), Some(e_00_0), Some(e_s_rem)) = (
                    self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: split_sum,
                            b: add_00,
                        },
                        ProofRule::Congruence {
                            eq1: Some(eq_hi_0),
                            eq2: Some(eq_lo_0),
                            eq3: None,
                            feq: None,
                        },
                    ),
                    self.try_emit(
                        dag,
                        Constraint::Eq { a: add_00, b: c0 },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ),
                    self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: split_sum,
                            b: rem,
                        },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    ),
                ) {
                    if let (Some(e_s_0), Some(e_rem_s)) = (
                        self.chain_eq(dag, Some(e_s_00), Some(e_00_0)),
                        self.emit_eq_sym(dag, e_s_rem),
                    ) {
                        if expr == c0 {
                            if let Some(eq_rem_t) = self.prove_eq(dag, rem, target) {
                                if let Some(eq_rem_0) =
                                    self.chain_eq(dag, Some(e_rem_s), Some(e_s_0))
                                {
                                    if let Some(eq_0_rem) = self.emit_eq_sym(dag, eq_rem_0) {
                                        if let Some(tot) =
                                            self.chain_eq(dag, Some(eq_0_rem), Some(eq_rem_t))
                                        {
                                            return Some(tot);
                                        }
                                    }
                                }
                            }
                        } else if let Some(eq_rem_0) =
                            self.chain_eq(dag, Some(e_rem_s), Some(e_s_0))
                        {
                            {
                                let add_c_r = dag.alu_val(Width::W64, AluOp::Add, expr, rem);
                                let add_c_0 = dag.alu_val(Width::W64, AluOp::Add, expr, c0);
                                let r_c = self.emit_eq_refl(dag, expr);
                                if let (Some(e_cr_c0), Some(e_c0_c), Some(e_cr_t)) = (
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: add_c_r,
                                            b: add_c_0,
                                        },
                                        ProofRule::Congruence {
                                            eq1: Some(r_c),
                                            eq2: Some(eq_rem_0),
                                            eq3: None,
                                            feq: None,
                                        },
                                    ),
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: add_c_0,
                                            b: expr,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ),
                                    self.prove_eq(dag, add_c_r, target),
                                ) {
                                    if let Some(e_cr_c) =
                                        self.chain_eq(dag, Some(e_cr_c0), Some(e_c0_c))
                                    {
                                        if let Some(e_c_cr) = self.emit_eq_sym(dag, e_cr_c) {
                                            if let Some(tot) =
                                                self.chain_eq(dag, Some(e_c_cr), Some(e_cr_t))
                                            {
                                                return Some(tot);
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
        None
    }
}
