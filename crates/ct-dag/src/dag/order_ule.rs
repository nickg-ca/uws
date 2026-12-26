//! Unsigned less-or-equal (`Ule`) proof search.

use super::{ProofCtx, SymDag, prof};
use std::ops::ControlFlow;
use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub fn prove_ule(&mut self, dag: &mut SymDag, a: u16, b: u16) -> Option<u16> {
        let _g = prof::Guard::new(&prof::ULE_NS, &prof::ULE_CNT);
        self.prove_ule_depth(dag, a, b, 3)
    }
    pub fn prove_ule_depth(&mut self, dag: &mut SymDag, a: u16, b: u16, depth: u8) -> Option<u16> {
        if let Some(s) = self.find_step(&Constraint::Ule { a, b }) {
            return Some(s);
        }
        if self.steps.len() >= 15_500 {
            return None;
        }
        let key = (1u8, a, b);
        let d = depth;
        if let Some(&(ep, fd)) = self.fail_cache.get(&key) {
            if ep == self.fail_epoch() && d <= fd {
                return None;
            }
        }
        if self.active_goals.contains(&key) {
            return None;
        }
        self.active_goals.push(key);
        let t0 = std::time::Instant::now();
        let n0 = dag.nodes.len();
        let s0 = self.steps.len();
        let res = self.prove_ule_depth_inner(dag, a, b, depth);
        if t0.elapsed().as_millis() >= 200 && std::env::var("M1_FILTER").is_ok() {
            eprintln!(
                "[SLOW ULE] a={a}({:?}) b={b}({:?}) d={depth} res={} ms={} dn={} ds={}",
                dag.nodes.get(a as usize),
                dag.nodes.get(b as usize),
                res.is_some(),
                t0.elapsed().as_millis(),
                dag.nodes.len().saturating_sub(n0),
                self.steps.len().saturating_sub(s0)
            );
        }
        self.active_goals.pop();
        if res.is_none() {
            if (self.active_goals.is_empty()
                || self.steps.len() > s0 + 64
                || dag.nodes.len() > n0 + 64)
                && (self.steps.len() > s0 || dag.nodes.len() > n0)
            {
                self.rollback_to(dag, s0, n0);
            }
            self.fail_cache.insert(key, (self.fail_epoch(), d));
        }
        res
    }
    fn prove_ule_depth_inner(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        thread_local! {
            static ULE_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        let d = ULE_DEPTH.with(|c| {
            let v = c.get();
            c.set(v + 1);
            v
        });
        if d > 64 {
            ULE_DEPTH.with(|c| c.set(0));
            panic!(
                "prove_ule_depth recursion depth > 64:\n{}",
                std::backtrace::Backtrace::force_capture()
            );
        }
        struct ResetUle;
        impl Drop for ResetUle {
            fn drop(&mut self) {
                ULE_DEPTH.with(|c| c.set(c.get().saturating_sub(1)));
            }
        }
        let _guard = ResetUle;

        let target = Constraint::Ule { a, b };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        let ca_opt = dag.const_of(a);
        let cb_opt = dag.const_of(b);
        if a == b || ca_opt == Some(0) {
            if let Some(s) =
                self.try_emit(dag, target, ProofRule::OrderBasic { p1: None, p2: None })
            {
                return Some(s);
            }
        }
        if let (Some(ca), Some(cb)) = (ca_opt, cb_opt) {
            if ca > cb {
                return None;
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
        }
        // Fast impossibility check: if `b == Const(cb)` and `a == x + d` (`1 <= d < 2^32`, `cb < d`)
        // and `x` is bounded so `x + d` cannot wrap around 2^64, then `a <= cb` is impossible.
        if let Some(cb) = cb_opt {
            let (ax, ad) = dag.as_base_plus_disp(a);
            if ad > 0 && ad < (1u64 << 32) && cb < ad {
                if self
                    .tight_const_max_of(dag, ax)
                    .is_some_and(|mx| mx <= u64::MAX - ad)
                {
                    return None;
                }
            }
        }
        if cb_opt.is_some()
            || matches!(
                dag.nodes.get(a as usize),
                Some(
                    SymNode::AluVal {
                        bin_op: AluOp::And,
                        ..
                    } | SymNode::Ite { .. }
                        | SymNode::AddrVal { .. }
                        | SymNode::MulLo { .. }
                )
            )
        {
            if let Some(s) = self.try_emit(
                dag,
                target,
                ProofRule::BitwiseShiftMul { p1: None, p2: None },
            ) {
                return Some(s);
            }
        }
        // Commutative `Add(x, y) == Add(y, x)` and `AddrVal(x, y, scale=1, disp=0) == Add(x, y)` lookup.
        match dag.nodes.get(a as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: x,
                b: y,
                cf_in: AbsFlagPub::Const(false),
            }) if x != y => {
                if let Some(swapped) = dag.find(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: y,
                    b: x,
                    cf_in: AbsFlagPub::Const(false),
                }) {
                    if let Some(u_sw) = self.find_step(&Constraint::Ule { a: swapped, b }) {
                        if let Some(eq_sw) = self.try_emit(
                            dag,
                            Constraint::Eq { a: swapped, b: a },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::SubstConstraint {
                                    c_idx: u_sw,
                                    eq_idx: eq_sw,
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
            Some(SymNode::AddrVal {
                base: Some(x),
                index: Some(y),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            }) => {
                for (p, q) in [(x, y), (y, x)] {
                    if let Some(add_n) = dag.find(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: p,
                        b: q,
                        cf_in: AbsFlagPub::Const(false),
                    }) {
                        let u_add_opt =
                            self.find_step(&Constraint::Ule { a: add_n, b })
                                .or_else(|| {
                                    let cb_val = dag.const_of(b)?;
                                    let cands: Vec<u16> =
                                        self.ule_by_lhs.get(&add_n).cloned().unwrap_or_default();
                                    for si in cands {
                                        if let Constraint::Ule { a: ax, b: mid } =
                                            self.steps[si as usize].out
                                        {
                                            if ax == add_n
                                                && dag.const_of(mid).is_some_and(|cm| cm <= cb_val)
                                            {
                                                if let Some(s_c) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a: mid, b },
                                                    ProofRule::EvalConst {
                                                        eq1: None,
                                                        eq2: None,
                                                        eq3: None,
                                                    },
                                                ) {
                                                    if let Some(res) = self.try_emit(
                                                        dag,
                                                        Constraint::Ule { a: add_n, b },
                                                        ProofRule::OrderBasic {
                                                            p1: Some(si),
                                                            p2: Some(s_c),
                                                        },
                                                    ) {
                                                        return Some(res);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    None
                                });
                        if let Some(u_add) = u_add_opt {
                            let eq_opt = self
                                .try_emit(
                                    dag,
                                    Constraint::Eq { a, b: add_n },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|s| self.emit_eq_sym(dag, s))
                                .or_else(|| {
                                    let direct = dag.alu_val(Width::W64, AluOp::Add, x, y);
                                    let e1 = self.try_emit(
                                        dag,
                                        Constraint::Eq { a, b: direct },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )?;
                                    let e2 = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: direct,
                                            b: add_n,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )?;
                                    let e12 = self.try_emit(
                                        dag,
                                        Constraint::Eq { a, b: add_n },
                                        ProofRule::EqTrans { idx1: e1, idx2: e2 },
                                    )?;
                                    self.emit_eq_sym(dag, e12)
                                });
                            if let Some(eq_s) = eq_opt {
                                if let Some(s) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::SubstConstraint {
                                        c_idx: u_add,
                                        eq_idx: eq_s,
                                    },
                                ) {
                                    return Some(s);
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        if let Some(ult_s) = self.find_step(&Constraint::Ult { a, b }) {
            if let Some(s) = self.try_emit(
                dag,
                target,
                ProofRule::OrderBasic {
                    p1: Some(ult_s),
                    p2: None,
                },
            ) {
                return Some(s);
            }
        }
        // Rewrite `Sub(Const(c), AddrVal(Some(x), None, _, d))` -> `Sub(Const(c - d), x)`,
        // `Xor(x, 2^k - 1)` -> `Sub(2^k - 1, x)`, or `And(W32, x, 0xffff_fffc)` -> `And(W64, x, !3)`!
        if depth > 0 {
            let sa = self
                .prove_sub_const_addr_eq(dag, a)
                .or_else(|| self.prove_xor_mask_sub_eq(dag, a, depth - 1))
                .or_else(|| self.prove_and_w32_to_w64_eq(dag, a, depth - 1));
            let sb = self
                .prove_sub_const_addr_eq(dag, b)
                .or_else(|| self.prove_xor_mask_sub_eq(dag, b, depth - 1))
                .or_else(|| self.prove_and_w32_to_w64_eq(dag, b, depth - 1));
            if sa.is_some() || sb.is_some() {
                let a2 = sa.map_or(a, |(n, _)| n);
                let b2 = sb.map_or(b, |(n, _)| n);
                if let Some(mut cur_s) = self.prove_ule_depth(dag, a2, b2, depth - 1) {
                    if let Some((_, eq_a)) = sa {
                        if let Some(eq_a_sym) = self.emit_eq_sym(dag, eq_a) {
                            if let Some(s2) = self.try_emit(
                                dag,
                                Constraint::Ule { a, b: b2 },
                                ProofRule::SubstConstraint {
                                    c_idx: cur_s,
                                    eq_idx: eq_a_sym,
                                },
                            ) {
                                cur_s = s2;
                            }
                        }
                    }
                    if let Some((_, eq_b)) = sb {
                        if let Some(eq_b_sym) = self.emit_eq_sym(dag, eq_b) {
                            if let Some(s3) = self.try_emit(
                                dag,
                                target,
                                ProofRule::SubstConstraint {
                                    c_idx: cur_s,
                                    eq_idx: eq_b_sym,
                                },
                            ) {
                                return Some(s3);
                            }
                        }
                    } else if self.steps[cur_s as usize].out == target {
                        return Some(cur_s);
                    }
                }
            }
        }
        if let Some(cb_val) = dag.const_of(b) {
            let ult_a_cands: Vec<u16> = self.ult_by_lhs.get(&a).cloned().unwrap_or_default();
            for idx in ult_a_cands {
                if let Constraint::Ult { a: ux, b: ub } = self.steps[idx as usize].out {
                    if ux == a {
                        if let Some(cub) = dag.const_of(ub) {
                            if cub >= 1 && cub - 1 <= cb_val {
                                let const_1 = dag.const_u64(1);
                                let sub_pred = dag.alu_val(Width::W64, AluOp::Sub, ub, const_1);
                                if let Some(s_sub) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b: sub_pred },
                                    ProofRule::SuccPredOrder {
                                        p_idx: idx,
                                        const_node: const_1,
                                    },
                                ) {
                                    let pred_n = dag.const_u64(cub - 1);
                                    if let Some(eq_p) = self.prove_eq(dag, sub_pred, pred_n) {
                                        if let Some(u_pred) = self.try_emit(
                                            dag,
                                            Constraint::Ule { a, b: pred_n },
                                            ProofRule::SubstConstraint {
                                                c_idx: s_sub,
                                                eq_idx: eq_p,
                                            },
                                        ) {
                                            if pred_n == b {
                                                return Some(u_pred);
                                            }
                                            if let Some(u_pb) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a: pred_n, b },
                                                ProofRule::EvalConst {
                                                    eq1: None,
                                                    eq2: None,
                                                    eq3: None,
                                                },
                                            ) {
                                                if let Some(res) = self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::OrderBasic {
                                                        p1: Some(u_pred),
                                                        p2: Some(u_pb),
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
        if dag.const_of(b).is_some() {
            if let Some(s) = self.prove_ule_for_norm(dag, a, b) {
                return Some(s);
            }
        }
        // Zero-recursion 1-hop constant upper bound:
        // `Ule(a, mid)` with either `mid == Const(cm <= cb)` or `Ule(mid, Const(cub <= cb))` ==> `Ule(a, b)`.
        if let Some(cb_val) = dag.const_of(b) {
            let s1s: Vec<u16> = self.ule_by_lhs.get(&a).cloned().unwrap_or_default();
            for s1 in s1s {
                let Constraint::Ule { a: ax, b: mid } = self.steps[s1 as usize].out else {
                    continue;
                };
                if ax != a {
                    continue;
                }
                if let Some(cm) = dag.const_of(mid) {
                    if cm <= cb_val {
                        if let Some(s_c) = self.try_emit(
                            dag,
                            Constraint::Ule { a: mid, b },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ) {
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(s1),
                                    p2: Some(s_c),
                                },
                            ) {
                                return Some(res);
                            }
                        }
                    }
                } else {
                    let s2s: Vec<u16> = self.ule_by_lhs.get(&mid).cloned().unwrap_or_default();
                    for s2 in s2s {
                        let Constraint::Ule { a: mx, b: ub } = self.steps[s2 as usize].out else {
                            continue;
                        };
                        if mx != mid {
                            continue;
                        }
                        let Some(cub) = dag.const_of(ub) else {
                            continue;
                        };
                        if cub <= cb_val {
                            if let Some(u_a_ub) = self.try_emit(
                                dag,
                                Constraint::Ule { a, b: ub },
                                ProofRule::OrderBasic {
                                    p1: Some(s1),
                                    p2: Some(s2),
                                },
                            ) {
                                if ub == b {
                                    return Some(u_a_ub);
                                }
                                if let Some(s_c) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: ub, b },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                ) {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::OrderBasic {
                                            p1: Some(u_a_ub),
                                            p2: Some(s_c),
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
        let eq_opt = if depth > 0 {
            self.prove_eq(dag, a, b)
        } else {
            self.find_step(&Constraint::Eq { a, b }).or_else(|| {
                let rev = self.find_step(&Constraint::Eq { a: b, b: a })?;
                self.emit_eq_sym(dag, rev)
            })
        };
        if let Some(eq_s) = eq_opt {
            if let Some(s) = self.try_emit(
                dag,
                target,
                ProofRule::OrderBasic {
                    p1: Some(eq_s),
                    p2: None,
                },
            ) {
                return Some(s);
            }
        }

        let (ca, eq_a) = self.normalize_node(dag, a);
        let (cb, eq_b) = self.normalize_node(dag, b);
        if let (Some(va), Some(vb)) = (dag.const_of(ca), dag.const_of(cb)) {
            if va > vb {
                return None;
            }
        }
        if ca != a || cb != b {
            if let Some(s_canon) = self.prove_ule_depth(dag, ca, cb, depth) {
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
                    |x, y| Constraint::Ule { a: x, b: y },
                ) {
                    return Some(res);
                }
            }
        }

        if let Some(ca_val) = dag.const_of(a) {
            let ule_b_cands: Vec<u16> = self.ule_by_rhs.get(&b).cloned().unwrap_or_default();
            for idx in ule_b_cands {
                if let Constraint::Ule { a: mid, b: yb } = self.steps[idx as usize].out {
                    if yb == b {
                        if let Some(cmid) = dag.const_of(mid) {
                            if ca_val <= cmid {
                                if let Some(s1) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b: mid },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                ) {
                                    if let Some(s) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::OrderBasic {
                                            p1: Some(s1),
                                            p2: Some(idx),
                                        },
                                    ) {
                                        return Some(s);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Structural `DivQuot` monotonicity (`DivQuot(x, cd) <= DivQuot(y, cd)` from `x <= y`):
        // strictly reduces DAG node indices (`x < a && y < b`), so safe even when `depth == 0`.
        if let (
            Some(SymNode::DivQuot {
                signed: false,
                w: Width::W64,
                lo: x,
                hi: z1,
                div: d1,
            }),
            Some(SymNode::DivQuot {
                signed: false,
                w: Width::W64,
                lo: y,
                hi: z2,
                div: d2,
            }),
        ) = (
            dag.nodes.get(a as usize).copied(),
            dag.nodes.get(b as usize).copied(),
        ) {
            if dag.const_of(z1) == Some(0) && dag.const_of(z2) == Some(0) && x < a && y < b {
                if let (Some(cd1), Some(cd2)) = (dag.const_of(d1), dag.const_of(d2)) {
                    if cd1 > 0 && cd1 == cd2 {
                        if let Some(u_xy) = self.prove_ule_depth(dag, x, y, 2) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::BitwiseShiftMul {
                                    p1: Some(u_xy),
                                    p2: None,
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
        }

        if let Some(s) = self.prove_ule_graph_bfs(dag, a, b) {
            return Some(s);
        }

        // O(1) direct `SuccPredOrder`: `Ult(ra, b) ==> Ule(ra + 1, b)` without recursion.
        let pred_x_opt =
            Self::addr_predecessor(dag, a).or_else(|| match dag.nodes.get(a as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: x,
                    b: y,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    if dag.const_of(y) == Some(1) {
                        Some(x)
                    } else if dag.const_of(x) == Some(1) {
                        Some(y)
                    } else {
                        None
                    }
                }
                Some(SymNode::UnaryVal {
                    un_op: UnaryOp::Inc,
                    w: Width::W64,
                    a: x,
                }) => Some(x),
                _ => None,
            });
        if let Some(ra) = pred_x_opt {
            if let Some(ult_s) = self.find_step(&Constraint::Ult { a: ra, b }) {
                let const_1 = dag.const_u64(1);
                if let Some(res) = self.emit_succ_pred_ule_lift(dag, ult_s, ra, a, b, const_1) {
                    return Some(res);
                }
            }
        }
        if dag.const_of(a) == Some(1) {
            let const_0 = dag.const_u64(0);
            let ult0_opt = self
                .find_step(&Constraint::Ult { a: const_0, b })
                .or_else(|| {
                    if matches!(
                        dag.nodes.get(b as usize).copied(),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            cf_in: AbsFlagPub::Const(false),
                            ..
                        })
                    ) {
                        self.prove_ult_depth(dag, const_0, b, 0)
                    } else {
                        None
                    }
                });
            if let Some(ult_s) = ult0_opt {
                if let Some(res) = self.emit_succ_pred_ule_lift(dag, ult_s, const_0, a, b, a) {
                    return Some(res);
                }
            }
        }

        if depth == 0 {
            return None;
        }

        if let Some(s) = self.prove_ule_const_pred_succ(dag, a, b, depth) {
            return Some(s);
        }

        if let Some(s) = self.prove_scaled_index_bound(dag, a, b, false, depth) {
            return Some(s);
        }

        if let Some(s) = self.prove_ule_sub_lhs(dag, a, b, depth) {
            return Some(s);
        }

        if let Some(s) = self.prove_ule_transitivity(dag, a, b, depth) {
            return Some(s);
        }

        let (ra, da) = dag.as_base_plus_disp(a);
        let (rb, db) = dag.as_base_plus_disp(b);
        if let ControlFlow::Break(res) =
            self.prove_ule_base_disp_and_bitwise(dag, a, b, ra, da, rb, db, depth)
        {
            return res;
        }

        if let Some(s) = self.prove_ule_sum_const_bounds(dag, a, b, rb, db, depth) {
            return Some(s);
        }

        if let Some(s) = self.prove_ule_add_sub_wrap_le_const(dag, a, b, depth) {
            return Some(s);
        }

        if let Some(s) = self.prove_ule_sub_rhs(dag, a, b, depth) {
            return Some(s);
        }

        if let Some(s) = self.try_prove_add_sum_ule(dag, a, b, depth) {
            return Some(s);
        }

        if let ControlFlow::Break(res) = self.prove_ule_const_rhs_decomp(dag, a, b, depth) {
            return res;
        }

        if let Some(s) = self.prove_ule_div_shift_mul(dag, a, b, depth) {
            return Some(s);
        }

        self.prove_ule_sym_rhs_and_fallbacks(dag, a, b, depth)
    }

    fn prove_ule_transitivity(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ule { a, b };
        // Indexed transitivity over `Ule`/`Ult` steps matching `a` or `b` (capped to depth 1
        // since pure multi-hop order chains are already solved in O(V + E) by the BFS above).
        let cb_opt = dag.const_of(b);
        let hop_d = (depth - 1).min(1);
        let ule_lhs_cands: Vec<u16> = self.ule_by_lhs.get(&a).cloned().unwrap_or_default();
        for idx in ule_lhs_cands {
            if let Constraint::Ule { a: x, b: mid } = self.steps[idx as usize].out {
                if x == a && mid != a && mid != b {
                    if let Some(cb) = cb_opt {
                        if matches!(
                            dag.nodes.get(mid as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: ma,
                                b: mb,
                                cf_in: AbsFlagPub::Const(false),
                            }) if *ma == a || *mb == a
                        ) && !self.tight_const_max_of(dag, mid).is_some_and(|m| m <= cb)
                        {
                            continue;
                        }
                    }
                    let next_d = if self.active_goals.len() < 8
                        && mid < a
                        && cb_opt.is_some_and(|cb| {
                            self.tight_const_max_of(dag, mid).is_some_and(|m| m <= cb)
                        }) {
                        depth.min(2)
                    } else if self.active_goals.len() < 8
                        && matches!(
                            dag.nodes.get(mid as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                cf_in: AbsFlagPub::Const(false),
                                ..
                            })
                        )
                        && matches!(
                            dag.nodes.get(b as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                cf_in: AbsFlagPub::Const(false),
                                ..
                            })
                        )
                    {
                        (depth - 1).min(2)
                    } else {
                        hop_d
                    };
                    if let Some(s2) = self.prove_ule_depth(dag, mid, b, next_d) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(idx),
                                p2: Some(s2),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }
        let ult_lhs_cands: Vec<u16> = self.ult_by_lhs.get(&a).cloned().unwrap_or_default();
        for idx in ult_lhs_cands {
            if let Constraint::Ult { a: x, b: mid } = self.steps[idx as usize].out {
                if x == a && mid != b {
                    let next_d = if self.active_goals.len() < 8
                        && mid < a
                        && cb_opt.is_some_and(|cb| {
                            self.tight_const_max_of(dag, mid).is_some_and(|m| m <= cb)
                        }) {
                        depth.min(2)
                    } else if self.active_goals.len() < 8
                        && matches!(
                            dag.nodes.get(mid as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                cf_in: AbsFlagPub::Const(false),
                                ..
                            })
                        )
                        && matches!(
                            dag.nodes.get(b as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                cf_in: AbsFlagPub::Const(false),
                                ..
                            })
                        )
                    {
                        (depth - 1).min(2)
                    } else {
                        hop_d
                    };
                    if let Some(s2) = self.prove_ule_depth(dag, mid, b, next_d) {
                        if let Some(u1) = self.try_emit(
                            dag,
                            Constraint::Ule { a: x, b: mid },
                            ProofRule::OrderBasic {
                                p1: Some(idx),
                                p2: None,
                            },
                        ) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(u1),
                                    p2: Some(s2),
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                    // `Ult(a, mid) && Ule(mid, cb + 1) ==> Ult(a, cb + 1) ==> Ule(a, cb)`.
                    if dag.const_of(mid).is_none() {
                        if let Some(cb_val) = dag.const_of(b) {
                            if cb_val < (1u64 << 32) {
                                let cbp1 = dag.const_u64(cb_val + 1);
                                let next_d_p1 = if self.active_goals.len() < 8
                                    && mid < a
                                    && self
                                        .tight_const_max_of(dag, mid)
                                        .is_some_and(|m| m <= cb_val + 1)
                                {
                                    depth.min(2)
                                } else {
                                    hop_d
                                };
                                if let Some(u_mid_cbp1) =
                                    self.prove_ule_depth(dag, mid, cbp1, next_d_p1)
                                {
                                    if let Some(s_ult) = self.try_emit(
                                        dag,
                                        Constraint::Ult { a, b: cbp1 },
                                        ProofRule::OrderBasic {
                                            p1: Some(idx),
                                            p2: Some(u_mid_cbp1),
                                        },
                                    ) {
                                        let const_1 = dag.const_u64(1);
                                        let sub_c =
                                            dag.alu_val(Width::W64, AluOp::Sub, cbp1, const_1);
                                        if let Some(u_sub) = self.try_emit(
                                            dag,
                                            Constraint::Ule { a, b: sub_c },
                                            ProofRule::SuccPredOrder {
                                                p_idx: s_ult,
                                                const_node: const_1,
                                            },
                                        ) {
                                            if let Some(eq_b) = self.try_emit(
                                                dag,
                                                Constraint::Eq { a: sub_c, b },
                                                ProofRule::EvalConst {
                                                    eq1: None,
                                                    eq2: None,
                                                    eq3: None,
                                                },
                                            ) {
                                                if let Some(s) = self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_sub,
                                                        eq_idx: eq_b,
                                                    },
                                                ) {
                                                    return Some(s);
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
        if dag.const_of(b).is_none() {
            let ule_rhs_cands: Vec<u16> = self.ule_by_rhs.get(&b).cloned().unwrap_or_default();
            for idx in ule_rhs_cands {
                if let Constraint::Ule { a: mid, b: y } = self.steps[idx as usize].out {
                    if y == b && mid != a && mid != b {
                        let rhs_hop_d = if dag.const_of(a).is_some()
                            && matches!(
                                dag.nodes.get(mid as usize),
                                Some(
                                    SymNode::ShiftVal { .. }
                                        | SymNode::MulLo { .. }
                                        | SymNode::DivQuot { .. }
                                        | SymNode::AluVal { .. }
                                        | SymNode::AddrVal { .. }
                                )
                            ) {
                            (depth - 1).min(2)
                        } else {
                            hop_d
                        };
                        if let Some(s1) = self.prove_ule_depth(dag, a, mid, rhs_hop_d) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(s1),
                                    p2: Some(idx),
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
            let ult_rhs_cands: Vec<u16> = self.ult_by_rhs.get(&b).cloned().unwrap_or_default();
            for idx in ult_rhs_cands {
                if let Constraint::Ult { a: mid, b: y } = self.steps[idx as usize].out {
                    if y == b && mid != b {
                        if let Some(s1) = self.prove_ule_depth(dag, a, mid, hop_d) {
                            if let Some(u2) = self.try_emit(
                                dag,
                                Constraint::Ule { a: mid, b: y },
                                ProofRule::OrderBasic {
                                    p1: Some(idx),
                                    p2: None,
                                },
                            ) {
                                if let Some(s) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::OrderBasic {
                                        p1: Some(s1),
                                        p2: Some(u2),
                                    },
                                ) {
                                    return Some(s);
                                }
                            }
                        }
                    }
                }
            }
        } else if dag.const_of(a).is_none() {
            // When `b` is a fixed constant (e.g. a buffer capacity `Const(2014)`), check
            // symbolic `Var` bounds `mid <= b` (e.g. `rdx <= 2014`) so `a <= mid <= b` succeeds
            // without falling back to loose per-term constant bounds.
            let ule_rhs_cands: Vec<u16> = self.ule_by_rhs.get(&b).cloned().unwrap_or_default();
            for idx in ule_rhs_cands {
                if let Constraint::Ule { a: mid, b: y } = self.steps[idx as usize].out {
                    if y == b
                        && mid != a
                        && mid != b
                        && matches!(dag.nodes.get(mid as usize), Some(SymNode::Var(_)))
                    {
                        if let Some(s1) = self.prove_ule_depth(dag, a, mid, hop_d) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(s1),
                                    p2: Some(idx),
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
        }
        // Same-root offset transitivity: `a == r + d0 <= r + d1 == x <= mid <= b`
        // restricted to direct `mid == b` or constant `mid <= b` so stack offsets never explode.
        {
            let (ra0, da0) = dag.as_base_plus_disp(a);
            let cb_opt = dag.const_of(b);
            let matching_cands: Vec<(u16, u16, u16)> = {
                let slice: &[u16] = if cb_opt.is_none() {
                    self.ule_by_rhs.get(&b).map_or(&[], Vec::as_slice)
                } else {
                    &self.ule_indices
                };
                let mut out = Vec::new();
                for &idx in slice {
                    if let Constraint::Ule { a: x, b: mid } = self.steps[idx as usize].out {
                        if x != a && mid != a {
                            let mid_ok = mid == b
                                || matches!((dag.const_of(mid), cb_opt), (Some(cm), Some(cb)) if cm <= cb);
                            if mid_ok {
                                let (rx0, dx0) = dag.as_base_plus_disp(x);
                                if ra0 == rx0 && da0 < dx0 && dx0 < (1u64 << 32) {
                                    out.push((idx, x, mid));
                                }
                            }
                        }
                    }
                }
                out
            };
            for (idx, x, mid) in matching_cands {
                if let Some(s1) = self.prove_ule_depth(dag, a, x, 1) {
                    if let Some(s_mid) = self.try_emit(
                        dag,
                        Constraint::Ule { a, b: mid },
                        ProofRule::OrderBasic {
                            p1: Some(s1),
                            p2: Some(idx),
                        },
                    ) {
                        if mid == b {
                            return Some(s_mid);
                        }
                        if let Some(s2) = self.try_emit(
                            dag,
                            Constraint::Ule { a: mid, b },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(s_mid),
                                    p2: Some(s2),
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
        }

        // Prove-time forward shift: `a == r + da`, `Ule(r + dx, AddrVal(s, -k))` (`dx < da <= dx + k`)
        // `==> Ule(r + dx + k, s)` then `a <= r + dx + k <= s <= b` (e.g. `parse_dns_a_response @ 0x14000ffd8`
        // where `Ule(pos + 12, ulen - 8)` was emitted at prove time, after saturation).
        if depth >= 1 && self.steps.len() < 8000 {
            let (ra1, da1) = dag.as_base_plus_disp(a);
            if (1..=256).contains(&da1)
                && matches!(
                    dag.nodes.get(ra1 as usize),
                    Some(
                        SymNode::Var(_)
                            | SymNode::LoadPub { .. }
                            | SymNode::AluVal {
                                bin_op: AluOp::And,
                                ..
                            }
                    )
                )
            {
                let (s_scan, n_scan) = (self.steps.len(), dag.nodes.len());
                let mut cands: Vec<(u16, u16, u16)> = Vec::new();
                for dx in da1.saturating_sub(16)..da1 {
                    let x = if dx == 0 {
                        ra1
                    } else {
                        match dag.find(SymNode::AddrVal {
                            base: Some(ra1),
                            index: None,
                            scale: 1,
                            disp: dx,
                            mask: u64::MAX,
                        }) {
                            Some(n) => n,
                            None => continue,
                        }
                    };
                    if let Some(v) = self.ule_by_lhs.get(&x) {
                        for &ui in v {
                            if let Constraint::Ule { a: ua, b: bk } = self.steps[ui as usize].out {
                                if ua != x {
                                    continue;
                                }
                                if let Some(SymNode::AddrVal {
                                    base: Some(_),
                                    index: None,
                                    disp,
                                    mask: u64::MAX,
                                    ..
                                }) = dag.nodes.get(bk as usize).copied()
                                {
                                    let k = 0u64.wrapping_sub(disp);
                                    if (1..=16).contains(&k) && dx + k >= da1 {
                                        cands.push((x, bk, ui));
                                    }
                                }
                            }
                        }
                    }
                    // `Ult(x, AddrVal(s, -k))` ==> `Ule(x + 1, AddrVal(s, -k))` (panic-check `cmp; jae`).
                    let ult_list: Vec<(u16, u16)> = self
                        .ult_by_lhs
                        .get(&x)
                        .map(|v| {
                            v.iter()
                                .copied()
                                .filter_map(|ui| match self.steps[ui as usize].out {
                                    Constraint::Ult { a: ua, b: bk } if ua == x => Some((bk, ui)),
                                    _ => None,
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    for (bk, ui) in ult_list {
                        if cands.len() >= 6 {
                            break;
                        }
                        if let Some(SymNode::AddrVal {
                            base: Some(_),
                            index: None,
                            disp,
                            mask: u64::MAX,
                            ..
                        }) = dag.nodes.get(bk as usize).copied()
                        {
                            let k = 0u64.wrapping_sub(disp);
                            if (1..=16).contains(&k) && dx + 1 + k >= da1 {
                                let const_1 = dag.const_u64(1);
                                let x1 = dag.addr_offset(x, 1);
                                if let Some(s1) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: x1, b: bk },
                                    ProofRule::SuccPredOrder {
                                        p_idx: ui,
                                        const_node: const_1,
                                    },
                                ) {
                                    cands.push((x1, bk, s1));
                                }
                            }
                        }
                    }
                }
                for (x, bk, ui) in cands.into_iter().take(4) {
                    let (s_try, n_try) = (self.steps.len(), dag.nodes.len());
                    let Some((xk, st_xk, s)) = self.shift_ule_addrval_neg(dag, ui, x, bk) else {
                        self.rollback_to(dag, s_try, n_try);
                        continue;
                    };
                    let ule_a_s = if xk == a {
                        Some(st_xk)
                    } else {
                        self.prove_ule_depth(dag, a, xk, 1).and_then(|s1| {
                            self.try_emit(
                                dag,
                                Constraint::Ule { a, b: s },
                                ProofRule::OrderBasic {
                                    p1: Some(s1),
                                    p2: Some(st_xk),
                                },
                            )
                        })
                    };
                    if let Some(u_as) = ule_a_s {
                        if s == b {
                            return Some(u_as);
                        }
                        if let Some(u_sb) = self.prove_ule_depth(dag, s, b, 1) {
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(u_as),
                                    p2: Some(u_sb),
                                },
                            ) {
                                return Some(res);
                            }
                        }
                    }
                    self.rollback_to(dag, s_try, n_try);
                }
                self.rollback_to(dag, s_scan, n_scan);
            }
        }
        None
    }
    #[inline(never)]
    fn prove_ule_const_pred_succ(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let ca_val = dag.eval_ground_u64(a)?;
        if ca_val < 2 {
            return None;
        }
        let pred = dag.const_u64(ca_val - 1);
        let has_hint = self.find_step(&Constraint::Ult { a: pred, b }).is_some()
            || self.find_step(&Constraint::Ne { a: pred, b }).is_some()
            || self.find_step(&Constraint::Ne { a: b, b: pred }).is_some();
        if !has_hint {
            return None;
        }
        let ult_s = self.prove_ult_depth(dag, pred, b, depth - 1)?;
        let const_1 = dag.const_u64(1);
        self.emit_succ_pred_ule_lift(dag, ult_s, pred, a, b, const_1)
    }
}
