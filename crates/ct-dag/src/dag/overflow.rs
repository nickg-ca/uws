//! Addition no-overflow and region-validity proof tactics.

use super::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub fn prove_no_overflow_add(&mut self, dag: &mut SymDag, a: u16, b: u16) -> Option<u16> {
        self.prove_no_overflow_add_depth(dag, a, b, 4)
    }
    pub fn prove_no_overflow_add_depth(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let key = (4u8, a, b);
        let d = depth;
        if let Some(&(ep, fd)) = self.fail_cache.get(&key) {
            if ep == self.fail_epoch() && d <= fd {
                return None;
            }
        }
        let n0 = dag.nodes.len();
        let s0 = self.steps.len();
        let res = self.prove_no_overflow_add_depth_inner(dag, a, b, depth);
        if res.is_none() {
            if self.active_goals.is_empty() && (self.steps.len() > s0 || dag.nodes.len() > n0) {
                self.rollback_to(dag, s0, n0);
            }
            self.fail_cache.insert(key, (self.fail_epoch(), d));
        }
        res
    }
    fn prove_no_overflow_add_depth_inner(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::NoOverflowAdd { a, b };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        if let Some(rev) = self.find_step(&Constraint::NoOverflowAdd { a: b, b: a }) {
            if let Some(s) = self.try_emit(
                dag,
                target,
                ProofRule::OverflowAndRegion {
                    p1: rev,
                    p2: None,
                    p3: None,
                    p4: None,
                },
            ) {
                return Some(s);
            }
        }
        if let Some(s) = self.try_emit(dag, target, ProofRule::OrderBasic { p1: None, p2: None }) {
            return Some(s);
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
        if let Some(s) = self.try_emit(
            dag,
            target,
            ProofRule::BitwiseShiftMul { p1: None, p2: None },
        ) {
            return Some(s);
        }
        if dag.const_of(b) == Some(1) {
            let ult_a_cands: Vec<u16> = self.ult_by_lhs.get(&a).cloned().unwrap_or_default();
            for idx in ult_a_cands {
                if let Constraint::Ult { a: ua, .. } = self.steps[idx as usize].out {
                    if ua == a {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::SuccPredOrder {
                                p_idx: idx,
                                const_node: b,
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }
        if dag.const_of(a) == Some(1) {
            let ult_b_cands: Vec<u16> = self.ult_by_lhs.get(&b).cloned().unwrap_or_default();
            for idx in ult_b_cands {
                if let Constraint::Ult { a: ua, .. } = self.steps[idx as usize].out {
                    if ua == b {
                        if let Some(s0) = self.try_emit(
                            dag,
                            Constraint::NoOverflowAdd { a: b, b: a },
                            ProofRule::SuccPredOrder {
                                p_idx: idx,
                                const_node: a,
                            },
                        ) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(s0),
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

        let (ca, eq_a) = self.normalize_node(dag, a);
        let (cb, eq_b) = self.normalize_node(dag, b);
        if ca != a || cb != b {
            if let Some(s_canon) = self.prove_no_overflow_add_depth(dag, ca, cb, depth) {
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
                    |x, y| Constraint::NoOverflowAdd { a: x, b: y },
                ) {
                    return Some(res);
                }
            }
        }

        if let Some(cb_val) = dag.const_of(b) {
            if cb_val > 0 && cb_val < (1u64 << 32) {
                let sub_x_opt = match dag.nodes.get(a as usize).copied() {
                    Some(SymNode::AddrVal {
                        base: Some(sx),
                        index: None,
                        disp,
                        mask: u64::MAX,
                        ..
                    }) if 0u64.wrapping_sub(disp) == cb_val => Some(sx),
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: sx,
                        b: sy,
                        cf_in: AbsFlagPub::Const(false),
                    }) if dag.const_of(sy) == Some(cb_val) => Some(sx),
                    _ => None,
                };
                if let Some(sx) = sub_x_opt {
                    if let Some(ule_cx) = self.prove_ule_depth(dag, b, sx, depth) {
                        let sub_xc = dag.alu_val(Width::W64, AluOp::Sub, sx, b);
                        if let Some(no_ovf_cs) = self.try_emit(
                            dag,
                            Constraint::NoOverflowAdd { a: b, b: sub_xc },
                            ProofRule::AddSubOrder {
                                p1: ule_cx,
                                p2: None,
                                p3: None,
                            },
                        ) {
                            if let Some(no_ovf_sc) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a: sub_xc, b },
                                ProofRule::OverflowAndRegion {
                                    p1: no_ovf_cs,
                                    p2: None,
                                    p3: None,
                                    p4: None,
                                },
                            ) {
                                if sub_xc == a {
                                    return Some(no_ovf_sc);
                                }
                                if let Some(eq_sa) = self.prove_eq(dag, sub_xc, a) {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::SubstConstraint {
                                            c_idx: no_ovf_sc,
                                            eq_idx: eq_sa,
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
            let max_a = u64::MAX - cb_val;
            let max_a_n = dag.const_u64(max_a);
            let u_a_opt = self
                .prove_ule_for_norm(dag, a, max_a_n)
                .or_else(|| {
                    // O(1) depth-0 1-hop constant upper bound: `Ule(a, mid)` with `mid <= max_a`
                    // (e.g. `val_raw_len <= line_len <= 65535 <= u64::MAX - 1` when `da_eff == db == 1`
                    // calls `prove_no_overflow_add_depth(val_raw_len, 1, 0)`).
                    let cands: Vec<u16> = self.ule_by_lhs.get(&a).cloned().unwrap_or_default();
                    for u_am in cands {
                        if let Constraint::Ule { a: ax, b: mid } = self.steps[u_am as usize].out {
                            if ax == a && mid != a && mid != max_a_n {
                                if let Some(u_mm) = self.prove_ule_for_norm(dag, mid, max_a_n) {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a, b: max_a_n },
                                        ProofRule::OrderBasic {
                                            p1: Some(u_am),
                                            p2: Some(u_mm),
                                        },
                                    ) {
                                        return Some(res);
                                    }
                                }
                            }
                        }
                    }
                    // Direct `Sub(sx, sy)` with depth-0 `Ule(sy, sx)` (including `SuccPredOrder`
                    // from `Ult(colon, line_len)`) and `sx <= max_a`.
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: sx,
                        b: sy,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(a as usize).copied()
                    {
                        if let Some(u_yx) = self.prove_ule_depth(dag, sy, sx, 0) {
                            if let Some(u_xm) = self.prove_ule_for_norm(dag, sx, max_a_n) {
                                if let Some(u_ax) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b: sx },
                                    ProofRule::AddSubOrder {
                                        p1: u_yx,
                                        p2: None,
                                        p3: None,
                                    },
                                ) {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a, b: max_a_n },
                                        ProofRule::OrderBasic {
                                            p1: Some(u_ax),
                                            p2: Some(u_xm),
                                        },
                                    ) {
                                        return Some(res);
                                    }
                                }
                            }
                        }
                    }
                    None
                })
                .or_else(|| {
                    if cb_val > 0
                        && self
                            .tight_const_max_of(dag, a)
                            .is_some_and(|ma| ma <= max_a)
                    {
                        self.prove_ule_const_add_tree(dag, a, max_a, 8)
                    } else {
                        None
                    }
                })
                .or_else(|| {
                    if depth > 0 && cb_val > 0 {
                        self.prove_ule_depth(dag, a, max_a_n, depth - 1)
                    } else {
                        None
                    }
                });
            if let Some(u_a) = u_a_opt {
                if let Some(no_ovf_const) = self.try_emit(
                    dag,
                    Constraint::NoOverflowAdd { a: max_a_n, b },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                ) {
                    if let Some(u_b) = self.prove_ule_depth(dag, b, b, 0) {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OverflowAndRegion {
                                p1: no_ovf_const,
                                p2: Some(u_a),
                                p3: Some(u_b),
                                p4: None,
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
        }

        fn best_direct_const_ub(
            ctx: &ProofCtx,
            dag: &SymDag,
            n: u16,
        ) -> Option<(u16, u16, u64, bool)> {
            let mut best: Option<(u16, u16, u64, bool)> = None;
            for (is_ult, list_opt) in [
                (false, ctx.ule_by_lhs.get(&n)),
                (true, ctx.ult_by_lhs.get(&n)),
            ] {
                let Some(indices) = list_opt else {
                    continue;
                };
                for &si in indices {
                    let rhs = match (is_ult, ctx.steps[si as usize].out) {
                        (false, Constraint::Ule { a, b }) if a == n => b,
                        (true, Constraint::Ult { a, b }) if a == n => b,
                        _ => continue,
                    };
                    let Some(cv) = dag.const_of(rhs) else {
                        continue;
                    };
                    let better = match best {
                        None => true,
                        Some((_, _, bcv, b_ult)) => cv < bcv || (cv == bcv && b_ult && !is_ult),
                    };
                    if better {
                        best = Some((si, rhs, cv, is_ult));
                    }
                }
            }
            best
        }

        fn emit_direct_ub_ule(
            ctx: &mut ProofCtx,
            dag: &SymDag,
            n: u16,
            step_idx: u16,
            c_node: u16,
            is_ult: bool,
        ) -> Option<u16> {
            if is_ult {
                ctx.try_emit(
                    dag,
                    Constraint::Ule { a: n, b: c_node },
                    ProofRule::OrderBasic {
                        p1: Some(step_idx),
                        p2: None,
                    },
                )
            } else {
                Some(step_idx)
            }
        }

        fn emit_const_bounded_no_ovf(
            ctx: &mut ProofCtx,
            dag: &SymDag,
            target: Constraint,
            u_a: u16,
            va_n: u16,
            va: u64,
            u_b: u16,
            vb_n: u16,
            vb: u64,
        ) -> Option<u16> {
            va.checked_add(vb)?;
            let no_ovf_c = ctx.try_emit(
                dag,
                Constraint::NoOverflowAdd { a: va_n, b: vb_n },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            ctx.try_emit(
                dag,
                target,
                ProofRule::OverflowAndRegion {
                    p1: no_ovf_c,
                    p2: Some(u_a),
                    p3: Some(u_b),
                    p4: None,
                },
            )
        }

        fn resolve_tight_or_direct_ub(
            ctx: &mut ProofCtx,
            dag: &mut SymDag,
            x: u16,
            mx_n: u16,
            mx: u64,
            sub_depth: u8,
        ) -> Option<(u16, u16, u64)> {
            if let Some(ux) = ctx.prove_ule_depth(dag, x, mx_n, sub_depth) {
                return Some((ux, mx_n, mx));
            }
            if let Some(ux) = ctx.prove_ule_const_add_tree(dag, x, mx, 8) {
                return Some((ux, mx_n, mx));
            }
            let (si, c_node, cv, is_ult) = best_direct_const_ub(ctx, dag, x)?;
            let ux = emit_direct_ub_ule(ctx, dag, x, si, c_node, is_ult)?;
            Some((ux, c_node, cv))
        }

        if dag.const_of(a).is_none() && dag.const_of(b).is_none() {
            if let (Some((si_a, ca_n, ca, ult_a)), Some((si_b, cb_n, cb, ult_b))) = (
                best_direct_const_ub(self, dag, a),
                best_direct_const_ub(self, dag, b),
            ) {
                if ca.checked_add(cb).is_some() {
                    if let (Some(u_a), Some(u_b)) = (
                        emit_direct_ub_ule(self, dag, a, si_a, ca_n, ult_a),
                        emit_direct_ub_ule(self, dag, b, si_b, cb_n, ult_b),
                    ) {
                        if let Some(res) = emit_const_bounded_no_ovf(
                            self, dag, target, u_a, ca_n, ca, u_b, cb_n, cb,
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
        }

        if depth == 0 {
            return None;
        }

        if dag.const_of(a).is_none() && dag.const_of(b).is_none() {
            if let (Some(ma), Some(mb)) = (
                self.tight_const_max_of(dag, a),
                self.tight_const_max_of(dag, b),
            ) {
                if ma.checked_add(mb).is_some() {
                    let ma_n = dag.const_u64(ma);
                    let mb_n = dag.const_u64(mb);
                    if let (Some((u_a, va_n, va)), Some((u_b, vb_n, vb))) = (
                        resolve_tight_or_direct_ub(self, dag, a, ma_n, ma, depth - 1),
                        resolve_tight_or_direct_ub(self, dag, b, mb_n, mb, depth - 1),
                    ) {
                        if let Some(res) = emit_const_bounded_no_ovf(
                            self, dag, target, u_a, va_n, va, u_b, vb_n, vb,
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
        }

        if let Some(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: sub_y,
            b: sub_x,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(b as usize).copied()
        {
            if sub_x == a {
                if let Some(u_ay) = self.prove_ule_depth(dag, a, sub_y, depth - 1) {
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::AddSubOrder {
                            p1: u_ay,
                            p2: None,
                            p3: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: sub_y,
            b: sub_x,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        {
            if sub_x == b {
                if let Some(u_by) = self.prove_ule_depth(dag, b, sub_y, depth - 1) {
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::AddSubOrder {
                            p1: u_by,
                            p2: None,
                            p3: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }

        if let Some(cb_val) = dag.const_of(b) {
            let max_a = u64::MAX - cb_val;
            let max_a_n = dag.const_u64(max_a);
            if let Some(u_a) = self.prove_ule_depth(dag, a, max_a_n, depth - 1) {
                let no_ovf_const = self.try_emit(
                    dag,
                    Constraint::NoOverflowAdd { a: max_a_n, b },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                )?;
                let u_b = self.prove_ule_depth(dag, b, b, 0)?;
                return self.try_emit(
                    dag,
                    target,
                    ProofRule::OverflowAndRegion {
                        p1: no_ovf_const,
                        p2: Some(u_a),
                        p3: Some(u_b),
                        p4: None,
                    },
                );
            }
        }
        if let Some(ca_val) = dag.const_of(a) {
            let max_b = u64::MAX - ca_val;
            let max_b_n = dag.const_u64(max_b);
            if let Some(u_b) = self.prove_ule_depth(dag, b, max_b_n, depth - 1) {
                let no_ovf_const = self.try_emit(
                    dag,
                    Constraint::NoOverflowAdd { a, b: max_b_n },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                )?;
                let u_a = self.prove_ule_depth(dag, a, a, 0)?;
                return self.try_emit(
                    dag,
                    target,
                    ProofRule::OverflowAndRegion {
                        p1: no_ovf_const,
                        p2: Some(u_a),
                        p3: Some(u_b),
                        p4: None,
                    },
                );
            }
        }

        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: a1,
            b: b1,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        {
            if let Some(no_ovf_bc) = self.prove_no_overflow_add_depth(dag, b1, b, depth - 1) {
                let sum_bc = dag.alu_val(Width::W64, AluOp::Add, b1, b);
                if let Some(no_ovf_a_bc) =
                    self.prove_no_overflow_add_depth(dag, a1, sum_bc, depth - 1)
                {
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::OverflowAndRegion {
                            p1: no_ovf_bc,
                            p2: Some(no_ovf_a_bc),
                            p3: None,
                            p4: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }

        if let Some(SymNode::AddrVal {
            base: Some(a1),
            index: None,
            disp: d1,
            mask: u64::MAX,
            ..
        }) = dag.nodes.get(a as usize).copied()
        {
            if d1 > 0 && d1 < (1u64 << 62) {
                let d1_n = dag.const_u64(d1);
                if let Some(no_ovf_bc) = self.prove_no_overflow_add_depth(dag, d1_n, b, depth - 1) {
                    let sum_bc = dag.alu_val(Width::W64, AluOp::Add, d1_n, b);
                    if let Some(no_ovf_a_bc) =
                        self.prove_no_overflow_add_depth(dag, a1, sum_bc, depth - 1)
                    {
                        let sum_ab = dag.alu_val(Width::W64, AluOp::Add, a1, d1_n);
                        if let Some(s_alu) = self.try_emit(
                            dag,
                            Constraint::NoOverflowAdd { a: sum_ab, b },
                            ProofRule::OverflowAndRegion {
                                p1: no_ovf_bc,
                                p2: Some(no_ovf_a_bc),
                                p3: None,
                                p4: None,
                            },
                        ) {
                            if let Some(eq_sum_a) = self.prove_eq(dag, sum_ab, a) {
                                if let Some(s) = self.transport_binary_constraint(
                                    dag,
                                    s_alu,
                                    sum_ab,
                                    a,
                                    Some(eq_sum_a),
                                    b,
                                    b,
                                    None,
                                    |x, y| Constraint::NoOverflowAdd { a: x, b: y },
                                ) {
                                    return Some(s);
                                }
                            }
                        }
                    }
                }
            }
        }

        // `NoOverflowAdd(Ite(c, t_val, f_val), b)` via `IteBound` upper arm `hi_node`.
        if let Some(SymNode::Ite { t_val, f_val, .. }) = dag.nodes.get(a as usize).copied() {
            let hi_node_opt =
                if let (Some(ct), Some(cf)) = (dag.const_of(t_val), dag.const_of(f_val)) {
                    Some(if ct >= cf { t_val } else { f_val })
                } else {
                    let (bt, dt) = dag.as_base_plus_disp(t_val);
                    let (bf, df) = dag.as_base_plus_disp(f_val);
                    if bt == bf && dt < (1u64 << 32) && df < (1u64 << 32) {
                        Some(if dt >= df { t_val } else { f_val })
                    } else {
                        None
                    }
                };
            if let Some(hi_node) = hi_node_opt {
                if let Some(u_a_hi) = self.prove_ule_depth(dag, a, hi_node, depth - 1) {
                    if let Some(no_ovf_hi) =
                        self.prove_no_overflow_add_depth(dag, hi_node, b, depth - 1)
                    {
                        if let Some(u_b) = self.prove_ule_depth(dag, b, b, 0) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OverflowAndRegion {
                                    p1: no_ovf_hi,
                                    p2: Some(u_a_hi),
                                    p3: Some(u_b),
                                    p4: None,
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
        }

        let snap = self.steps.len();
        for idx in 0..snap {
            match self.steps[idx].out {
                Constraint::Ule { a: x, b: lim }
                    if x == a && x != lim && dag.const_of(lim).is_none() =>
                {
                    let rem = dag.alu_val(Width::W64, AluOp::Sub, lim, a);
                    if let Some(u_b_rem) = self.prove_ule_depth(dag, b, rem, depth - 1) {
                        if let Some(no_ovf_rem) = self.try_emit(
                            dag,
                            Constraint::NoOverflowAdd { a, b: rem },
                            ProofRule::AddSubOrder {
                                p1: idx as u16,
                                p2: None,
                                p3: None,
                            },
                        ) {
                            let u_a = self.prove_ule_depth(dag, a, a, 0)?;
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OverflowAndRegion {
                                    p1: no_ovf_rem,
                                    p2: Some(u_a),
                                    p3: Some(u_b_rem),
                                    p4: None,
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
                Constraint::NoOverflowAdd { a: x, b: y }
                    if !(dag.const_of(x).is_some() && dag.const_of(y).is_some()) =>
                {
                    if let Some(u1) = self.prove_ule_depth(dag, a, x, depth - 1) {
                        if let Some(u2) = self.prove_ule_depth(dag, b, y, depth - 1) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OverflowAndRegion {
                                    p1: idx as u16,
                                    p2: Some(u1),
                                    p3: Some(u2),
                                    p4: None,
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                    if let Some(u1) = self.prove_ule_depth(dag, b, x, depth - 1) {
                        if let Some(u2) = self.prove_ule_depth(dag, a, y, depth - 1) {
                            if let Some(s_rev) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a: b, b: a },
                                ProofRule::OverflowAndRegion {
                                    p1: idx as u16,
                                    p2: Some(u1),
                                    p3: Some(u2),
                                    p4: None,
                                },
                            ) {
                                if let Some(s) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::OverflowAndRegion {
                                        p1: s_rev,
                                        p2: None,
                                        p3: None,
                                        p4: None,
                                    },
                                ) {
                                    return Some(s);
                                }
                            }
                        }
                    }
                }
                Constraint::RegionValid { base, len } if base == a => {
                    let const_0 = dag.const_u64(0);
                    let const_1 = dag.const_u64(1);
                    if let Some(ult_b_len) = self.prove_ult_depth(dag, b, len, depth - 1) {
                        let no_ovf_b1 = self.try_emit(
                            dag,
                            Constraint::NoOverflowAdd { a: b, b: const_1 },
                            ProofRule::SuccPredOrder {
                                p_idx: ult_b_len,
                                const_node: const_1,
                            },
                        )?;
                        let b_plus_1 = dag.alu_val(Width::W64, AluOp::Add, b, const_1);
                        let ule_bp1 = self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: b_plus_1,
                                b: len,
                            },
                            ProofRule::SuccPredOrder {
                                p_idx: ult_b_len,
                                const_node: const_1,
                            },
                        )?;
                        let ult_0_1 = self.try_emit(
                            dag,
                            Constraint::Ult {
                                a: const_0,
                                b: const_1,
                            },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        )?;
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OverflowAndRegion {
                                p1: idx as u16,
                                p2: Some(no_ovf_b1),
                                p3: Some(ule_bp1),
                                p4: Some(ult_0_1),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(s) = self.try_prove_rdata_finite(dag, Constraint::NoOverflowAdd { a, b }) {
            return Some(s);
        }
        None
    }
    pub fn prove_region_valid(&mut self, dag: &mut SymDag, base: u16, len: u16) -> Option<u16> {
        let target = Constraint::RegionValid { base, len };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        if let Some(s) = self.try_emit(dag, target, ProofRule::OrderBasic { p1: None, p2: None }) {
            return Some(s);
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
        if let Some(no_ovf) = self.prove_no_overflow_add(dag, base, len) {
            if let Some(s) = self.try_emit(
                dag,
                target,
                ProofRule::OverflowAndRegion {
                    p1: no_ovf,
                    p2: None,
                    p3: None,
                    p4: None,
                },
            ) {
                return Some(s);
            }
        }
        let snap = self.steps.len();
        for idx in 0..snap {
            if let Constraint::RegionValid { base: b0, len: l0 } = self.steps[idx].out {
                if b0 == base {
                    if let Some(u_len) = self.prove_ule(dag, len, l0) {
                        let u_b = self.prove_ule(dag, base, base)?;
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OverflowAndRegion {
                                p1: idx as u16,
                                p2: Some(u_b),
                                p3: Some(u_len),
                                p4: None,
                            },
                        ) {
                            return Some(s);
                        }
                    }
                } else {
                    let mut off_cands: Vec<u16> = Vec::new();
                    let (c_base, _) = self.normalize_node(dag, base);
                    let mut base_cands: Vec<u16> = vec![base];
                    if c_base != base {
                        base_cands.push(c_base);
                    }
                    for &seed in &[base, c_base] {
                        if let Some(adj) = self.eq_adj.get(&seed) {
                            for &(nb, _, _) in adj {
                                if !base_cands.contains(&nb) {
                                    base_cands.push(nb);
                                }
                            }
                        }
                    }
                    for cand in base_cands {
                        let (rb, db) = dag.as_base_plus_disp(cand);
                        if rb == b0 && db < (1u64 << 62) {
                            let c_db = dag.const_u64(db);
                            if !off_cands.contains(&c_db) {
                                off_cands.push(c_db);
                            }
                        }
                        match dag.nodes.get(cand as usize).copied() {
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: x,
                                b: y,
                                cf_in: AbsFlagPub::Const(false),
                            }) => {
                                if x == b0 && !off_cands.contains(&y) {
                                    off_cands.push(y);
                                } else if y == b0 && !off_cands.contains(&x) {
                                    off_cands.push(x);
                                }
                            }
                            Some(SymNode::AddrVal {
                                base: Some(x),
                                index: Some(y),
                                scale: 1,
                                disp: 0,
                                mask: u64::MAX,
                            }) => {
                                if x == b0 && !off_cands.contains(&y) {
                                    off_cands.push(y);
                                } else if y == b0 && !off_cands.contains(&x) {
                                    off_cands.push(x);
                                }
                            }
                            _ => {}
                        }
                    }
                    let const_0 = dag.const_u64(0);
                    for off_n in off_cands {
                        if let (Some(no_ovf_ow), Some(ult_0_w)) = (
                            self.prove_no_overflow_add(dag, off_n, len),
                            self.prove_ult(dag, const_0, len),
                        ) {
                            let off_plus_w = dag.alu_val(Width::W64, AluOp::Add, off_n, len);
                            if let Some(ule_ow_l0) = self.prove_ule(dag, off_plus_w, l0) {
                                let b0_plus_off = dag.alu_val(Width::W64, AluOp::Add, b0, off_n);
                                if let Some(s_sub) = self.try_emit(
                                    dag,
                                    Constraint::RegionValid {
                                        base: b0_plus_off,
                                        len,
                                    },
                                    ProofRule::OverflowAndRegion {
                                        p1: idx as u16,
                                        p2: Some(no_ovf_ow),
                                        p3: Some(ule_ow_l0),
                                        p4: Some(ult_0_w),
                                    },
                                ) {
                                    if b0_plus_off == base {
                                        return Some(s_sub);
                                    }
                                    if let Some(eq_base) = self.prove_eq(dag, b0_plus_off, base) {
                                        return self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::SubstConstraint {
                                                c_idx: s_sub,
                                                eq_idx: eq_base,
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

        None
    }
}
