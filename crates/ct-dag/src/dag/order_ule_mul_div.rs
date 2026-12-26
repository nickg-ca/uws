//! Constant-RHS decomposition, division/shift/multiply bounds, and symbolic-RHS `Ule` tactics.

use super::{ProofCtx, SymDag};
use std::ops::ControlFlow;
use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub(super) fn prove_ule_const_rhs_decomp(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> ControlFlow<Option<u16>> {
        let target = Constraint::Ule { a, b };
        if let Some(cb_val) = dag.const_of(b) {
            match dag.nodes.get(a as usize).copied() {
                Some(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shr,
                    w: Width::W64,
                    a: x,
                    cnt,
                }) => {
                    if let Some(k) = dag.const_of(cnt) {
                        if k > 0 && k < 64 {
                            let ule_x_cands: Vec<u16> =
                                self.ule_by_lhs.get(&x).cloned().unwrap_or_default();
                            for idx in ule_x_cands {
                                if let Constraint::Ule { a: ux, b: ub } =
                                    self.steps[idx as usize].out
                                {
                                    if ux == x {
                                        if let Some(cx) = dag.const_of(ub) {
                                            if (cx >> k) <= cb_val {
                                                let shifted_c = dag.const_u64(cx >> k);
                                                if let Some(s1) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a, b: shifted_c },
                                                    ProofRule::BitwiseShiftMul {
                                                        p1: Some(idx),
                                                        p2: None,
                                                    },
                                                ) {
                                                    if shifted_c == b {
                                                        return ControlFlow::Break(Some(s1));
                                                    }
                                                    let Some(s2) =
                                                        self.prove_ule_depth(dag, shifted_c, b, 0)
                                                    else {
                                                        return ControlFlow::Break(None);
                                                    };
                                                    return ControlFlow::Break(self.try_emit(
                                                        dag,
                                                        target,
                                                        ProofRule::OrderBasic {
                                                            p1: Some(s1),
                                                            p2: Some(s2),
                                                        },
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if cb_val <= (u64::MAX >> k) {
                                let max_x = (cb_val << k) | ((1u64 << k) - 1);
                                let max_x_n = dag.const_u64(max_x);
                                let sub_d = if matches!(
                                    dag.nodes.get(x as usize).copied(),
                                    Some(
                                        SymNode::AddrVal { index: None, .. }
                                            | SymNode::AluVal {
                                                bin_op: AluOp::Add,
                                                w: Width::W64,
                                                cf_in: AbsFlagPub::Const(false),
                                                ..
                                            }
                                    )
                                ) {
                                    (depth - 1).max(1)
                                } else {
                                    depth - 1
                                };
                                if let Some(u_x_max) = self.prove_ule_depth(dag, x, max_x_n, sub_d)
                                {
                                    if let Some(s1) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a, b },
                                        ProofRule::BitwiseShiftMul {
                                            p1: Some(u_x_max),
                                            p2: None,
                                        },
                                    ) {
                                        return ControlFlow::Break(Some(s1));
                                    }
                                }
                            }
                        }
                    }
                }
                Some(SymNode::DivQuot {
                    signed: false,
                    w: Width::W64,
                    lo: x,
                    hi,
                    div,
                }) if dag.const_of(hi) == Some(0) => {
                    if let Some(cd) = dag.const_of(div) {
                        if cd >= 2 {
                            let max_x = cb_val.saturating_mul(cd).saturating_add(cd - 1);
                            let max_x_n = dag.const_u64(max_x);
                            if let Some(u_x_max) = self.prove_ule_depth(dag, x, max_x_n, depth - 1)
                            {
                                if let Some(s1) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b },
                                    ProofRule::BitwiseShiftMul {
                                        p1: Some(u_x_max),
                                        p2: None,
                                    },
                                ) {
                                    return ControlFlow::Break(Some(s1));
                                }
                            }
                        }
                    }
                }
                Some(SymNode::MulLo {
                    w: Width::W64,
                    a: x,
                    b: ck_n,
                    ..
                }) => {
                    if let Some(ck) = dag.const_of(ck_n) {
                        if ck > 0 {
                            let max_x = cb_val / ck;
                            let max_x_n = dag.const_u64(max_x);
                            if let Some(ux) =
                                self.prove_ule_depth(dag, x, max_x_n, depth.saturating_sub(1))
                            {
                                let prod_n = dag.const_u64(max_x * ck);
                                if let Some(s1) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b: prod_n },
                                    ProofRule::BitwiseShiftMul {
                                        p1: Some(ux),
                                        p2: None,
                                    },
                                ) {
                                    if prod_n == b {
                                        return ControlFlow::Break(Some(s1));
                                    }
                                    let Some(s2) = self.prove_ule_depth(dag, prod_n, b, 0) else {
                                        return ControlFlow::Break(None);
                                    };
                                    return ControlFlow::Break(self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::OrderBasic {
                                            p1: Some(s1),
                                            p2: Some(s2),
                                        },
                                    ));
                                }
                            }
                        }
                    }
                }
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: x,
                    b: y,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    let tight_const_ub = |ctx: &ProofCtx, dag: &SymDag, n: u16| -> Option<u64> {
                        let mut best: Option<u64> = dag.const_of(n);
                        if let Some(idxs) = ctx.ule_by_lhs.get(&n) {
                            for &idx in idxs {
                                if let Constraint::Ule { a: ua, b: ub } =
                                    ctx.steps[idx as usize].out
                                {
                                    if ua == n {
                                        if let Some(c) = dag.const_of(ub) {
                                            best = Some(best.map_or(c, |m| m.min(c)));
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(idxs) = ctx.ult_by_lhs.get(&n) {
                            for &idx in idxs {
                                if let Constraint::Ult { a: ua, b: ub } =
                                    ctx.steps[idx as usize].out
                                {
                                    if ua == n {
                                        if let Some(c) = dag.const_of(ub) {
                                            if c > 0 {
                                                let cm1 = c - 1;
                                                best = Some(best.map_or(cm1, |m| m.min(cm1)));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        best
                    };
                    for (known_side, other_side, known_is_left) in [(y, x, false), (x, y, true)] {
                        if let Some(k_ub) = tight_const_ub(self, dag, known_side) {
                            if k_ub <= cb_val {
                                let rem = cb_val - k_ub;
                                let k_ub_n = dag.const_u64(k_ub);
                                let rem_n = dag.const_u64(rem);
                                if let Some(u_other) = self.prove_ule_depth(
                                    dag,
                                    other_side,
                                    rem_n,
                                    depth.saturating_sub(1),
                                ) {
                                    if let Some(u_known) =
                                        self.prove_ule_depth(dag, known_side, k_ub_n, 1)
                                    {
                                        let (u_l, u_r, c_l, c_r) = if known_is_left {
                                            (u_known, u_other, k_ub_n, rem_n)
                                        } else {
                                            (u_other, u_known, rem_n, k_ub_n)
                                        };
                                        if let Some(no_ovf) =
                                            self.prove_no_overflow_add(dag, c_l, c_r)
                                        {
                                            let rhs_add =
                                                dag.alu_val(Width::W64, AluOp::Add, c_l, c_r);
                                            if let Some(u_sum) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a, b: rhs_add },
                                                ProofRule::AddSubOrder {
                                                    p1: u_l,
                                                    p2: Some(u_r),
                                                    p3: Some(no_ovf),
                                                },
                                            ) {
                                                if let Some(eq_rhs) = self.prove_eq(dag, rhs_add, b)
                                                {
                                                    if let Some(s) = self.try_emit(
                                                        dag,
                                                        target,
                                                        ProofRule::SubstConstraint {
                                                            c_idx: u_sum,
                                                            eq_idx: eq_rhs,
                                                        },
                                                    ) {
                                                        return ControlFlow::Break(Some(s));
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
                Some(SymNode::AddrVal {
                    base: Some(x),
                    index: Some(y),
                    scale: 1,
                    disp: d,
                    mask: u64::MAX,
                }) if d < (1u64 << 62) && d <= cb_val => {
                    let add_xy = dag.alu_val(Width::W64, AluOp::Add, x, y);
                    if d == 0 {
                        if let Some(u_xy) =
                            self.prove_ule_depth(dag, add_xy, b, depth.saturating_sub(1))
                        {
                            if let Some(eq_xy_a) = self.try_emit(
                                dag,
                                Constraint::Eq { a: add_xy, b: a },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                if let Some(s) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::SubstConstraint {
                                        c_idx: u_xy,
                                        eq_idx: eq_xy_a,
                                    },
                                ) {
                                    return ControlFlow::Break(Some(s));
                                }
                            }
                        }
                    } else {
                        let rem = cb_val - d;
                        let rem_n = dag.const_u64(rem);
                        if self
                            .prove_ule_depth(dag, add_xy, rem_n, depth.saturating_sub(1))
                            .is_some()
                        {
                            let add_xy_d = dag.addr_offset(add_xy, d);
                            if let Some(u_d) =
                                self.prove_ule_depth(dag, add_xy_d, b, depth.saturating_sub(1))
                            {
                                let av0 = dag.addr_val(Some(x), Some(y), 1, 0, u64::MAX);
                                let av_wrap = dag.addr_offset(av0, d);
                                if let Some(eq1) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: add_xy, b: av0 },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    if let Some(eq2) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: add_xy_d,
                                            b: av_wrap,
                                        },
                                        ProofRule::Congruence {
                                            eq1: Some(eq1),
                                            eq2: None,
                                            eq3: None,
                                            feq: None,
                                        },
                                    ) {
                                        if let Some(eq3) = self.try_emit(
                                            dag,
                                            Constraint::Eq { a: av_wrap, b: a },
                                            ProofRule::RingAddrId { aux_node: None },
                                        ) {
                                            if let Some(eq_tot) =
                                                self.chain_eq(dag, Some(eq2), Some(eq3))
                                            {
                                                if let Some(s) = self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_d,
                                                        eq_idx: eq_tot,
                                                    },
                                                ) {
                                                    return ControlFlow::Break(Some(s));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Some(SymNode::AddrVal {
                    base: Some(x),
                    index: None,
                    disp: d,
                    mask: u64::MAX,
                    ..
                }) if d > 0 && d < (1u64 << 62) && d <= cb_val => {
                    let rem = cb_val - d;
                    let rem_n = dag.const_u64(rem);
                    if let Some(u_x) = self.prove_ule_depth(dag, x, rem_n, depth.saturating_sub(1))
                    {
                        let d_n = dag.const_u64(d);
                        if let Some(u_d) = self.prove_ule_depth(dag, d_n, d_n, 0) {
                            if let Some(no_ovf) = self.prove_no_overflow_add(dag, rem_n, d_n) {
                                let add_xd = dag.alu_val(Width::W64, AluOp::Add, x, d_n);
                                let add_rd = dag.alu_val(Width::W64, AluOp::Add, rem_n, d_n);
                                if let (Some(u_sum), Some(eq_a), Some(eq_b)) = (
                                    self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: add_xd,
                                            b: add_rd,
                                        },
                                        ProofRule::AddSubOrder {
                                            p1: u_x,
                                            p2: Some(u_d),
                                            p3: Some(no_ovf),
                                        },
                                    ),
                                    self.prove_eq(dag, add_xd, a),
                                    self.prove_eq(dag, add_rd, b),
                                ) {
                                    if let Some(s) = self.transport_binary_constraint(
                                        dag,
                                        u_sum,
                                        add_xd,
                                        a,
                                        Some(eq_a),
                                        add_rd,
                                        b,
                                        Some(eq_b),
                                        |p, q| Constraint::Ule { a: p, b: q },
                                    ) {
                                        return ControlFlow::Break(Some(s));
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            if cb_val >= (1u64 << 62) {
                let snap = self.steps.len();
                for idx in 0..snap {
                    if let Constraint::NoOverflowAdd { a: na, b: nb } = self.steps[idx].out {
                        if na == a {
                            if let Some(c) = dag.const_of(nb) {
                                let max_minus_c = u64::MAX - c;
                                if max_minus_c <= cb_val {
                                    let bound_n = dag.const_u64(max_minus_c);
                                    if let Some(s1) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a, b: bound_n },
                                        ProofRule::OverflowAndRegion {
                                            p1: idx as u16,
                                            p2: None,
                                            p3: None,
                                            p4: None,
                                        },
                                    ) {
                                        if bound_n == b {
                                            return ControlFlow::Break(Some(s1));
                                        }
                                        let Some(s2) = self.prove_ule_depth(dag, bound_n, b, 0)
                                        else {
                                            return ControlFlow::Break(None);
                                        };
                                        return ControlFlow::Break(self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::OrderBasic {
                                                p1: Some(s1),
                                                p2: Some(s2),
                                            },
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        ControlFlow::Continue(())
    }

    pub(super) fn prove_ule_div_shift_mul(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ule { a, b };
        // `DivQuot` & Euclidean Quotient-Remainder Order Rules (`w == Width::W64`, `signed == false`, `hi == 0`, `cd > 0`):
        let dq_of = |dag: &SymDag, n: u16| -> Option<(u16, u64)> {
            if let Some(SymNode::DivQuot {
                signed: false,
                w: Width::W64,
                lo: x,
                hi: z,
                div: dn,
            }) = dag.nodes.get(n as usize).copied()
            {
                if dag.const_of(z) == Some(0) {
                    if let Some(cd) = dag.const_of(dn) {
                        if cd > 0 {
                            return Some((x, cd));
                        }
                    }
                }
            }
            None
        };

        if let Some((x, cd)) = dq_of(dag, a) {
            if let Some(cr) = dag.const_of(b) {
                let max_x = cr.saturating_mul(cd).saturating_add(cd - 1);
                let cb_n = dag.const_u64(max_x);
                if let Some(u_x) = self.prove_ule_depth(dag, x, cb_n, depth) {
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::BitwiseShiftMul {
                            p1: Some(u_x),
                            p2: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
            if let Some((y, cd2)) = dq_of(dag, b) {
                if cd == cd2 {
                    if let Some(u_xy) = self.prove_ule_depth(dag, x, y, depth - 1) {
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
            if let Some(SymNode::AddrVal {
                base: Some(dq_m1),
                index: None,
                disp: 1,
                mask: u64::MAX,
                ..
            }) = dag.nodes.get(b as usize).copied()
            {
                if let Some((xm1, cd2)) = dq_of(dag, dq_m1) {
                    if cd == cd2 {
                        if let Some(SymNode::AddrVal {
                            base: Some(x2),
                            index: None,
                            disp: u64::MAX,
                            mask: u64::MAX,
                            ..
                        }) = dag.nodes.get(xm1 as usize).copied()
                        {
                            if x2 == x {
                                let c1_n = dag.const_u64(1);
                                if let Some(u_1_x) = self.prove_ule_depth(dag, c1_n, x, depth - 1) {
                                    if let Some(s) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::BitwiseShiftMul {
                                            p1: Some(u_1_x),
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
            }
        }

        if let (Some(cl), Some((x, cd))) = (dag.const_of(a), dq_of(dag, b)) {
            if let Some(min_x) = cl.checked_mul(cd) {
                let clo_n = dag.const_u64(min_x);
                if let Some(u_lo) = self.prove_ule_depth(dag, clo_n, x, depth) {
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::BitwiseShiftMul {
                            p1: Some(u_lo),
                            p2: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }

        if let Some(cl) = dag.const_of(a) {
            if cl > 0 {
                if let Some(SymNode::MulLo {
                    signed: sm,
                    w: Width::W64,
                    a: ma,
                    b: mb,
                }) = dag.nodes.get(b as usize).copied()
                {
                    let (x, k_n, ck) = if let Some(k) = dag.const_of(mb) {
                        (ma, mb, k)
                    } else if let Some(k) = dag.const_of(ma) {
                        (mb, ma, k)
                    } else {
                        (0, 0, 0)
                    };
                    if ck > 0 {
                        let min_x = cl.div_ceil(ck);
                        let max_x = u64::MAX / ck;
                        if min_x <= max_x {
                            let min_x_n = dag.const_u64(min_x);
                            let max_x_n = dag.const_u64(max_x);
                            if let Some(u_lo) = self.prove_ule_depth(dag, min_x_n, x, depth - 1) {
                                if let Some(u_hi) = self.prove_ule_depth(dag, x, max_x_n, depth - 1)
                                {
                                    let mul_lo_const = if dag.const_of(mb).is_some() {
                                        dag.mul_lo(Width::W64, sm, min_x_n, k_n)
                                    } else {
                                        dag.mul_lo(Width::W64, sm, k_n, min_x_n)
                                    };
                                    if let Some(u_mul) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: mul_lo_const, b },
                                        ProofRule::BitwiseShiftMul {
                                            p1: Some(u_lo),
                                            p2: Some(u_hi),
                                        },
                                    ) {
                                        let prod_n = dag.const_u64(min_x * ck);
                                        if let Some(eq_mul_prod) = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: mul_lo_const,
                                                b: prod_n,
                                            },
                                            ProofRule::EvalConst {
                                                eq1: None,
                                                eq2: None,
                                                eq3: None,
                                            },
                                        ) {
                                            if let Some(u_cl) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a, b: mul_lo_const },
                                                ProofRule::EvalConst {
                                                    eq1: None,
                                                    eq2: Some(eq_mul_prod),
                                                    eq3: None,
                                                },
                                            ) {
                                                if let Some(s) = self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::OrderBasic {
                                                        p1: Some(u_cl),
                                                        p2: Some(u_mul),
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
                } else if let Some(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shl,
                    w: Width::W64,
                    a: x,
                    cnt,
                }) = dag.nodes.get(b as usize).copied()
                {
                    if let Some(ck) = dag.const_of(cnt) {
                        if ck > 0 && ck < 64 {
                            let scale_n = dag.const_u64(1u64 << ck);
                            let mul_b = dag.mul_lo(Width::W64, false, x, scale_n);
                            if let Some(u_mul) = self.prove_ule_depth(dag, a, mul_b, depth) {
                                if let Some(eq_shl_mul) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: b, b: mul_b },
                                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                ) {
                                    if let Some(eq_mul_shl) = self.emit_eq_sym(dag, eq_shl_mul) {
                                        if let Some(s) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::SubstConstraint {
                                                c_idx: u_mul,
                                                eq_idx: eq_mul_shl,
                                            },
                                        ) {
                                            return Some(s);
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if let Some(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shr,
                    w: Width::W64,
                    a: x,
                    cnt,
                }) = dag.nodes.get(b as usize).copied()
                {
                    if let Some(ck) = dag.const_of(cnt) {
                        if ck > 0 && ck < 64 && cl <= (u64::MAX >> ck) {
                            let lb_x = dag.const_u64(cl << ck);
                            if let Some(u_lb) = self.prove_ule_depth(dag, lb_x, x, depth - 1) {
                                if let Some(s) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::BitwiseShiftMul {
                                        p1: Some(u_lb),
                                        p2: None,
                                    },
                                ) {
                                    return Some(s);
                                }
                            }
                        }
                    }
                } else if let Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64,
                    a: x,
                    b: m_n,
                    cf_in: AbsFlagPub::Const(false),
                }) = dag.nodes.get(b as usize).copied()
                {
                    if let Some(cm) = dag.const_of(m_n) {
                        let inv = !cm;
                        if inv > 0 && inv <= 7 && (inv & (inv + 1)) == 0 {
                            let ck = inv.count_ones() as u64;
                            let ck_n = dag.const_u64(ck);
                            let sc_n = dag.const_u64(1u64 << ck);
                            let shr_x = dag.shift_val(Width::W64, ShiftOp::Shr, x, ck_n);
                            let mul_shr = dag.mul_lo(Width::W64, false, shr_x, sc_n);
                            if let Some(u_mul) = self.prove_ule_depth(dag, a, mul_shr, depth) {
                                if let Some(eq_m_and) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: mul_shr, b },
                                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                ) {
                                    if let Some(s) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::SubstConstraint {
                                            c_idx: u_mul,
                                            eq_idx: eq_m_and,
                                        },
                                    ) {
                                        return Some(s);
                                    }
                                }
                            }
                        }
                    }
                } else if let Some(s) =
                    self.try_prove_const_le_addr_base_index_disp(dag, a, cl, b, depth)
                {
                    return Some(s);
                }
            }
        }

        if let Some(SymNode::ShiftVal {
            sh_op: ShiftOp::Shl,
            w: Width::W32,
            a: x,
            cnt,
        }) = dag.nodes.get(a as usize).copied()
        {
            if let (Some(ck), Some(cr)) = (dag.const_of(cnt), dag.const_of(b)) {
                if ck > 0 && ck < 32 {
                    let cb = (cr >> ck).min(0xffff_ffffu64 >> ck);
                    let cb_n = dag.const_u64(cb);
                    if let Some(u_x) = self.prove_ule_depth(dag, x, cb_n, depth - 1) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::BitwiseShiftMul {
                                p1: Some(u_x),
                                p2: None,
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }

        if let Some(SymNode::AddrVal {
            base,
            index,
            scale,
            disp,
            mask,
        }) = dag.nodes.get(a as usize).copied()
        {
            if mask != u64::MAX {
                let unmasked = dag.intern(SymNode::AddrVal {
                    base,
                    index,
                    scale,
                    disp,
                    mask: u64::MAX,
                });
                if let Some(u1) = self.try_emit(
                    dag,
                    Constraint::Ule { a, b: unmasked },
                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                ) {
                    if let Some(u2) = self.prove_ule_depth(dag, unmasked, b, depth) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u1),
                                p2: Some(u2),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }

        if let Some(SymNode::ShiftVal {
            sh_op: ShiftOp::Shl,
            w: Width::W64,
            a: x,
            cnt,
        }) = dag.nodes.get(a as usize).copied()
        {
            if let Some(ck) = dag.const_of(cnt) {
                if ck > 0 && ck < 64 {
                    let scale_n = dag.const_u64(1u64 << ck);
                    let mul_a = dag.mul_lo(Width::W64, false, x, scale_n);
                    if let Some(u_mul) = self.prove_ule_depth(dag, mul_a, b, depth) {
                        if let Some(eq_shl_mul) = self.try_emit(
                            dag,
                            Constraint::Eq { a, b: mul_a },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        ) {
                            if let Some(eq_mul_shl) = self.emit_eq_sym(dag, eq_shl_mul) {
                                if let Some(s) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::SubstConstraint {
                                        c_idx: u_mul,
                                        eq_idx: eq_mul_shl,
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

        // `(MulLo(m, ck) + dq * ck) <= b` -> factor via `MulDistribConst` into
        // `MulLo(AddrVal(m, dq), ck) <= b` (for both const `b` and symbolic `b`, e.g. unrolled
        // `u32` limb loops at `+4`/`+8` or `rep stosq` `i * 8 + 8 <= len`).
        {
            let (m_node, disp) = dag.as_base_plus_disp(a);
            if disp > 0 && disp <= 64 {
                if let Some(SymNode::MulLo {
                    signed,
                    w: Width::W64,
                    a: ma,
                    b: mb,
                }) = dag.nodes.get(m_node as usize).copied()
                {
                    if let Some(ck) = dag.const_of(mb) {
                        if ck > 1 && disp % ck == 0 {
                            let dq = disp / ck;
                            let ma_dq = dag.addr_offset(ma, dq);
                            let mul_dq = dag.mul_lo(Width::W64, signed, ma_dq, mb);
                            let u_mul_opt = if dag.const_of(b).is_none() && ck.is_power_of_two() {
                                self.prove_mullo_le_sym(dag, mul_dq, ma_dq, mb, ck, b, depth)
                            } else {
                                self.prove_ule_depth(dag, mul_dq, b, depth - 1)
                            };
                            if let Some(u_mul) = u_mul_opt {
                                let av = dag.addr_offset(m_node, disp);
                                let eq_av_a = if av == a {
                                    None
                                } else {
                                    self.prove_eq(dag, av, a)
                                };
                                if av == a || eq_av_a.is_some() {
                                    if let Some(eq_ma) = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: mul_dq, b: av },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        if let Some(eq_tot) =
                                            self.chain_eq(dag, Some(eq_ma), eq_av_a)
                                        {
                                            if let Some(s) = self.try_emit(
                                                dag,
                                                target,
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_mul,
                                                    eq_idx: eq_tot,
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

        if let Some(SymNode::MulLo {
            w: Width::W64,
            a: ma,
            b: mb,
            ..
        }) = dag.nodes.get(a as usize).copied()
        {
            if let Some(cr) = dag.const_of(b) {
                if let (Some(cx), Some(cy)) = (
                    self.tight_const_max_of(dag, ma),
                    self.tight_const_max_of(dag, mb),
                ) {
                    if (cx as u128) * (cy as u128) <= (cr as u128) {
                        let cx_n = dag.const_u64(cx);
                        let cy_n = dag.const_u64(cy);
                        if let (Some(u1), Some(u2)) = (
                            self.prove_ule_depth(dag, ma, cx_n, depth - 1),
                            self.prove_ule_depth(dag, mb, cy_n, depth - 1),
                        ) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::BitwiseShiftMul {
                                    p1: Some(u1),
                                    p2: Some(u2),
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
            if dag.const_of(b).is_none() {
                if let Some(sc) = dag.const_of(mb) {
                    if matches!(sc, 2 | 4 | 8) {
                        let k = sc.trailing_zeros() as u64;
                        if let Some(ck) = dag.find(SymNode::Const(k)) {
                            if let Some(shr_n) = dag.find(SymNode::ShiftVal {
                                sh_op: ShiftOp::Shr,
                                w: Width::W64,
                                a: b,
                                cnt: ck,
                            }) {
                                if let Some(u_x) = self.prove_ult_depth(dag, ma, shr_n, depth - 1) {
                                    let av = dag.addr_val(None, Some(ma), sc as u8, 0, u64::MAX);
                                    if let (Some(u_av), Some(eq_av)) = (
                                        self.try_emit(
                                            dag,
                                            Constraint::Ult { a: av, b },
                                            ProofRule::BitwiseShiftMul {
                                                p1: Some(u_x),
                                                p2: None,
                                            },
                                        ),
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq { a: av, b: a },
                                            ProofRule::RingAddrId { aux_node: None },
                                        ),
                                    ) {
                                        if let Some(u_mul) = self.try_emit(
                                            dag,
                                            Constraint::Ult { a, b },
                                            ProofRule::SubstConstraint {
                                                c_idx: u_av,
                                                eq_idx: eq_av,
                                            },
                                        ) {
                                            if let Some(s) = self.try_emit(
                                                dag,
                                                target,
                                                ProofRule::OrderBasic {
                                                    p1: Some(u_mul),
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
                    }
                }
            }
            let dq_mul_opt = if let Some((x, cd)) = dq_of(dag, ma) {
                if dag.const_of(mb) == Some(cd) {
                    Some((ma, mb, x, cd))
                } else {
                    None
                }
            } else if let Some((x, cd)) = dq_of(dag, mb) {
                if dag.const_of(ma) == Some(cd) {
                    Some((mb, ma, x, cd))
                } else {
                    None
                }
            } else {
                None
            };
            if let Some((dq_l, k_n, x, cd)) = dq_mul_opt {
                if let Some(u_ax) = self.try_emit(
                    dag,
                    Constraint::Ule { a, b: x },
                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                ) {
                    if b == x {
                        return Some(u_ax);
                    }
                    if let Some(u_xb) = self.prove_ule_depth(dag, x, b, depth - 1) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u_ax),
                                p2: Some(u_xb),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
                if let Some(SymNode::AddrVal {
                    base: Some(mul_r),
                    index: None,
                    disp: dr,
                    mask: u64::MAX,
                    ..
                }) = dag.nodes.get(b as usize).copied()
                {
                    if dr == cd {
                        if let Some(SymNode::MulLo {
                            signed: sr,
                            w: Width::W64,
                            a: r_q1,
                            b: r_k,
                        }) = dag.nodes.get(mul_r as usize).copied()
                        {
                            if dag.const_of(r_k) == Some(cd) {
                                let q1_plus_1 = dag.addr_offset(r_q1, 1);
                                let max_q = dag.const_u64(u64::MAX / cd);
                                if let Some(u_q_q1p1) =
                                    self.prove_ule_depth(dag, dq_l, q1_plus_1, depth - 1)
                                {
                                    if let Some(u_q1p1_max) =
                                        self.prove_ule_depth(dag, q1_plus_1, max_q, depth - 1)
                                    {
                                        let mul_q1p1 = dag.mul_lo(Width::W64, sr, q1_plus_1, k_n);
                                        if let Some(u_m) = self.try_emit(
                                            dag,
                                            Constraint::Ule { a, b: mul_q1p1 },
                                            ProofRule::BitwiseShiftMul {
                                                p1: Some(u_q_q1p1),
                                                p2: Some(u_q1p1_max),
                                            },
                                        ) {
                                            if let Some(eq_dist) = self.prove_eq(dag, mul_q1p1, b) {
                                                if let Some(s) = self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_m,
                                                        eq_idx: eq_dist,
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

        // `Const(cl) <= MulLo(y, Const(ck))` via `MulConstMono`:
        // `Ule(Const(q_need), y) && Ule(y, Const(cb)) ==> Ule(MulLo(Const(q_need), kb), y * kb)`
        // when `q_need = cl.div_ceil(ck)` and `cb * ck <= u64::MAX`.
        if depth >= 1 {
            if let (
                Some(cl),
                Some(SymNode::MulLo {
                    signed,
                    w: Width::W64,
                    a: y,
                    b: kb,
                }),
            ) = (dag.const_of(a), dag.nodes.get(b as usize).copied())
            {
                if let Some(ck) = dag.const_of(kb) {
                    if cl > 0 && ck > 1 {
                        let q_need = cl.div_ceil(ck);
                        if let Some(cb) = self.tight_const_max_of(dag, y) {
                            if q_need <= cb && (cb as u128) * (ck as u128) <= (u64::MAX as u128) {
                                let q_n = dag.const_u64(q_need);
                                let cb_n = dag.const_u64(cb);
                                if let (Some(u_lo), Some(u_hi)) = (
                                    self.prove_ule_depth(dag, q_n, y, depth - 1),
                                    self.prove_ule_depth(dag, y, cb_n, depth - 1),
                                ) {
                                    let mul_q = dag.mul_lo(Width::W64, signed, q_n, kb);
                                    if let Some(u_mul) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: mul_q, b },
                                        ProofRule::BitwiseShiftMul {
                                            p1: Some(u_lo),
                                            p2: Some(u_hi),
                                        },
                                    ) {
                                        let q_prod = q_need.wrapping_mul(ck);
                                        let qp_n = dag.const_u64(q_prod);
                                        if let Some(eq_q) = self.try_emit(
                                            dag,
                                            Constraint::Eq { a: mul_q, b: qp_n },
                                            ProofRule::EvalConst {
                                                eq1: None,
                                                eq2: None,
                                                eq3: None,
                                            },
                                        ) {
                                            if let Some(u_qp_b) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a: qp_n, b },
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_mul,
                                                    eq_idx: eq_q,
                                                },
                                            ) {
                                                if cl == q_prod {
                                                    return Some(u_qp_b);
                                                }
                                                if let Some(u_cl_qp) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a, b: qp_n },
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
                                                            p1: Some(u_cl_qp),
                                                            p2: Some(u_qp_b),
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
        }

        // `a <= MulLo(ma, ck) + dq * ck` -> factor RHS via `MulDistribConst` into
        // `a <= MulLo(AddrVal(ma, dq), ck)` (e.g. loop exit range `[0, v_iter * 4 + 4)`).
        if depth >= 1 {
            let m_disp_pair = {
                let (mn, d) = dag.as_base_plus_disp(b);
                if d > 0 {
                    Some((mn, d))
                } else if let Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: ra,
                    b: rb,
                    cf_in: AbsFlagPub::Const(false),
                }) = dag.nodes.get(b as usize).copied()
                {
                    if let Some(d) = dag.const_of(rb).filter(|&d| d > 0) {
                        Some((ra, d))
                    } else if let Some(d) = dag.const_of(ra).filter(|&d| d > 0) {
                        Some((rb, d))
                    } else {
                        None
                    }
                } else {
                    None
                }
            };
            if let Some((m_node, disp)) = m_disp_pair {
                if disp <= 64 {
                    if let Some(SymNode::MulLo {
                        signed,
                        w: Width::W64,
                        a: ma,
                        b: mb,
                    }) = dag.nodes.get(m_node as usize).copied()
                    {
                        if let Some(ck) = dag.const_of(mb) {
                            if ck > 1 && disp % ck == 0 {
                                let dq = disp / ck;
                                let ma_dq = dag.addr_offset(ma, dq);
                                let mul_dq = dag.mul_lo(Width::W64, signed, ma_dq, mb);
                                if let Some(u_mul) = self.prove_ule_depth(dag, a, mul_dq, depth - 1)
                                {
                                    let av = dag.addr_offset(m_node, disp);
                                    if let Some(eq_ma) = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: mul_dq, b: av },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        let eq_tot =
                                            if av == b {
                                                Some(eq_ma)
                                            } else {
                                                self.prove_add_const_eq_addr_offset(
                                                    dag, m_node, disp, av,
                                                )
                                                .and_then(|s| self.emit_eq_sym(dag, s))
                                                .and_then(|s_av_b| {
                                                    self.chain_eq(dag, Some(eq_ma), Some(s_av_b))
                                                })
                                            };
                                        if let Some(eq_idx) = eq_tot {
                                            if let Some(s) = self.try_emit(
                                                dag,
                                                target,
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_mul,
                                                    eq_idx,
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

        // Scaled `AddrVal(base, Some(ix), scale, disp, MAX) <= Const(cr)` when
        // `mb + mix * scale + disp <= cr`.
        if let Some(SymNode::AddrVal {
            base,
            index: Some(ix),
            scale,
            disp,
            mask: u64::MAX,
        }) = dag.nodes.get(a as usize).copied()
        {
            if matches!(scale, 2 | 4 | 8) && depth >= 1 {
                if let Some(cr) = dag.const_of(b) {
                    if let (Some(mb), Some(mix)) = (
                        match base {
                            None => Some(0u64),
                            Some(b0) => self.tight_const_max_of(dag, b0),
                        },
                        self.tight_const_max_of(dag, ix),
                    ) {
                        let scaled_u128 = (mix as u128) * (scale as u128) + (disp as u128);
                        if scaled_u128 <= (u64::MAX as u128)
                            && (mb as u128) + scaled_u128 <= (cr as u128)
                        {
                            let prod_max = mix * (scale as u64);
                            let scaled_ub = scaled_u128 as u64;
                            let scaled = dag.addr_val(None, Some(ix), scale, disp, u64::MAX);
                            let ix0 = dag.addr_offset(ix, 0);
                            let mix_n = dag.const_u64(mix);
                            let sc_n = dag.const_u64(scale as u64);
                            let mul_ix0 = dag.mul_lo(Width::W64, false, ix0, sc_n);
                            let prod_n = dag.const_u64(prod_max);
                            if let Some((u_scaled, sc_ub_n)) = (|| -> Option<(u16, u16)> {
                                let eq_ix0_ix = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: ix0, b: ix },
                                    ProofRule::RingAddrId { aux_node: None },
                                )?;
                                let eq_ix_ix0 = self.emit_eq_sym(dag, eq_ix0_ix)?;
                                let u_ix = self.prove_ule_depth(dag, ix, mix_n, depth - 1)?;
                                let u_ix0 = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: ix0, b: mix_n },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_ix,
                                        eq_idx: eq_ix_ix0,
                                    },
                                )?;
                                let u_mul = self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: mul_ix0,
                                        b: prod_n,
                                    },
                                    ProofRule::BitwiseShiftMul {
                                        p1: Some(u_ix0),
                                        p2: None,
                                    },
                                )?;
                                if disp == 0 {
                                    let eq_sc_mul = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: scaled,
                                            b: mul_ix0,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )?;
                                    let eq_mul_sc = self.emit_eq_sym(dag, eq_sc_mul)?;
                                    let u_sc = self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: scaled,
                                            b: prod_n,
                                        },
                                        ProofRule::SubstConstraint {
                                            c_idx: u_mul,
                                            eq_idx: eq_mul_sc,
                                        },
                                    )?;
                                    Some((u_sc, prod_n))
                                } else {
                                    let d_n = dag.const_u64(disp);
                                    let add_n = dag.alu_val(Width::W64, AluOp::Add, mul_ix0, d_n);
                                    let sc_ub_n = dag.const_u64(scaled_ub);
                                    let u_d = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: d_n, b: d_n },
                                        ProofRule::OrderBasic { p1: None, p2: None },
                                    )?;
                                    let u_add = self.prove_sum_const_pair(
                                        dag, mul_ix0, u_mul, prod_n, d_n, u_d, d_n, sc_ub_n,
                                    )?;
                                    let eq_sc_add = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: scaled,
                                            b: add_n,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )?;
                                    let eq_add_sc = self.emit_eq_sym(dag, eq_sc_add)?;
                                    let u_sc = self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: scaled,
                                            b: sc_ub_n,
                                        },
                                        ProofRule::SubstConstraint {
                                            c_idx: u_add,
                                            eq_idx: eq_add_sc,
                                        },
                                    )?;
                                    Some((u_sc, sc_ub_n))
                                }
                            })() {
                                if let Some(b0) = base {
                                    let mb_n = dag.const_u64(mb);
                                    if let Some(u_b0) =
                                        self.prove_ule_depth(dag, b0, mb_n, depth - 1)
                                    {
                                        let add_b_off =
                                            dag.alu_val(Width::W64, AluOp::Add, b0, scaled);
                                        let tot_n = dag.const_u64(mb + scaled_ub);
                                        if let Some(u_add_tot) = self.prove_sum_const_pair(
                                            dag, b0, u_b0, mb_n, scaled, u_scaled, sc_ub_n, tot_n,
                                        ) {
                                            let u_add_b = if tot_n == b {
                                                Some(u_add_tot)
                                            } else {
                                                self.prove_ule_depth(dag, tot_n, b, 0).and_then(
                                                    |u_tb| {
                                                        self.try_emit(
                                                            dag,
                                                            Constraint::Ule { a: add_b_off, b },
                                                            ProofRule::OrderBasic {
                                                                p1: Some(u_add_tot),
                                                                p2: Some(u_tb),
                                                            },
                                                        )
                                                    },
                                                )
                                            };
                                            if let Some(u_add_b) = u_add_b {
                                                if let Some(eq_a_add) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq { a, b: add_b_off },
                                                    ProofRule::RingAddrId { aux_node: None },
                                                ) {
                                                    if let Some(eq_add_a) =
                                                        self.emit_eq_sym(dag, eq_a_add)
                                                    {
                                                        if let Some(s) = self.try_emit(
                                                            dag,
                                                            target,
                                                            ProofRule::SubstConstraint {
                                                                c_idx: u_add_b,
                                                                eq_idx: eq_add_a,
                                                            },
                                                        ) {
                                                            return Some(s);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                } else if sc_ub_n == b {
                                    return Some(u_scaled);
                                } else if let Some(u_sc_b) =
                                    self.prove_ule_depth(dag, sc_ub_n, b, 0)
                                {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::OrderBasic {
                                            p1: Some(u_scaled),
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

        if let Some(SymNode::AddrVal {
            base: Some(mul_r),
            index: None,
            disp: dr,
            mask: u64::MAX,
            ..
        }) = dag.nodes.get(b as usize).copied()
        {
            if let Some(SymNode::MulLo {
                signed: sr,
                w: Width::W64,
                a: ma,
                b: mb,
            }) = dag.nodes.get(mul_r as usize).copied()
            {
                let cd_opt = if let Some((x, cd)) = dq_of(dag, ma) {
                    if x == a && dag.const_of(mb) == Some(cd) {
                        Some(cd)
                    } else {
                        None
                    }
                } else if let Some((x, cd)) = dq_of(dag, mb) {
                    if x == a && dag.const_of(ma) == Some(cd) {
                        Some(cd)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(cd) = cd_opt {
                    if dr >= cd - 1 {
                        let max_a = dag.const_u64(u64::MAX - dr);
                        if let Some(u_a_max) = self.prove_ule_depth(dag, a, max_a, depth - 1) {
                            let exact_rhs = dag.addr_offset(mul_r, cd - 1);
                            let _ = sr;
                            if let Some(u_euclid) = self.try_emit(
                                dag,
                                Constraint::Ule { a, b: exact_rhs },
                                ProofRule::BitwiseShiftMul {
                                    p1: Some(u_a_max),
                                    p2: None,
                                },
                            ) {
                                if dr == cd - 1 && exact_rhs == b {
                                    return Some(u_euclid);
                                }
                                if let Some(u_step) =
                                    self.prove_ule_depth(dag, exact_rhs, b, depth - 1)
                                {
                                    if let Some(s) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::OrderBasic {
                                            p1: Some(u_euclid),
                                            p2: Some(u_step),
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

        None
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_mullo_le_sym(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        x: u16,
        k_n: u16,
        ck: u64,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ule { a, b };
        let sh = ck.trailing_zeros() as u64;
        let sh_n = dag.const_u64(sh);
        let y = dag.shift_val(Width::W64, ShiftOp::Shr, b, sh_n);
        let u_xy = self.prove_ule_depth(dag, x, y, depth - 1)?;
        let max_y = dag.const_u64(u64::MAX >> sh);
        let u_y_max = self.try_emit(
            dag,
            Constraint::Ule { a: y, b: max_y },
            ProofRule::BitwiseShiftMul { p1: None, p2: None },
        )?;
        let mul_y = dag.mul_lo(Width::W64, false, y, k_n);
        let u_a_muly = self.try_emit(
            dag,
            Constraint::Ule { a, b: mul_y },
            ProofRule::BitwiseShiftMul {
                p1: Some(u_xy),
                p2: Some(u_y_max),
            },
        )?;
        let align_mask = dag.const_u64(!(ck - 1));
        let and_b = dag.alu_val(Width::W64, AluOp::And, b, align_mask);
        let eq_muly_and = self.try_emit(
            dag,
            Constraint::Eq { a: mul_y, b: and_b },
            ProofRule::BitwiseShiftMul { p1: None, p2: None },
        )?;
        let u_a_and = self.try_emit(
            dag,
            Constraint::Ule { a, b: and_b },
            ProofRule::SubstConstraint {
                c_idx: u_a_muly,
                eq_idx: eq_muly_and,
            },
        )?;
        let u_and_b = self.try_emit(
            dag,
            Constraint::Ule { a: and_b, b },
            ProofRule::BitwiseShiftMul { p1: None, p2: None },
        )?;
        self.try_emit(
            dag,
            target,
            ProofRule::OrderBasic {
                p1: Some(u_a_and),
                p2: Some(u_and_b),
            },
        )
    }

    pub(super) fn prove_ule_sym_rhs_and_fallbacks(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ule { a, b };
        if dag.const_of(b).is_none() {
            if let Some(SymNode::MulLo {
                w: Width::W64,
                a: x,
                b: k_n,
                ..
            }) = dag.nodes.get(a as usize).copied()
            {
                if let Some(ck) = dag.const_of(k_n) {
                    if ck.is_power_of_two() && ck > 1 {
                        if let Some(s) = self.prove_mullo_le_sym(dag, a, x, k_n, ck, b, depth) {
                            return Some(s);
                        }
                    }
                }
            }
            if let Some(ca) = dag.const_of(a) {
                if ca > 0 {
                    if depth > 0 {
                        if let Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: bx,
                            b: by,
                            cf_in: AbsFlagPub::Const(false),
                        }) = dag.nodes.get(b as usize).copied()
                        {
                            let split = if let Some(ck) = dag.const_of(bx) {
                                Some((bx, ck, by, true))
                            } else {
                                dag.const_of(by).map(|ck| (by, ck, bx, false))
                            };
                            if let Some((ck_node, ck, sy, ck_is_lhs)) = split {
                                let s0 = self.steps.len();
                                let n0 = dag.nodes.len();
                                if let Some(novf) =
                                    self.prove_no_overflow_add_depth(dag, bx, by, depth - 1)
                                {
                                    if ca <= ck {
                                        if let Some(u_ck_b) = self.try_emit(
                                            dag,
                                            Constraint::Ule { a: ck_node, b },
                                            ProofRule::AddSubOrder {
                                                p1: novf,
                                                p2: None,
                                                p3: None,
                                            },
                                        ) {
                                            if ca == ck && a == ck_node {
                                                return Some(u_ck_b);
                                            }
                                            if let Some(u_ca_ck) =
                                                self.prove_ule_depth(dag, a, ck_node, 0)
                                            {
                                                if let Some(res) = self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::OrderBasic {
                                                        p1: Some(u_ca_ck),
                                                        p2: Some(u_ck_b),
                                                    },
                                                ) {
                                                    return Some(res);
                                                }
                                            }
                                        }
                                    } else {
                                        let rem = ca - ck;
                                        let rem_n = dag.const_u64(rem);
                                        if let (Some(u_rem), Some(u_ck_refl)) = (
                                            self.prove_ule_depth(dag, rem_n, sy, depth - 1),
                                            self.prove_ule_depth(dag, ck_node, ck_node, 0),
                                        ) {
                                            let (c_lhs, c_rhs, u1, u2) = if ck_is_lhs {
                                                (ck_node, rem_n, u_ck_refl, u_rem)
                                            } else {
                                                (rem_n, ck_node, u_rem, u_ck_refl)
                                            };
                                            let c_sum = dag.intern(SymNode::AluVal {
                                                bin_op: AluOp::Add,
                                                w: Width::W64,
                                                a: c_lhs,
                                                b: c_rhs,
                                                cf_in: AbsFlagPub::Const(false),
                                            });
                                            if let Some(u_sum) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a: c_sum, b },
                                                ProofRule::AddSubOrder {
                                                    p1: u1,
                                                    p2: Some(u2),
                                                    p3: Some(novf),
                                                },
                                            ) {
                                                if let Some(eq_c) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq { a: c_sum, b: a },
                                                    ProofRule::EvalConst {
                                                        eq1: None,
                                                        eq2: None,
                                                        eq3: None,
                                                    },
                                                ) {
                                                    if let Some(res) = self.try_emit(
                                                        dag,
                                                        target,
                                                        ProofRule::SubstConstraint {
                                                            c_idx: u_sum,
                                                            eq_idx: eq_c,
                                                        },
                                                    ) {
                                                        return Some(res);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                self.rollback_to(dag, s0, n0);
                            }
                        }
                    }
                    let c0 = dag.const_u64(0);
                    let mut shr_cands: Vec<(u16, u64, u16)> = Vec::new();
                    for (ni, nd) in dag.nodes.iter().copied().enumerate() {
                        if let SymNode::ShiftVal {
                            sh_op: ShiftOp::Shr,
                            w: Width::W64,
                            a: b_shr,
                            cnt,
                        } = nd
                        {
                            let b_shr_ok = b_shr == b
                                || self
                                    .eq_adj
                                    .get(&b)
                                    .is_some_and(|v| v.iter().any(|&(e, _, _)| e == b_shr))
                                || matches!(
                                    dag.nodes.get(b_shr as usize).copied(),
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Sub,
                                        w: Width::W64,
                                        b: sy,
                                        cf_in: AbsFlagPub::Const(false),
                                        ..
                                    }) if self.find_step(&Constraint::Eq { a: sy, b: c0 }).is_some()
                                        || self.find_step(&Constraint::Eq { a: c0, b: sy }).is_some()
                                );
                            if b_shr_ok {
                                if let Some(sh) = dag.const_of(cnt) {
                                    if sh > 0 && sh < 64 {
                                        shr_cands.push((ni as u16, sh, b_shr));
                                    }
                                }
                            }
                        }
                    }
                    for (y, sh, b_shr) in shr_cands {
                        let ck = 1u64 << sh;
                        let needed_q = ca.div_ceil(ck);
                        let Some(prod) = needed_q.checked_mul(ck) else {
                            continue;
                        };
                        let q_n = dag.const_u64(needed_q);
                        let k_n = dag.const_u64(ck);
                        if let Some(u_qy) = self.prove_ule_depth(dag, q_n, y, depth - 1) {
                            let max_y = dag.const_u64(u64::MAX >> sh);
                            if let Some(u_y_max) = self.try_emit(
                                dag,
                                Constraint::Ule { a: y, b: max_y },
                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                            ) {
                                let mul_q = dag.mul_lo(Width::W64, false, q_n, k_n);
                                let mul_y = dag.mul_lo(Width::W64, false, y, k_n);
                                if let Some(u_mq_my) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: mul_q, b: mul_y },
                                    ProofRule::BitwiseShiftMul {
                                        p1: Some(u_qy),
                                        p2: Some(u_y_max),
                                    },
                                ) {
                                    let prod_n = dag.const_u64(prod);
                                    if let Some(eq_mq_prod) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: mul_q,
                                            b: prod_n,
                                        },
                                        ProofRule::EvalConst {
                                            eq1: None,
                                            eq2: None,
                                            eq3: None,
                                        },
                                    ) {
                                        if let Some(u_prod_my) = self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: prod_n,
                                                b: mul_y,
                                            },
                                            ProofRule::SubstConstraint {
                                                c_idx: u_mq_my,
                                                eq_idx: eq_mq_prod,
                                            },
                                        ) {
                                            let align_mask = dag.const_u64(!(ck - 1));
                                            let and_b = dag.alu_val(
                                                Width::W64,
                                                AluOp::And,
                                                b_shr,
                                                align_mask,
                                            );
                                            if let Some(eq_my_and) = self.try_emit(
                                                dag,
                                                Constraint::Eq { a: mul_y, b: and_b },
                                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                            ) {
                                                if let Some(u_prod_and) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule {
                                                        a: prod_n,
                                                        b: and_b,
                                                    },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_prod_my,
                                                        eq_idx: eq_my_and,
                                                    },
                                                ) {
                                                    if let Some(u_and_bshr) = self.try_emit(
                                                        dag,
                                                        Constraint::Ule { a: and_b, b: b_shr },
                                                        ProofRule::BitwiseShiftMul {
                                                            p1: None,
                                                            p2: None,
                                                        },
                                                    ) {
                                                        if let Some(u_prod_bshr) = self.try_emit(
                                                            dag,
                                                            Constraint::Ule {
                                                                a: prod_n,
                                                                b: b_shr,
                                                            },
                                                            ProofRule::OrderBasic {
                                                                p1: Some(u_prod_and),
                                                                p2: Some(u_and_bshr),
                                                            },
                                                        ) {
                                                            let u_prod_b_opt = if b_shr == b {
                                                                Some(u_prod_bshr)
                                                            } else {
                                                                self.prove_ule_depth(
                                                                    dag,
                                                                    b_shr,
                                                                    b,
                                                                    depth - 1,
                                                                )
                                                                .and_then(|u_bshr_b| {
                                                                    self.try_emit(
                                                                        dag,
                                                                        Constraint::Ule {
                                                                            a: prod_n,
                                                                            b,
                                                                        },
                                                                        ProofRule::OrderBasic {
                                                                            p1: Some(u_prod_bshr),
                                                                            p2: Some(u_bshr_b),
                                                                        },
                                                                    )
                                                                })
                                                            };
                                                            if let Some(u_prod_b) = u_prod_b_opt {
                                                                if prod_n == a {
                                                                    return Some(u_prod_b);
                                                                }
                                                                if let Some(u_a_prod) = self
                                                                    .try_emit(
                                                                        dag,
                                                                        Constraint::Ule {
                                                                            a,
                                                                            b: prod_n,
                                                                        },
                                                                        ProofRule::EvalConst {
                                                                            eq1: None,
                                                                            eq2: None,
                                                                            eq3: None,
                                                                        },
                                                                    )
                                                                {
                                                                    if let Some(s) = self.try_emit(
                                                                        dag,
                                                                        target,
                                                                        ProofRule::OrderBasic {
                                                                            p1: Some(u_a_prod),
                                                                            p2: Some(u_prod_b),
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
                        }
                    }
                    // Combine `Ule(c1, b)` + `Ule(c2, b - c1)` => `Ule(c1 + c2, b)` => `Ule(ca, b)` when `ca <= c1 + c2`.
                    let snap_diff = self.steps.len();
                    for idx in 0..snap_diff {
                        if let Constraint::Ule { a: c2_n, b: diff_n } = self.steps[idx].out {
                            let Some(c2) = dag.const_of(c2_n) else {
                                continue;
                            };
                            if c2 == 0 {
                                continue;
                            }
                            let extract_c1 = |dag: &SymDag, n: u16| -> Option<u64> {
                                match dag.nodes.get(n as usize).copied() {
                                    Some(SymNode::AddrVal {
                                        base: Some(xb),
                                        index: None,
                                        disp,
                                        mask: u64::MAX,
                                        ..
                                    }) if xb == b => {
                                        let c1 = 0u64.wrapping_sub(disp);
                                        if c1 > 0 && c1 < (1u64 << 62) {
                                            Some(c1)
                                        } else {
                                            None
                                        }
                                    }
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Sub,
                                        w: Width::W64,
                                        a: xb,
                                        b: c1_node,
                                        cf_in: AbsFlagPub::Const(false),
                                    }) if xb == b => dag.const_of(c1_node).filter(|&c1| c1 > 0),
                                    _ => None,
                                }
                            };
                            let c1_opt = extract_c1(dag, diff_n).or_else(|| {
                                if matches!(
                                    dag.nodes.get(diff_n as usize),
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Sub,
                                        w: Width::W64,
                                        cf_in: AbsFlagPub::Const(false),
                                        ..
                                    })
                                ) {
                                    let (nd, _) = self.normalize_node(dag, diff_n);
                                    if nd != diff_n {
                                        return extract_c1(dag, nd);
                                    }
                                }
                                None
                            });
                            let Some(c1) = c1_opt else {
                                continue;
                            };
                            let Some(sum_c) = c1.checked_add(c2) else {
                                continue;
                            };
                            if ca > sum_c {
                                continue;
                            }
                            let c1_n = dag.const_u64(c1);
                            if let Some(u_c1_b) = self.prove_ule_depth(dag, c1_n, b, depth - 1) {
                                let sub_b_c1 = dag.alu_val(Width::W64, AluOp::Sub, b, c1_n);
                                let u_c2_sub_opt = if diff_n == sub_b_c1 {
                                    Some(idx as u16)
                                } else {
                                    self.prove_eq(dag, diff_n, sub_b_c1).and_then(|eq_d| {
                                        self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: c2_n,
                                                b: sub_b_c1,
                                            },
                                            ProofRule::SubstConstraint {
                                                c_idx: idx as u16,
                                                eq_idx: eq_d,
                                            },
                                        )
                                    })
                                };
                                if let Some(u_c2_sub) = u_c2_sub_opt {
                                    if let Some(no_ovf) = self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd {
                                            a: c1_n,
                                            b: sub_b_c1,
                                        },
                                        ProofRule::AddSubOrder {
                                            p1: u_c1_b,
                                            p2: None,
                                            p3: None,
                                        },
                                    ) {
                                        if let Some(u_c1_c1) =
                                            self.prove_ule_depth(dag, c1_n, c1_n, 0)
                                        {
                                            let lhs_sum =
                                                dag.alu_val(Width::W64, AluOp::Add, c1_n, c2_n);
                                            let rhs_sum =
                                                dag.alu_val(Width::W64, AluOp::Add, c1_n, sub_b_c1);
                                            if let Some(u_sums) = self.try_emit(
                                                dag,
                                                Constraint::Ule {
                                                    a: lhs_sum,
                                                    b: rhs_sum,
                                                },
                                                ProofRule::AddSubOrder {
                                                    p1: u_c1_c1,
                                                    p2: Some(u_c2_sub),
                                                    p3: Some(no_ovf),
                                                },
                                            ) {
                                                let sum_c_n = dag.const_u64(sum_c);
                                                if let (Some(eq_lhs), Some(eq_rhs)) = (
                                                    self.prove_eq(dag, lhs_sum, sum_c_n),
                                                    self.prove_eq(dag, rhs_sum, b),
                                                ) {
                                                    if let Some(u_sumc_b) = self
                                                        .transport_binary_constraint(
                                                            dag,
                                                            u_sums,
                                                            lhs_sum,
                                                            sum_c_n,
                                                            Some(eq_lhs),
                                                            rhs_sum,
                                                            b,
                                                            Some(eq_rhs),
                                                            |p, q| Constraint::Ule { a: p, b: q },
                                                        )
                                                    {
                                                        if sum_c_n == a {
                                                            return Some(u_sumc_b);
                                                        }
                                                        if let Some(u_a_sumc) = self.try_emit(
                                                            dag,
                                                            Constraint::Ule { a, b: sum_c_n },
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
                                                                    p1: Some(u_a_sumc),
                                                                    p2: Some(u_sumc_b),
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
                }
            }
        }

        if let Some(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: sub_b,
            b: sub_x,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        {
            if let Some(ux) = self.prove_ule_depth(dag, sub_x, sub_b, depth - 1) {
                if let Some(u_self) = self.try_emit(
                    dag,
                    Constraint::Ule { a, b: sub_b },
                    ProofRule::AddSubOrder {
                        p1: ux,
                        p2: None,
                        p3: None,
                    },
                ) {
                    if sub_b == b {
                        return Some(u_self);
                    }
                    if let Some(u_bb) = self.prove_ule_depth(dag, sub_b, b, depth - 1) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u_self),
                                p2: Some(u_bb),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }

        if let Some(SymNode::AluVal {
            bin_op: AluOp::And,
            w: Width::W64,
            a: ax,
            b: bx,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        {
            let inner = if dag.const_of(bx).is_some() {
                Some(ax)
            } else if dag.const_of(ax).is_some() {
                Some(bx)
            } else {
                None
            };
            if let Some(ix) = inner {
                let is_ix_divrem = matches!(
                    dag.nodes.get(ix as usize).copied(),
                    Some(SymNode::DivRem { signed: false, .. })
                );
                if is_ix_divrem {
                    if let Some(u_and_ix) = self.try_emit(
                        dag,
                        Constraint::Ule { a, b: ix },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    ) {
                        if let Some(u_ix_b) = self.prove_ule_depth(dag, ix, b, depth) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(u_and_ix),
                                    p2: Some(u_ix_b),
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
        }
        let is_div_rem = matches!(
            dag.nodes.get(a as usize).copied(),
            Some(SymNode::DivRem { signed: false, .. })
        );
        if is_div_rem || self.ult_by_lhs.contains_key(&a) {
            if let Some(cb) = dag.const_of(b) {
                if cb < u64::MAX && self.tight_const_max_of(dag, a).is_some_and(|m| m <= cb) {
                    let cbp1 = dag.const_u64(cb + 1);
                    let ult_d = if is_div_rem { depth.max(2) } else { depth - 1 };
                    if let Some(u_lt) = self.prove_ult_depth(dag, a, cbp1, ult_d) {
                        if let Some(s) = self.emit_ult_const_to_ule_pred(dag, u_lt, a, cbp1, b) {
                            return Some(s);
                        }
                    }
                }
            }
            if is_div_rem {
                if let Some(u_lt) = self.prove_ult_depth(dag, a, b, depth - 1) {
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::OrderBasic {
                            p1: Some(u_lt),
                            p2: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }
        if depth >= 2 {
            if let Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                b: sub_c,
                cf_in: AbsFlagPub::Const(false),
                ..
            }) = dag.nodes.get(a as usize).copied()
            {
                if dag.const_of(sub_c).is_none() {
                    if let Some(cb) = dag.const_of(b) {
                        if cb < u64::MAX {
                            let cbp1 = dag.const_u64(cb + 1);
                            if let Some(u_lt) = self.prove_ult_depth(dag, a, cbp1, depth - 1) {
                                if let Some(s) =
                                    self.emit_ult_const_to_ule_pred(dag, u_lt, a, cbp1, b)
                                {
                                    return Some(s);
                                }
                            }
                        }
                    } else if let Some(u_lt) = self.prove_ult_depth(dag, a, b, depth - 1) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u_lt),
                                p2: None,
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }

        if let Some(SymNode::Ite { t_val, f_val, .. }) = dag.nodes.get(a as usize).copied() {
            for cand in [t_val, f_val] {
                if let Some(u_min) = self.try_emit(
                    dag,
                    Constraint::Ule { a, b: cand },
                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                ) {
                    if cand == b {
                        return Some(u_min);
                    }
                    let next_d = if cand < a { depth } else { depth - 1 };
                    if let Some(u_rest) = self.prove_ule_depth(dag, cand, b, next_d) {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u_min),
                                p2: Some(u_rest),
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
            let sub_d = if dag.const_of(b).is_some() || (t_val < a && f_val < a) {
                depth
            } else {
                depth - 1
            };
            let (first, second, swapped) =
                if dag.const_of(f_val).is_some() && dag.const_of(t_val).is_none() {
                    (f_val, t_val, true)
                } else {
                    (t_val, f_val, false)
                };
            if let Some(sf) = self.prove_ule_depth(dag, first, b, sub_d) {
                if let Some(ss) = self.prove_ule_depth(dag, second, b, sub_d) {
                    let (s1, s2) = if swapped { (ss, sf) } else { (sf, ss) };
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::BitwiseShiftMul {
                            p1: Some(s1),
                            p2: Some(s2),
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }
        if let Some(SymNode::Ite { t_val, f_val, .. }) = dag.nodes.get(b as usize).copied() {
            let sub_d = if dag.const_of(a).is_some() || (t_val < b && f_val < b) {
                depth
            } else {
                depth - 1
            };
            let (first, second, swapped) =
                if dag.const_of(f_val).is_some() && dag.const_of(t_val).is_none() {
                    (f_val, t_val, true)
                } else {
                    (t_val, f_val, false)
                };
            if let Some(sf) = self.prove_ule_depth(dag, a, first, sub_d) {
                if let Some(ss) = self.prove_ule_depth(dag, a, second, sub_d) {
                    let (s1, s2) = if swapped { (ss, sf) } else { (sf, ss) };
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::BitwiseShiftMul {
                            p1: Some(s1),
                            p2: Some(s2),
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }

        if let Some(cm) = dag.const_of(b) {
            let cb = u64::MAX - cm;
            if cb >= 1 && cb < (1u64 << 32) && depth > 0 {
                let cb_n = dag.const_u64(cb);
                if cb == 1 {
                    let ult_a_cands: Vec<u16> =
                        self.ult_by_lhs.get(&a).cloned().unwrap_or_default();
                    for idx in ult_a_cands {
                        if let Constraint::Ult { a: ua, .. } = self.steps[idx as usize].out {
                            if ua == a {
                                if let Some(no_ovf) = self.try_emit(
                                    dag,
                                    Constraint::NoOverflowAdd { a, b: cb_n },
                                    ProofRule::SuccPredOrder {
                                        p_idx: idx,
                                        const_node: cb_n,
                                    },
                                ) {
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
                            }
                        }
                    }
                }
                let ule_a_cands: Vec<u16> = self.ule_by_lhs.get(&a).cloned().unwrap_or_default();
                for idx in ule_a_cands {
                    if let Constraint::Ule { a: ua, b: len_n } = self.steps[idx as usize].out {
                        if ua == a {
                            let rem = dag.alu_val(Width::W64, AluOp::Sub, len_n, a);
                            if let Some(u_cb_rem) = self.prove_ule_depth(dag, cb_n, rem, depth - 1)
                            {
                                if let Some(no_ovf_rem) = self.try_emit(
                                    dag,
                                    Constraint::NoOverflowAdd { a, b: rem },
                                    ProofRule::AddSubOrder {
                                        p1: idx,
                                        p2: None,
                                        p3: None,
                                    },
                                ) {
                                    let u_aa = self.prove_ule_depth(dag, a, a, 0)?;
                                    if let Some(no_ovf_cb) = self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd { a, b: cb_n },
                                        ProofRule::OverflowAndRegion {
                                            p1: no_ovf_rem,
                                            p2: Some(u_aa),
                                            p3: Some(u_cb_rem),
                                            p4: None,
                                        },
                                    ) {
                                        if let Some(s) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::OverflowAndRegion {
                                                p1: no_ovf_cb,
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
                    }
                }
            }
        }

        // Un-flattened `eq_adj` alias fallback: if a flattened `Add(W64)` node `a` equals an
        // `AddrVal(x, disp)` whose base `x` has an explicit `Ule` bound (e.g. `483 = Add(rcx,
        // AddrVal(ids_len, 8))` equals `536 = AddrVal(binders_off, 2)` with `Ule(binders_off,
        // ext_end - 2)`), prove on the alias and transport via `SubstConstraint`.
        if depth > 0
            && matches!(
                dag.nodes.get(a as usize),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    cf_in: AbsFlagPub::Const(false),
                    ..
                })
            )
        {
            if let Some(eq_cands) = self.eq_adj.get(&a).cloned() {
                for (ea, eq_step, forward) in eq_cands {
                    if ea == a {
                        continue;
                    }
                    let alias_bounded = matches!(
                        dag.nodes.get(ea as usize),
                        Some(SymNode::AddrVal {
                            base: Some(x),
                            index: None,
                            disp,
                            mask: u64::MAX,
                            ..
                        }) if *disp > 0 && *disp < 65536 && self.ule_by_lhs.contains_key(x)
                    );
                    if !alias_bounded {
                        continue;
                    }
                    if let Some(u_ea) = self.prove_ule_depth(dag, ea, b, (depth - 1).min(2)) {
                        let eq_ea_a = if forward {
                            self.emit_eq_sym(dag, eq_step)
                        } else {
                            Some(eq_step)
                        };
                        if let Some(eq_ea_a) = eq_ea_a {
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::SubstConstraint {
                                    c_idx: u_ea,
                                    eq_idx: eq_ea_a,
                                },
                            ) {
                                return Some(res);
                            }
                        }
                    }
                }
            }
        }

        if let Some(s) = self.try_prove_rdata_finite(dag, Constraint::Ule { a, b }) {
            return Some(s);
        }

        None
    }
}
