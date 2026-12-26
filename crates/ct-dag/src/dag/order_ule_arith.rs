//! Base-plus-displacement, bitwise, and sum constant-bound `Ule` tactics.

use super::{ProofCtx, SymDag};
use std::ops::ControlFlow;
use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{AbsBytePub, AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn prove_ule_base_disp_and_bitwise(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        ra: u16,
        da: u64,
        rb: u16,
        db: u64,
        depth: u8,
    ) -> ControlFlow<Option<u16>> {
        let target = Constraint::Ule { a, b };
        if da >= 1 && da <= 64 && (db == 0 || ra != rb) {
            let pred = match dag.nodes.get(a as usize).copied() {
                Some(SymNode::UnaryVal {
                    un_op: UnaryOp::Inc,
                    w: Width::W64,
                    a: inner,
                }) => inner,
                _ if da == 1 => ra,
                _ => dag.addr_offset(ra, da - 1),
            };
            let run_succ = db == 0
                || self.find_step(&Constraint::Ult { a: pred, b }).is_some()
                || self.find_step(&Constraint::Ne { a: pred, b }).is_some()
                || self.find_step(&Constraint::Ne { a: b, b: pred }).is_some();
            let ult_d = depth - 1;
            if run_succ {
                if let Some(ult_s) = self.prove_ult_depth(dag, pred, b, ult_d) {
                    let const_1 = dag.const_u64(1);
                    let add1 = dag.addr_offset(pred, 1);
                    if let Some(s_add1) = self.try_emit(
                        dag,
                        Constraint::Ule { a: add1, b },
                        ProofRule::SuccPredOrder {
                            p_idx: ult_s,
                            const_node: const_1,
                        },
                    ) {
                        if add1 == a {
                            return ControlFlow::Break(Some(s_add1));
                        }
                        if let Some(eq_add1_a) = self.prove_eq(dag, add1, a) {
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::SubstConstraint {
                                    c_idx: s_add1,
                                    eq_idx: eq_add1_a,
                                },
                            ) {
                                return ControlFlow::Break(Some(res));
                            }
                        }
                    }
                }
            }
        }

        if (da > 0 || db > 0) && da < (1u64 << 62) && db < (1u64 << 62) && da <= db {
            if let Some(u_ra_rb) = self.prove_ule_depth(dag, ra, rb, depth - 1) {
                let c_db = dag.const_u64(db);
                if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, rb, c_db, depth - 1) {
                    let c_da = dag.const_u64(da);
                    let Some(u_cd) = self.prove_ule_depth(dag, c_da, c_db, 0) else {
                        return ControlFlow::Break(None);
                    };
                    let a_alu = dag.alu_val(Width::W64, AluOp::Add, ra, c_da);
                    let b_alu = dag.alu_val(Width::W64, AluOp::Add, rb, c_db);
                    if let Some(s_sum) = self.try_emit(
                        dag,
                        Constraint::Ule { a: a_alu, b: b_alu },
                        ProofRule::AddSubOrder {
                            p1: u_ra_rb,
                            p2: Some(u_cd),
                            p3: Some(no_ovf),
                        },
                    ) {
                        let Some(eq_a) = self.prove_eq(dag, a_alu, a) else {
                            return ControlFlow::Break(None);
                        };
                        let Some(eq_b) = self.prove_eq(dag, b_alu, b) else {
                            return ControlFlow::Break(None);
                        };
                        return ControlFlow::Break(self.transport_binary_constraint(
                            dag,
                            s_sum,
                            a_alu,
                            a,
                            Some(eq_a),
                            b_alu,
                            b,
                            Some(eq_b),
                            |x, y| Constraint::Ule { a: x, b: y },
                        ));
                    }
                }
            }
        }

        let (ra_eff, da_eff) = if da > 0 {
            (ra, da)
        } else {
            match dag.nodes.get(a as usize).copied() {
                Some(SymNode::AddrVal {
                    base: Some(sx),
                    index: Some(sy),
                    scale: 1,
                    disp,
                    mask: u64::MAX,
                }) if disp > 0 && disp < (1u64 << 62) => (
                    dag.intern(SymNode::AddrVal {
                        base: Some(sx),
                        index: Some(sy),
                        scale: 1,
                        disp: 0,
                        mask: u64::MAX,
                    }),
                    disp,
                ),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: ax,
                    b: ay,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    let (ux, dx) = dag.as_base_plus_disp(ax);
                    let (uy, dy) = dag.as_base_plus_disp(ay);
                    let dt = dx.wrapping_add(dy);
                    if dt > 0 && dt < (1u64 << 32) {
                        (
                            dag.intern(SymNode::AddrVal {
                                base: Some(ux),
                                index: Some(uy),
                                scale: 1,
                                disp: 0,
                                mask: u64::MAX,
                            }),
                            dt,
                        )
                    } else {
                        (ra, da)
                    }
                }
                _ => (ra, da),
            }
        };
        if da_eff > 0 && da_eff < (1u64 << 62) {
            if let Some(cb_val) = dag.const_of(b) {
                let mut sub_cand: Option<(u16, u64)> = None;
                if depth >= 2 {
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: ax,
                        b: ay,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(a as usize).copied()
                    {
                        let pair_opt = match (dag.const_of(ax), dag.const_of(ay)) {
                            (None, Some(c_wb)) if c_wb > 0 && c_wb <= 8 => Some((ax, ay)),
                            (Some(c_wb), None) if c_wb > 0 && c_wb <= 8 => Some((ay, ax)),
                            _ => None,
                        };
                        if let Some((inner_a, c_wb_n)) = pair_opt {
                            let (ra_in, da_in) = dag.as_base_plus_disp(inner_a);
                            if da_in > 0 && da_in < da_eff && da_in <= cb_val && ra_in == ra_eff {
                                let sub_a = dag.alu_val(Width::W64, AluOp::Add, ra_in, c_wb_n);
                                sub_cand = Some((sub_a, da_in));
                            }
                        }
                    }
                }
                for cand in [Some((ra_eff, da_eff)), sub_cand].into_iter().flatten() {
                    let (ra_part, disp_part) = cand;
                    if disp_part == 0 || disp_part > cb_val {
                        continue;
                    }
                    let rem_val = cb_val - disp_part;
                    let c_rem = dag.const_u64(rem_val);
                    let next_d = if ra_part < a {
                        depth
                    } else {
                        depth.saturating_sub(1)
                    };
                    let Some(u_ra_rem) = self.prove_ule_depth(dag, ra_part, c_rem, next_d) else {
                        continue;
                    };
                    let c_da = dag.const_u64(disp_part);
                    let Some(no_ovf) = self.try_emit(
                        dag,
                        Constraint::NoOverflowAdd { a: c_rem, b: c_da },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) else {
                        continue;
                    };
                    let Some(u_cd) = self.prove_ule_depth(dag, c_da, c_da, 0) else {
                        continue;
                    };
                    let a_alu = dag.alu_val(Width::W64, AluOp::Add, ra_part, c_da);
                    let b_alu = dag.alu_val(Width::W64, AluOp::Add, c_rem, c_da);
                    let Some(s_sum) = self.try_emit(
                        dag,
                        Constraint::Ule { a: a_alu, b: b_alu },
                        ProofRule::AddSubOrder {
                            p1: u_ra_rem,
                            p2: Some(u_cd),
                            p3: Some(no_ovf),
                        },
                    ) else {
                        continue;
                    };
                    if let (Some(eq_a), Some(eq_b)) =
                        (self.prove_eq(dag, a_alu, a), self.prove_eq(dag, b_alu, b))
                    {
                        if let Some(res) = self.transport_binary_constraint(
                            dag,
                            s_sum,
                            a_alu,
                            a,
                            Some(eq_a),
                            b_alu,
                            b,
                            Some(eq_b),
                            |x, y| Constraint::Ule { a: x, b: y },
                        ) {
                            return ControlFlow::Break(Some(res));
                        }
                    }
                }
            } else if db > 0 && da_eff <= db && db < (1u64 << 32) {
                let c_da = dag.const_u64(da_eff);
                let c_db = dag.const_u64(db);
                if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, rb, c_db, depth - 1) {
                    if let Some(u_ra_rb) = self.prove_ule_depth(dag, ra_eff, rb, depth - 1) {
                        if let Some(u_d) = self.prove_ule_depth(dag, c_da, c_db, 0) {
                            let a_alu = dag.alu_val(Width::W64, AluOp::Add, ra_eff, c_da);
                            let b_alu = dag.alu_val(Width::W64, AluOp::Add, rb, c_db);
                            if let Some(s_sum) = self.try_emit(
                                dag,
                                Constraint::Ule { a: a_alu, b: b_alu },
                                ProofRule::AddSubOrder {
                                    p1: u_ra_rb,
                                    p2: Some(u_d),
                                    p3: Some(no_ovf),
                                },
                            ) {
                                let eq_a_opt = self.prove_eq(dag, a_alu, a).or_else(|| {
                                    if let Some(SymNode::AddrVal {
                                        base: Some(sx),
                                        index: Some(sy),
                                        scale: 1,
                                        disp: 0,
                                        mask: u64::MAX,
                                    }) = dag.nodes.get(ra_eff as usize).copied()
                                    {
                                        let av =
                                            dag.addr_val(Some(sx), Some(sy), 1, da_eff, u64::MAX);
                                        let e1 = self.prove_eq(dag, a_alu, av)?;
                                        let e2 = self.prove_eq(dag, av, a)?;
                                        self.chain_eq(dag, Some(e1), Some(e2))
                                    } else {
                                        None
                                    }
                                });
                                if let (Some(eq_a), Some(eq_b)) =
                                    (eq_a_opt, self.prove_eq(dag, b_alu, b))
                                {
                                    if let Some(res) = self.transport_binary_constraint(
                                        dag,
                                        s_sum,
                                        a_alu,
                                        a,
                                        Some(eq_a),
                                        b_alu,
                                        b,
                                        Some(eq_b),
                                        |x, y| Constraint::Ule { a: x, b: y },
                                    ) {
                                        return ControlFlow::Break(Some(res));
                                    }
                                }
                            }
                        }
                    } else if da_eff < db
                        && matches!(dag.nodes.get(ra_eff as usize), Some(SymNode::Ite { .. }))
                    {
                        // `ra_eff + da_eff <= rb + db` via `ra_eff <= rb + (db - da_eff)`:
                        let rem = db - da_eff;
                        let rem_node = dag.addr_offset(rb, rem);
                        if let Some(u_ra_rem) =
                            self.prove_ule_depth(dag, ra_eff, rem_node, depth - 1)
                        {
                            if let Some(no_ovf_rem) =
                                self.prove_no_overflow_add_depth(dag, rem_node, c_da, depth - 1)
                            {
                                if let Some(u_dd) = self.prove_ule_depth(dag, c_da, c_da, 0) {
                                    let a_alu = dag.alu_val(Width::W64, AluOp::Add, ra_eff, c_da);
                                    let b_alu = dag.alu_val(Width::W64, AluOp::Add, rem_node, c_da);
                                    if let Some(s_sum) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: a_alu, b: b_alu },
                                        ProofRule::AddSubOrder {
                                            p1: u_ra_rem,
                                            p2: Some(u_dd),
                                            p3: Some(no_ovf_rem),
                                        },
                                    ) {
                                        if let (Some(eq_a), Some(eq_b)) = (
                                            self.prove_eq(dag, a_alu, a),
                                            self.prove_eq(dag, b_alu, b),
                                        ) {
                                            if let Some(res) = self.transport_binary_constraint(
                                                dag,
                                                s_sum,
                                                a_alu,
                                                a,
                                                Some(eq_a),
                                                b_alu,
                                                b,
                                                Some(eq_b),
                                                |x, y| Constraint::Ule { a: x, b: y },
                                            ) {
                                                return ControlFlow::Break(Some(res));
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

        fn prove_ule_add_rhs(
            ctx: &mut ProofCtx,
            dag: &mut SymDag,
            a: u16,
            x: u16,
            y: u16,
            b: u16,
            depth: u8,
            target: Constraint,
        ) -> Option<u16> {
            if a == x || a == y {
                let no_ovf = ctx.prove_no_overflow_add_depth(dag, x, y, depth.saturating_sub(1))?;
                return ctx.try_emit(
                    dag,
                    target,
                    ProofRule::AddSubOrder {
                        p1: no_ovf,
                        p2: None,
                        p3: None,
                    },
                );
            }
            if depth > 0 {
                for term in [x, y] {
                    if ctx.find_step(&Constraint::Ule { a, b: term }).is_some()
                        || dag.const_of(a).is_some()
                    {
                        let Some(u_a_t) = ctx.prove_ule_depth(dag, a, term, depth - 1) else {
                            continue;
                        };
                        let Some(no_ovf) = ctx.prove_no_overflow_add_depth(dag, x, y, depth - 1)
                        else {
                            continue;
                        };
                        let Some(u_t_b) = ctx.try_emit(
                            dag,
                            Constraint::Ule { a: term, b },
                            ProofRule::AddSubOrder {
                                p1: no_ovf,
                                p2: None,
                                p3: None,
                            },
                        ) else {
                            continue;
                        };
                        if let Some(res) = ctx.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u_a_t),
                                p2: Some(u_t_b),
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
            None
        }
        // `NoOverflowAdd(x, y) ==> Ule(x, Add(x, y))` and `Ule(y, Add(x, y))` via `AddSubOrder`.
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: x,
            b: y,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(b as usize).copied()
        {
            if let Some(res) = prove_ule_add_rhs(self, dag, a, x, y, b, depth, target) {
                return ControlFlow::Break(Some(res));
            }
        }
        if let Some(SymNode::AddrVal {
            base: Some(x),
            index: None,
            disp,
            mask: u64::MAX,
            ..
        }) = dag.nodes.get(b as usize).copied()
        {
            if a == x && disp > 0 && disp < (1u64 << 62) {
                let cd = dag.const_u64(disp);
                if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, x, cd, depth - 1) {
                    let add_xd = dag.alu_val(Width::W64, AluOp::Add, x, cd);
                    if let Some(u_add) = self.try_emit(
                        dag,
                        Constraint::Ule { a: x, b: add_xd },
                        ProofRule::AddSubOrder {
                            p1: no_ovf,
                            p2: None,
                            p3: None,
                        },
                    ) {
                        if let Some(eq_b) = self.prove_eq(dag, add_xd, b) {
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::SubstConstraint {
                                    c_idx: u_add,
                                    eq_idx: eq_b,
                                },
                            ) {
                                return ControlFlow::Break(Some(res));
                            }
                        }
                    }
                }
            } else if disp > 0
                && disp < (1u64 << 62)
                && dag.eval_ground_u64(a).is_some_and(|ca| ca <= disp)
            {
                let cd = dag.const_u64(disp);
                if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, x, cd, depth - 1) {
                    let add_xd = dag.alu_val(Width::W64, AluOp::Add, x, cd);
                    if let Some(u_cd_add) = self.try_emit(
                        dag,
                        Constraint::Ule { a: cd, b: add_xd },
                        ProofRule::AddSubOrder {
                            p1: no_ovf,
                            p2: None,
                            p3: None,
                        },
                    ) {
                        if let Some(eq_b) = self.prove_eq(dag, add_xd, b) {
                            if let Some(u_cd_b) = self.try_emit(
                                dag,
                                Constraint::Ule { a: cd, b },
                                ProofRule::SubstConstraint {
                                    c_idx: u_cd_add,
                                    eq_idx: eq_b,
                                },
                            ) {
                                if a == cd {
                                    return ControlFlow::Break(Some(u_cd_b));
                                }
                                if let Some(u_a_cd) = self.prove_ule_depth(dag, a, cd, 0) {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::OrderBasic {
                                            p1: Some(u_a_cd),
                                            p2: Some(u_cd_b),
                                        },
                                    ) {
                                        return ControlFlow::Break(Some(res));
                                    }
                                }
                            }
                        }
                    }
                }
            } else if disp > 0
                && disp < (1u64 << 62)
                && depth > 0
                && (self.find_step(&Constraint::Ule { a, b: x }).is_some()
                    || dag.const_of(a).is_some()
                    || matches!(
                        (
                            dag.nodes.get(a as usize).copied(),
                            dag.nodes.get(x as usize).copied(),
                        ),
                        (
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: ax,
                                b: ay,
                                cf_in: AbsFlagPub::Const(false),
                            }),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: xx,
                                b: xy,
                                cf_in: AbsFlagPub::Const(false),
                            }),
                        ) if ay == xy || ax == xx
                    ))
            {
                if let Some(u_a_x) = self.prove_ule_depth(dag, a, x, depth - 1) {
                    let u_x_b = self.prove_ule_depth(dag, x, b, depth - 1).or_else(|| {
                        let d_node = dag.const_u64(disp);
                        let sum_xd = dag.alu_val(Width::W64, AluOp::Add, x, d_node);
                        let no_ovf = self.prove_no_overflow_add_depth(dag, x, d_node, depth - 1)?;
                        let u_x_sum = self.try_emit(
                            dag,
                            Constraint::Ule { a: x, b: sum_xd },
                            ProofRule::AddSubOrder {
                                p1: no_ovf,
                                p2: None,
                                p3: None,
                            },
                        )?;
                        let eq_sb = self.prove_eq(dag, sum_xd, b)?;
                        self.try_emit(
                            dag,
                            Constraint::Ule { a: x, b },
                            ProofRule::SubstConstraint {
                                c_idx: u_x_sum,
                                eq_idx: eq_sb,
                            },
                        )
                    });
                    if let Some(u_x_b) = u_x_b {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u_a_x),
                                p2: Some(u_x_b),
                            },
                        ) {
                            return ControlFlow::Break(Some(res));
                        }
                    }
                }
            }
        }
        if let Some(SymNode::AddrVal {
            base: Some(x),
            index: Some(y),
            scale: 1,
            disp,
            mask: u64::MAX,
        }) = dag.nodes.get(b as usize).copied()
        {
            if disp > 0 && disp < (1u64 << 62) {
                fn prove_ule_term_addr_xyd(
                    ctx: &mut ProofCtx,
                    dag: &mut SymDag,
                    term: u16,
                    x: u16,
                    y: u16,
                    disp: u64,
                    b: u16,
                    depth: u8,
                ) -> Option<u16> {
                    let sum_xy = dag.alu_val(Width::W64, AluOp::Add, x, y);
                    let d_node = dag.const_u64(disp);
                    let sum_xyd = dag.alu_val(Width::W64, AluOp::Add, sum_xy, d_node);
                    if let (Some(no_xy), Some(no_d), Some(eq_sb)) = (
                        ctx.prove_no_overflow_add_depth(dag, x, y, depth.saturating_sub(1)),
                        ctx.prove_no_overflow_add_depth(
                            dag,
                            sum_xy,
                            d_node,
                            depth.saturating_sub(1),
                        ),
                        ctx.prove_eq(dag, sum_xyd, b),
                    ) {
                        if let (Some(u_t_xy), Some(u_xy_rhs)) = (
                            ctx.try_emit(
                                dag,
                                Constraint::Ule { a: term, b: sum_xy },
                                ProofRule::AddSubOrder {
                                    p1: no_xy,
                                    p2: None,
                                    p3: None,
                                },
                            ),
                            ctx.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: sum_xy,
                                    b: sum_xyd,
                                },
                                ProofRule::AddSubOrder {
                                    p1: no_d,
                                    p2: None,
                                    p3: None,
                                },
                            ),
                        ) {
                            if let Some(u_t_rhs) = ctx.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: term,
                                    b: sum_xyd,
                                },
                                ProofRule::OrderBasic {
                                    p1: Some(u_t_xy),
                                    p2: Some(u_xy_rhs),
                                },
                            ) {
                                if let Some(res) = ctx.try_emit(
                                    dag,
                                    Constraint::Ule { a: term, b },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_t_rhs,
                                        eq_idx: eq_sb,
                                    },
                                ) {
                                    return Some(res);
                                }
                            }
                        }
                    }
                    for (u, v) in [(x, y), (y, x)] {
                        let vd = dag.addr_offset(v, disp);
                        let sum_uvd = dag.alu_val(Width::W64, AluOp::Add, u, vd);
                        let Some(eq_sb) = ctx.prove_eq(dag, sum_uvd, b) else {
                            continue;
                        };
                        let Some(no_uvd) =
                            ctx.prove_no_overflow_add_depth(dag, u, vd, depth.saturating_sub(1))
                        else {
                            continue;
                        };
                        let u_t_rhs = if term == u {
                            ctx.try_emit(
                                dag,
                                Constraint::Ule { a: u, b: sum_uvd },
                                ProofRule::AddSubOrder {
                                    p1: no_uvd,
                                    p2: None,
                                    p3: None,
                                },
                            )
                        } else {
                            ctx.prove_ule_depth(dag, v, vd, depth.saturating_sub(1))
                                .and_then(|u_v_vd| {
                                    let u_vd_rhs = ctx.try_emit(
                                        dag,
                                        Constraint::Ule { a: vd, b: sum_uvd },
                                        ProofRule::AddSubOrder {
                                            p1: no_uvd,
                                            p2: None,
                                            p3: None,
                                        },
                                    )?;
                                    ctx.try_emit(
                                        dag,
                                        Constraint::Ule { a: v, b: sum_uvd },
                                        ProofRule::OrderBasic {
                                            p1: Some(u_v_vd),
                                            p2: Some(u_vd_rhs),
                                        },
                                    )
                                })
                        };
                        if let Some(u_tr) = u_t_rhs {
                            if let Some(res) = ctx.try_emit(
                                dag,
                                Constraint::Ule { a: term, b },
                                ProofRule::SubstConstraint {
                                    c_idx: u_tr,
                                    eq_idx: eq_sb,
                                },
                            ) {
                                return Some(res);
                            }
                        }
                    }
                    None
                }

                if a == x || a == y {
                    if let Some(res) = prove_ule_term_addr_xyd(self, dag, a, x, y, disp, b, depth) {
                        return ControlFlow::Break(Some(res));
                    }
                } else if depth > 0 {
                    // `AddrVal(matched, da) <= AddrVal(x, y, 1, disp)`:
                    // - if `da <= disp`: `matched + da <= matched + disp <= (matched + disp) + other`
                    // - if `da > disp`: `matched + da = (matched + disp) + (da - disp) <= (matched + disp) + other`
                    //   when `da - disp <= other` and `NoOverflowAdd(matched + disp, other)`.
                    if da < (1u64 << 62) && (ra == x || ra == y) {
                        let (matched, other) = if ra == x { (x, y) } else { (y, x) };
                        let md = dag.addr_offset(matched, disp);
                        let sum_md_other = dag.alu_val(Width::W64, AluOp::Add, md, other);
                        if let (Some(no_md_other), Some(eq_sb)) = (
                            self.prove_no_overflow_add_depth(dag, md, other, depth - 1),
                            self.prove_eq(dag, sum_md_other, b),
                        ) {
                            if da <= disp {
                                if let Some(u_a_md) = self.prove_ule_depth(dag, a, md, depth - 1) {
                                    if let Some(u_md_sum) = self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: md,
                                            b: sum_md_other,
                                        },
                                        ProofRule::AddSubOrder {
                                            p1: no_md_other,
                                            p2: None,
                                            p3: None,
                                        },
                                    ) {
                                        if let Some(u_a_sum) = self.try_emit(
                                            dag,
                                            Constraint::Ule { a, b: sum_md_other },
                                            ProofRule::OrderBasic {
                                                p1: Some(u_a_md),
                                                p2: Some(u_md_sum),
                                            },
                                        ) {
                                            if let Some(res) = self.try_emit(
                                                dag,
                                                target,
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_a_sum,
                                                    eq_idx: eq_sb,
                                                },
                                            ) {
                                                return ControlFlow::Break(Some(res));
                                            }
                                        }
                                    }
                                }
                            } else {
                                let delta = da - disp;
                                let c_delta = dag.const_u64(delta);
                                if let Some(u_delta_other) =
                                    self.prove_ule_depth(dag, c_delta, other, depth - 1)
                                {
                                    if let Some(u_md_md) = self.prove_ule_depth(dag, md, md, 0) {
                                        let lhs_add =
                                            dag.alu_val(Width::W64, AluOp::Add, md, c_delta);
                                        if let Some(u_adds) = self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: lhs_add,
                                                b: sum_md_other,
                                            },
                                            ProofRule::AddSubOrder {
                                                p1: u_md_md,
                                                p2: Some(u_delta_other),
                                                p3: Some(no_md_other),
                                            },
                                        ) {
                                            if let Some(eq_lhs) = self.prove_eq(dag, lhs_add, a) {
                                                if let Some(res) = self.transport_binary_constraint(
                                                    dag,
                                                    u_adds,
                                                    lhs_add,
                                                    a,
                                                    Some(eq_lhs),
                                                    sum_md_other,
                                                    b,
                                                    Some(eq_sb),
                                                    |u, v| Constraint::Ule { a: u, b: v },
                                                ) {
                                                    return ControlFlow::Break(Some(res));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for term in [x, y] {
                        if self.find_step(&Constraint::Ule { a, b: term }).is_some()
                            || (term == x && dag.const_of(a).is_some())
                        {
                            let Some(u_a_t) = self.prove_ule_depth(dag, a, term, depth - 1) else {
                                continue;
                            };
                            let Some(u_t_b) =
                                prove_ule_term_addr_xyd(self, dag, term, x, y, disp, b, depth)
                            else {
                                continue;
                            };
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(u_a_t),
                                    p2: Some(u_t_b),
                                },
                            ) {
                                return ControlFlow::Break(Some(res));
                            }
                        }
                    }
                }
            }
        }
        if let Some(SymNode::AddrVal {
            base: Some(x),
            index: Some(y),
            scale: 1,
            disp: 0,
            mask: u64::MAX,
        }) = dag.nodes.get(b as usize).copied()
        {
            if !(a == x || a == y) {
                if let Some(res) = prove_ule_add_rhs(self, dag, a, x, y, b, depth, target) {
                    return ControlFlow::Break(Some(res));
                }
            }
            if a == x || a == y {
                if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, x, y, depth - 1) {
                    let add_xy = dag.alu_val(Width::W64, AluOp::Add, x, y);
                    if let Some(u_add) = self.try_emit(
                        dag,
                        Constraint::Ule { a, b: add_xy },
                        ProofRule::AddSubOrder {
                            p1: no_ovf,
                            p2: None,
                            p3: None,
                        },
                    ) {
                        if let Some(eq_b) = self.prove_eq(dag, add_xy, b) {
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::SubstConstraint {
                                    c_idx: u_add,
                                    eq_idx: eq_b,
                                },
                            ) {
                                return ControlFlow::Break(Some(res));
                            }
                        }
                    }
                }
            }
        }

        // `ShrMono`: `x <= y ==> (x >> k) <= (y >> k)`.
        if let (
            Some(SymNode::ShiftVal {
                sh_op: ShiftOp::Shr,
                w: Width::W64,
                a: x1,
                cnt: c1,
            }),
            Some(SymNode::ShiftVal {
                sh_op: ShiftOp::Shr,
                w: Width::W64,
                a: y1,
                cnt: c2,
            }),
        ) = (
            dag.nodes.get(a as usize).copied(),
            dag.nodes.get(b as usize).copied(),
        ) {
            if let (Some(k1), Some(k2)) = (dag.const_of(c1), dag.const_of(c2)) {
                if k1 == k2 && k1 > 0 && k1 < 64 {
                    let sub_d = if x1 < a && y1 < b { depth } else { depth - 1 };
                    if let Some(u_xy) = self.prove_ule_depth(dag, x1, y1, sub_d) {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::BitwiseShiftMul {
                                p1: Some(u_xy),
                                p2: None,
                            },
                        ) {
                            return ControlFlow::Break(Some(res));
                        }
                    }
                }
            }
        }
        // `AndBound` transitivity: `And(w, x, y) <= x <= b` or `And(w, x, y) <= y <= b` (for any width `w`),
        // `MinIdiom` W32 (`And(W64, Ite(CondCode(0x2/0x3, Cmp(W32, ...)), t, f), 0xffff_ffff) <= t/f <= b`),
        // and `PackBytes([SymByte(src, 0..k), Const(0)..]) == And(W64, src, mask) <= src <= b`.
        if let Some(SymNode::AluVal {
            bin_op: AluOp::And,
            w: w_and,
            a: ax,
            b: ay,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        {
            if w_and == Width::W64 && dag.const_of(ay) == Some(0xffff_ffffu64) {
                if let Some(SymNode::Ite { t_val, f_val, .. }) = dag.nodes.get(ax as usize).copied()
                {
                    for cand in [t_val, f_val] {
                        if let Some(u_min) = self.try_emit(
                            dag,
                            Constraint::Ule { a, b: cand },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        ) {
                            if cand == b {
                                return ControlFlow::Break(Some(u_min));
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
                                    return ControlFlow::Break(Some(res));
                                }
                            }
                        }
                    }
                }
            }
            for cand in [ax, ay] {
                if cand != b {
                    if let Some(u_and) = self.try_emit(
                        dag,
                        Constraint::Ule { a, b: cand },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    ) {
                        let next_d = if cand < a { depth } else { depth - 1 };
                        if let Some(u_rest) = self.prove_ule_depth(dag, cand, b, next_d) {
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(u_and),
                                    p2: Some(u_rest),
                                },
                            ) {
                                return ControlFlow::Break(Some(res));
                            }
                        }
                    }
                }
            }
        }
        if let Some(SymNode::PackBytes {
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
        }) = dag.nodes.get(a as usize).copied()
        {
            let mask_opt = if matches!(
                (b1, b2, b3),
                (
                    AbsBytePub::Const(0),
                    AbsBytePub::Const(0),
                    AbsBytePub::Const(0)
                )
            ) {
                Some(0xffu64)
            } else if matches!(
                (b1, b2, b3),
                (
                    AbsBytePub::SymByte { node: n1, byte_idx: 1 },
                    AbsBytePub::Const(0),
                    AbsBytePub::Const(0)
                ) if n1 == src
            ) {
                Some(0xffffu64)
            } else if matches!(
                (b1, b2, b3),
                (
                    AbsBytePub::SymByte { node: n1, byte_idx: 1 },
                    AbsBytePub::SymByte { node: n2, byte_idx: 2 },
                    AbsBytePub::SymByte { node: n3, byte_idx: 3 }
                ) if n1 == src && n2 == src && n3 == src
            ) {
                Some(0xffff_ffffu64)
            } else {
                None
            };
            if let Some(mval) = mask_opt {
                let mn = dag.const_u64(mval);
                let and_n = dag.alu_val(Width::W64, AluOp::And, src, mn);
                if let Some(eq_p) = self.prove_eq(dag, and_n, a) {
                    if let Some(bv) = dag.const_of(b) {
                        if mval <= bv {
                            if let Some(u_and_m) = self.try_emit(
                                dag,
                                Constraint::Ule { a: and_n, b: mn },
                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                            ) {
                                if let Some(u_a_m) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b: mn },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_and_m,
                                        eq_idx: eq_p,
                                    },
                                ) {
                                    if mn == b {
                                        return ControlFlow::Break(Some(u_a_m));
                                    }
                                    if let Some(u_m_b) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: mn, b },
                                        ProofRule::OrderBasic { p1: None, p2: None },
                                    ) {
                                        if let Some(res) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::OrderBasic {
                                                p1: Some(u_a_m),
                                                p2: Some(u_m_b),
                                            },
                                        ) {
                                            return ControlFlow::Break(Some(res));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if let Some(u_and) = self.try_emit(
                        dag,
                        Constraint::Ule { a: and_n, b: src },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    ) {
                        if let Some(u_a_src) = self.try_emit(
                            dag,
                            Constraint::Ule { a, b: src },
                            ProofRule::SubstConstraint {
                                c_idx: u_and,
                                eq_idx: eq_p,
                            },
                        ) {
                            if src == b {
                                return ControlFlow::Break(Some(u_a_src));
                            }
                            let next_d = if src < a { depth } else { depth - 1 };
                            if let Some(u_rest) = self.prove_ule_depth(dag, src, b, next_d) {
                                if let Some(res) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::OrderBasic {
                                        p1: Some(u_a_src),
                                        p2: Some(u_rest),
                                    },
                                ) {
                                    return ControlFlow::Break(Some(res));
                                }
                            }
                        }
                    }
                }
            }
        }

        ControlFlow::Continue(())
    }

    pub(super) fn prove_ule_sum_const_bounds(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        rb: u16,
        db: u64,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ule { a, b };
        // `SumConstBound`: `Add(x, y) <= Const(cb)` or `AddrVal(Some(x), Some(y), 1, disp) <= Const(cb)`
        // when known constant upper bounds `x <= cx` and `y <= cy` satisfy `cx + cy + disp <= cb`.
        if let Some(cb_val) = dag.const_of(b) {
            let sum_parts = match dag.nodes.get(a as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: sx,
                    b: sy,
                    cf_in: AbsFlagPub::Const(false),
                }) if dag.const_of(sx).is_none() || dag.const_of(sy).is_none() => {
                    Some((sx, sy, 0u64))
                }
                Some(SymNode::AddrVal {
                    base: Some(sx),
                    index: Some(sy),
                    scale,
                    disp,
                    mask: u64::MAX,
                }) if disp < (1u64 << 48) => {
                    if scale == 1 {
                        Some((sx, sy, disp))
                    } else {
                        let sy_scaled = dag.intern(SymNode::AddrVal {
                            base: None,
                            index: Some(sy),
                            scale,
                            disp,
                            mask: u64::MAX,
                        });
                        Some((sx, sy_scaled, 0u64))
                    }
                }
                _ => None,
            };
            if let Some((sx, sy, disp)) = sum_parts {
                let best_ub =
                    |ctx: &mut Self, dag: &mut SymDag, node: u16| -> Option<(u16, u16, u64)> {
                        if let Some(cv) = dag.const_of(node) {
                            let step = ctx.prove_ule_depth(dag, node, node, 0)?;
                            return Some((step, node, cv));
                        }
                        let mut best: Option<(u16, u16, u64)> = None;
                        if let Some(cands) = ctx.ule_by_lhs.get(&node) {
                            for &idx in cands {
                                if let Constraint::Ule { a: l, b: r } = ctx.steps[idx as usize].out
                                {
                                    if l == node {
                                        if let Some(cv) = dag.const_of(r) {
                                            if best.is_none_or(|(_, _, bv)| cv < bv) {
                                                best = Some((idx, r, cv));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        best
                    };
                if let (Some(mx), Some(my)) = (
                    self.tight_const_max_of(dag, sx),
                    self.tight_const_max_of(dag, sy),
                ) {
                    if (mx as u128) + (my as u128) + (disp as u128) <= (cb_val as u128) {
                        let x_ub = match best_ub(self, dag, sx) {
                            Some((u, cn, cv)) if cv <= mx => Some((u, cn, cv)),
                            _ => {
                                let cn = dag.const_u64(mx);
                                self.prove_ule_depth(dag, sx, cn, depth - 1)
                                    .map(|u| (u, cn, mx))
                            }
                        };
                        let y_ub = match best_ub(self, dag, sy) {
                            Some((u, cn, cv)) if cv <= my => Some((u, cn, cv)),
                            _ => {
                                let cn = dag.const_u64(my);
                                self.prove_ule_depth(dag, sy, cn, depth - 1)
                                    .map(|u| (u, cn, my))
                            }
                        };
                        if let (Some((ux, cx_n, cx)), Some((uy, cy_n, cy))) = (x_ub, y_ub) {
                            if (cx as u128) + (cy as u128) + (disp as u128) <= (cb_val as u128) {
                                if let Some(no_ovf) = self.try_emit(
                                    dag,
                                    Constraint::NoOverflowAdd { a: cx_n, b: cy_n },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                ) {
                                    let a_alu = dag.alu_val(Width::W64, AluOp::Add, sx, sy);
                                    let c_alu = dag.alu_val(Width::W64, AluOp::Add, cx_n, cy_n);
                                    if let Some(s_sum) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: a_alu, b: c_alu },
                                        ProofRule::AddSubOrder {
                                            p1: ux,
                                            p2: Some(uy),
                                            p3: Some(no_ovf),
                                        },
                                    ) {
                                        let sum_c = dag.const_u64(cx + cy);
                                        let eq_c = self.prove_eq(dag, c_alu, sum_c);
                                        if disp == 0 {
                                            let eq_a = if a_alu == a {
                                                None
                                            } else {
                                                self.prove_eq(dag, a_alu, a)
                                            };
                                            if let Some(u_a_sum) = self.transport_binary_constraint(
                                                dag,
                                                s_sum,
                                                a_alu,
                                                a,
                                                eq_a,
                                                c_alu,
                                                sum_c,
                                                eq_c,
                                                |u, v| Constraint::Ule { a: u, b: v },
                                            ) {
                                                if sum_c == b {
                                                    return Some(u_a_sum);
                                                }
                                                if let Some(u_sc_b) =
                                                    self.prove_ule_depth(dag, sum_c, b, 0)
                                                {
                                                    if let Some(res) = self.try_emit(
                                                        dag,
                                                        target,
                                                        ProofRule::OrderBasic {
                                                            p1: Some(u_a_sum),
                                                            p2: Some(u_sc_b),
                                                        },
                                                    ) {
                                                        return Some(res);
                                                    }
                                                }
                                            }
                                        } else if let Some(u_inner) = self
                                            .transport_binary_constraint(
                                                dag,
                                                s_sum,
                                                a_alu,
                                                a_alu,
                                                None,
                                                c_alu,
                                                sum_c,
                                                eq_c,
                                                |u, v| Constraint::Ule { a: u, b: v },
                                            )
                                        {
                                            let cd = dag.const_u64(disp);
                                            if let (Some(u_disp), Some(no_ovf_d)) = (
                                                self.prove_ule_depth(dag, cd, cd, 0),
                                                self.try_emit(
                                                    dag,
                                                    Constraint::NoOverflowAdd { a: sum_c, b: cd },
                                                    ProofRule::EvalConst {
                                                        eq1: None,
                                                        eq2: None,
                                                        eq3: None,
                                                    },
                                                ),
                                            ) {
                                                let outer_alu =
                                                    dag.alu_val(Width::W64, AluOp::Add, a_alu, cd);
                                                let c_outer =
                                                    dag.alu_val(Width::W64, AluOp::Add, sum_c, cd);
                                                if let Some(s_outer) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule {
                                                        a: outer_alu,
                                                        b: c_outer,
                                                    },
                                                    ProofRule::AddSubOrder {
                                                        p1: u_inner,
                                                        p2: Some(u_disp),
                                                        p3: Some(no_ovf_d),
                                                    },
                                                ) {
                                                    let sum_tot = dag.const_u64(cx + cy + disp);
                                                    let eq_ct =
                                                        self.prove_eq(dag, c_outer, sum_tot);
                                                    let eq_at = self.prove_eq(dag, outer_alu, a);
                                                    if let Some(u_a_tot) = self
                                                        .transport_binary_constraint(
                                                            dag,
                                                            s_outer,
                                                            outer_alu,
                                                            a,
                                                            eq_at,
                                                            c_outer,
                                                            sum_tot,
                                                            eq_ct,
                                                            |u, v| Constraint::Ule { a: u, b: v },
                                                        )
                                                    {
                                                        if sum_tot == b {
                                                            return Some(u_a_tot);
                                                        }
                                                        if let Some(u_st_b) =
                                                            self.prove_ule_depth(dag, sum_tot, b, 0)
                                                        {
                                                            if let Some(res) = self.try_emit(
                                                                dag,
                                                                target,
                                                                ProofRule::OrderBasic {
                                                                    p1: Some(u_a_tot),
                                                                    p2: Some(u_st_b),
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
                // Relational `AddMono` fallback when `mx + my + disp > cb_val` (e.g.
                // `ev_rel + tcp_hdr_len + sd <= ev_rel + ip_len + sd <= cb_val` where
                // `tcp_hdr_len <= ip_len` and `ev_rel + ip_len` has a tight bound <= `cb_val - disp`).
                if disp <= cb_val && depth > 0 {
                    let rem_cb = cb_val - disp;
                    let rem_b = if disp == 0 { b } else { dag.const_u64(rem_cb) };
                    for (keep, vary) in [(sx, sy), (sy, sx)] {
                        let cands: Vec<u16> =
                            self.ule_by_lhs.get(&vary).cloned().unwrap_or_default();
                        for u_vary_z in cands {
                            let Constraint::Ule { a: ul, b: z } = self.steps[u_vary_z as usize].out
                            else {
                                continue;
                            };
                            if ul != vary || z == vary || dag.const_of(z).is_some() {
                                continue;
                            }
                            let sum_kz_opt = dag
                                .find(SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: keep,
                                    b: z,
                                    cf_in: AbsFlagPub::Const(false),
                                })
                                .map(|n| (n, false))
                                .or_else(|| {
                                    dag.find(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        a: z,
                                        b: keep,
                                        cf_in: AbsFlagPub::Const(false),
                                    })
                                    .map(|n| (n, true))
                                });
                            let Some((sum_kz, swapped)) = sum_kz_opt else {
                                continue;
                            };
                            if !self
                                .tight_const_max_of(dag, sum_kz)
                                .is_some_and(|m| m <= rem_cb)
                            {
                                continue;
                            }
                            let (o1, o2, p1_pair) = if swapped {
                                (z, keep, (u_vary_z, true))
                            } else {
                                (keep, z, (u_vary_z, false))
                            };
                            let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, o1, o2, 2)
                            else {
                                continue;
                            };
                            let Some(u_kk) = self.prove_ule_depth(dag, keep, keep, 0) else {
                                continue;
                            };
                            let (lhs_alu, p1, p2) = if p1_pair.1 {
                                (
                                    dag.alu_val(Width::W64, AluOp::Add, vary, keep),
                                    p1_pair.0,
                                    u_kk,
                                )
                            } else {
                                (
                                    dag.alu_val(Width::W64, AluOp::Add, keep, vary),
                                    u_kk,
                                    p1_pair.0,
                                )
                            };
                            let Some(u_lhs_kz) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: lhs_alu,
                                    b: sum_kz,
                                },
                                ProofRule::AddSubOrder {
                                    p1,
                                    p2: Some(p2),
                                    p3: Some(no_ovf),
                                },
                            ) else {
                                continue;
                            };
                            let kz_d = if depth <= 1 && self.active_goals.len() < 8 {
                                1
                            } else {
                                depth - 1
                            };
                            let Some(u_kz_rem) = self.prove_ule_depth(dag, sum_kz, rem_b, kz_d)
                            else {
                                continue;
                            };
                            let Some(u_lhs_rem) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: lhs_alu,
                                    b: rem_b,
                                },
                                ProofRule::OrderBasic {
                                    p1: Some(u_lhs_kz),
                                    p2: Some(u_kz_rem),
                                },
                            ) else {
                                continue;
                            };
                            if disp == 0 {
                                if lhs_alu == a {
                                    return Some(u_lhs_rem);
                                }
                                if let Some(eq_lhs_a) = self.prove_eq(dag, lhs_alu, a) {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::SubstConstraint {
                                            c_idx: u_lhs_rem,
                                            eq_idx: eq_lhs_a,
                                        },
                                    ) {
                                        return Some(res);
                                    }
                                }
                            } else {
                                let cd = dag.const_u64(disp);
                                if let (Some(u_dd), Some(no_ovf_d)) = (
                                    self.prove_ule_depth(dag, cd, cd, 0),
                                    self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd { a: rem_b, b: cd },
                                        ProofRule::EvalConst {
                                            eq1: None,
                                            eq2: None,
                                            eq3: None,
                                        },
                                    ),
                                ) {
                                    let outer_alu =
                                        dag.alu_val(Width::W64, AluOp::Add, lhs_alu, cd);
                                    let c_outer = dag.alu_val(Width::W64, AluOp::Add, rem_b, cd);
                                    if let Some(s_outer) = self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: outer_alu,
                                            b: c_outer,
                                        },
                                        ProofRule::AddSubOrder {
                                            p1: u_lhs_rem,
                                            p2: Some(u_dd),
                                            p3: Some(no_ovf_d),
                                        },
                                    ) {
                                        let eq_ct = self.prove_eq(dag, c_outer, b);
                                        let eq_at = self.prove_eq(dag, outer_alu, a);
                                        if let Some(res) = self.transport_binary_constraint(
                                            dag,
                                            s_outer,
                                            outer_alu,
                                            a,
                                            eq_at,
                                            c_outer,
                                            b,
                                            eq_ct,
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
            }
        }

        // `SumConstLowerBound`: `Const(lo) <= Add(x, y)` or `AddrVal(x, y, 1, 0)` (and `Const(lo) <= rb + db`)
        // when known lower bounds `lx <= x`, `ly <= y` and upper bounds `x <= cx`, `y <= cy` guarantee no overflow!
        if let Some(lo_val) = dag.const_of(a) {
            let (rb_eff, db_eff) = if db > 0 {
                (rb, db)
            } else if let Some(SymNode::AddrVal {
                base: Some(sx),
                index: Some(sy),
                scale,
                disp,
                mask: u64::MAX,
            }) = dag.nodes.get(b as usize).copied()
            {
                if disp > 0 && disp < (1u64 << 62) {
                    (
                        dag.intern(SymNode::AddrVal {
                            base: Some(sx),
                            index: Some(sy),
                            scale,
                            disp: 0,
                            mask: u64::MAX,
                        }),
                        disp,
                    )
                } else {
                    (rb, db)
                }
            } else {
                (rb, db)
            };
            if lo_val > 0 && db_eff > 0 && db_eff < (1u64 << 62) {
                let c_db = dag.const_u64(db_eff);
                let next_d = if rb_eff < b { depth } else { depth - 1 };
                if lo_val <= db_eff {
                    // Only apply `lo < db_eff ==> lo <= rb_eff + db_eff` for scalar offsets
                    // (`rb_eff < 2^32`), avoiding spurious `1 <= kernel_ptr + 7` loop bounds.
                    if self
                        .tight_const_max_of(dag, rb_eff)
                        .is_some_and(|m| m < (1u64 << 32) && m <= u64::MAX - db_eff)
                    {
                        if let Some(no_ovf) =
                            self.prove_no_overflow_add_depth(dag, rb_eff, c_db, next_d.max(3))
                        {
                            let b_alu = dag.alu_val(Width::W64, AluOp::Add, rb_eff, c_db);
                            if let (Some(u_a_db), Some(u_db_balu)) = (
                                self.prove_ule_depth(dag, a, c_db, 0),
                                self.try_emit(
                                    dag,
                                    Constraint::Ule { a: c_db, b: b_alu },
                                    ProofRule::AddSubOrder {
                                        p1: no_ovf,
                                        p2: None,
                                        p3: None,
                                    },
                                ),
                            ) {
                                if let Some(u_a_balu) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b: b_alu },
                                    ProofRule::OrderBasic {
                                        p1: Some(u_a_db),
                                        p2: Some(u_db_balu),
                                    },
                                ) {
                                    if b_alu == b {
                                        return Some(u_a_balu);
                                    }
                                    if let Some(eq_b) = self.prove_eq(dag, b_alu, b).or_else(|| {
                                        let mid = dag.addr_offset(rb_eff, db_eff);
                                        let e1 = self.prove_eq(dag, b_alu, mid)?;
                                        let e2 = self.try_emit(
                                            dag,
                                            Constraint::Eq { a: mid, b },
                                            ProofRule::RingAddrId { aux_node: None },
                                        )?;
                                        self.chain_eq(dag, Some(e1), Some(e2))
                                    }) {
                                        if let Some(res) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::SubstConstraint {
                                                c_idx: u_a_balu,
                                                eq_idx: eq_b,
                                            },
                                        ) {
                                            return Some(res);
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else {
                    let rem_lo = lo_val - db_eff;
                    let c_rem = dag.const_u64(rem_lo);
                    if let Some(u_rem_rb) = self.prove_ule_depth(dag, c_rem, rb_eff, next_d) {
                        if let Some(no_ovf) =
                            self.prove_no_overflow_add_depth(dag, rb_eff, c_db, next_d)
                        {
                            if let Some(u_dd) = self.prove_ule_depth(dag, c_db, c_db, 0) {
                                let c_alu = dag.alu_val(Width::W64, AluOp::Add, c_rem, c_db);
                                let b_alu = dag.alu_val(Width::W64, AluOp::Add, rb_eff, c_db);
                                if let Some(s_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: c_alu, b: b_alu },
                                    ProofRule::AddSubOrder {
                                        p1: u_rem_rb,
                                        p2: Some(u_dd),
                                        p3: Some(no_ovf),
                                    },
                                ) {
                                    let eq_a = self.prove_eq(dag, c_alu, a);
                                    let eq_b = if b_alu == b {
                                        None
                                    } else {
                                        self.prove_eq(dag, b_alu, b).or_else(|| {
                                            let mid = dag.addr_offset(rb_eff, db_eff);
                                            let e1 = self.prove_eq(dag, b_alu, mid)?;
                                            let e2 = self.try_emit(
                                                dag,
                                                Constraint::Eq { a: mid, b },
                                                ProofRule::RingAddrId { aux_node: None },
                                            )?;
                                            self.chain_eq(dag, Some(e1), Some(e2))
                                        })
                                    };
                                    if let Some(res) = self.transport_binary_constraint(
                                        dag,
                                        s_sum,
                                        c_alu,
                                        a,
                                        eq_a,
                                        b_alu,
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
            let sum_pair = match dag.nodes.get(b as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: sx,
                    b: sy,
                    cf_in: AbsFlagPub::Const(false),
                }) if dag.const_of(sx).is_none() && dag.const_of(sy).is_none() => Some((sx, sy)),
                Some(SymNode::AddrVal {
                    base: Some(sx),
                    index: Some(sy),
                    scale: 1,
                    disp: 0,
                    mask: u64::MAX,
                }) => Some((sx, sy)),
                _ => None,
            };
            if let Some((sx, sy)) = sum_pair {
                let best_lb = |ctx: &Self, node: u16| -> Option<(u16, u16, u64)> {
                    let mut best: Option<(u16, u16, u64)> = None;
                    if let Some(cands) = ctx.ule_by_rhs.get(&node) {
                        for &idx in cands {
                            if let Constraint::Ule { a: l, b: r } = ctx.steps[idx as usize].out {
                                if r == node {
                                    if let Some(cv) = dag.const_of(l) {
                                        if best.is_none_or(|(_, _, bv)| cv > bv) {
                                            best = Some((idx, l, cv));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    best
                };
                let lb_x = best_lb(self, sx);
                let lb_y = best_lb(self, sy);
                let lx_v = lb_x.map_or(0u64, |(_, _, v)| v);
                let ly_v = lb_y.map_or(0u64, |(_, _, v)| v);
                if (lb_x.is_some() || lb_y.is_some())
                    && (lx_v as u128) + (ly_v as u128) >= (lo_val as u128)
                    && (lx_v as u128) + (ly_v as u128) <= (u64::MAX as u128)
                {
                    let no_ovf_d = if sx < b && sy < b {
                        depth.max(1)
                    } else {
                        depth.saturating_sub(1)
                    };
                    if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, sx, sy, no_ovf_d) {
                        let zero_n = dag.const_u64(0);
                        let ux_opt = lb_x.or_else(|| {
                            self.try_emit(
                                dag,
                                Constraint::Ule { a: zero_n, b: sx },
                                ProofRule::OrderBasic { p1: None, p2: None },
                            )
                            .map(|u| (u, zero_n, 0))
                        });
                        let uy_opt = lb_y.or_else(|| {
                            self.try_emit(
                                dag,
                                Constraint::Ule { a: zero_n, b: sy },
                                ProofRule::OrderBasic { p1: None, p2: None },
                            )
                            .map(|u| (u, zero_n, 0))
                        });
                        if let (Some((ux, lx_n, lx)), Some((uy, ly_n, ly))) = (ux_opt, uy_opt) {
                            let l_alu = dag.alu_val(Width::W64, AluOp::Add, lx_n, ly_n);
                            let b_alu = dag.alu_val(Width::W64, AluOp::Add, sx, sy);
                            if let Some(s_sum) = self.try_emit(
                                dag,
                                Constraint::Ule { a: l_alu, b: b_alu },
                                ProofRule::AddSubOrder {
                                    p1: ux,
                                    p2: Some(uy),
                                    p3: Some(no_ovf),
                                },
                            ) {
                                let sum_l = dag.const_u64(lx + ly);
                                let eq_l = self.prove_eq(dag, l_alu, sum_l);
                                let eq_b = if b_alu == b {
                                    None
                                } else {
                                    self.prove_eq(dag, b_alu, b)
                                };
                                if let Some(u_sum_b) = self.transport_binary_constraint(
                                    dag,
                                    s_sum,
                                    l_alu,
                                    sum_l,
                                    eq_l,
                                    b_alu,
                                    b,
                                    eq_b,
                                    |u, v| Constraint::Ule { a: u, b: v },
                                ) {
                                    if sum_l == a {
                                        return Some(u_sum_b);
                                    }
                                    if let Some(u_a_sl) = self.prove_ule_depth(dag, a, sum_l, 0) {
                                        if let Some(res) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::OrderBasic {
                                                p1: Some(u_a_sl),
                                                p2: Some(u_sum_b),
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
            // `AndMaskLowerBound`: `Const(lo) <= And(W64, x, Const(!m))` when `Const(lo + m) <= x`
            // (for small mask `m = !cm`, e.g., `m = 3` for `!3` / 4-byte alignment):
            //   1. `NoOverflowAdd(lo, m)` && `Ule(lo + m, x)` ==> `Ule(lo, x - m)` (`AddLeToLeSub`)
            //   2. `Ule(x & m, m)` (`AndBound`) && `Ule(m, x)` ==> `Ule(x - m, x - (x & m))` (`SubAntiMono`)
            //   3. `(x & !m) + (x & m) == x` (`AndSplitSum`) ==> `x - (x & m) == x & !m`
            if lo_val > 0 {
                if let Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64,
                    a: x,
                    b: cm_n,
                    cf_in: AbsFlagPub::Const(false),
                }) = dag.nodes.get(b as usize).copied()
                {
                    if let Some(cm) = dag.const_of(cm_n) {
                        let m = !cm;
                        if m > 0 && m < (1u64 << 32) {
                            // Tight power-of-two alignment lower bound: when `m = (1 << sh) - 1`,
                            // `(x & !m) >= lo_val` holds iff `x >= aligned_lo = (lo_val + m) & !m`
                            // (e.g. `8 <= x ==> 8 <= (x & !7)` without needing `15 <= x`!).
                            if (m & (m + 1)) == 0 {
                                let sh = m.trailing_ones() as u64;
                                if let Some(aligned_lo) = lo_val.checked_add(m).map(|v| v & !m) {
                                    let al_n = dag.const_u64(aligned_lo);
                                    let next_d = if x < b { depth } else { depth - 1 };
                                    if let Some(u_al_x) = self.prove_ule_depth(dag, al_n, x, next_d)
                                    {
                                        let q = aligned_lo >> sh;
                                        let ck = 1u64 << sh;
                                        let q_n = dag.const_u64(q);
                                        let sh_n = dag.const_u64(sh);
                                        let k_n = dag.const_u64(ck);
                                        let shr_x =
                                            dag.shift_val(Width::W64, ShiftOp::Shr, x, sh_n);
                                        let max_shr = dag.const_u64(u64::MAX >> sh);
                                        if let (Some(u_q_shr), Some(u_shr_max)) = (
                                            self.try_emit(
                                                dag,
                                                Constraint::Ule { a: q_n, b: shr_x },
                                                ProofRule::BitwiseShiftMul {
                                                    p1: Some(u_al_x),
                                                    p2: None,
                                                },
                                            ),
                                            self.try_emit(
                                                dag,
                                                Constraint::Ule {
                                                    a: shr_x,
                                                    b: max_shr,
                                                },
                                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                            ),
                                        ) {
                                            let mul_q = dag.mul_lo(Width::W64, false, q_n, k_n);
                                            let mul_shr = dag.mul_lo(Width::W64, false, shr_x, k_n);
                                            if let (Some(u_mq_ms), Some(eq_mq_al), Some(eq_ms_b)) = (
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Ule {
                                                        a: mul_q,
                                                        b: mul_shr,
                                                    },
                                                    ProofRule::BitwiseShiftMul {
                                                        p1: Some(u_q_shr),
                                                        p2: Some(u_shr_max),
                                                    },
                                                ),
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Eq { a: mul_q, b: al_n },
                                                    ProofRule::EvalConst {
                                                        eq1: None,
                                                        eq2: None,
                                                        eq3: None,
                                                    },
                                                ),
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Eq { a: mul_shr, b },
                                                    ProofRule::BitwiseShiftMul {
                                                        p1: None,
                                                        p2: None,
                                                    },
                                                ),
                                            ) {
                                                if let Some(u_al_b) = self
                                                    .transport_binary_constraint(
                                                        dag,
                                                        u_mq_ms,
                                                        mul_q,
                                                        al_n,
                                                        Some(eq_mq_al),
                                                        mul_shr,
                                                        b,
                                                        Some(eq_ms_b),
                                                        |p, q| Constraint::Ule { a: p, b: q },
                                                    )
                                                {
                                                    if aligned_lo == lo_val {
                                                        return Some(u_al_b);
                                                    }
                                                    if let Some(u_lo_al) = self.try_emit(
                                                        dag,
                                                        Constraint::Ule { a, b: al_n },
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
                                                                p1: Some(u_lo_al),
                                                                p2: Some(u_al_b),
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
                            if let Some(lo_plus_m) = lo_val.checked_add(m) {
                                let c_lm = dag.const_u64(lo_plus_m);
                                let next_d = if x < b { depth } else { depth - 1 };
                                if let Some(u_lm_x) = self.prove_ule_depth(dag, c_lm, x, next_d) {
                                    let c_m = dag.const_u64(m);
                                    let sum_lm = dag.alu_val(Width::W64, AluOp::Add, a, c_m);
                                    if let (Some(no_ovf), Some(eq_sum), Some(u_m_lm)) = (
                                        self.try_emit(
                                            dag,
                                            Constraint::NoOverflowAdd { a, b: c_m },
                                            ProofRule::EvalConst {
                                                eq1: None,
                                                eq2: None,
                                                eq3: None,
                                            },
                                        ),
                                        self.prove_eq(dag, c_lm, sum_lm),
                                        self.try_emit(
                                            dag,
                                            Constraint::Ule { a: c_m, b: c_lm },
                                            ProofRule::EvalConst {
                                                eq1: None,
                                                eq2: None,
                                                eq3: None,
                                            },
                                        ),
                                    ) {
                                        let sub_xm = dag.alu_val(Width::W64, AluOp::Sub, x, c_m);
                                        let x_and_m = dag.alu_val(Width::W64, AluOp::And, x, c_m);
                                        let sub_x_xam =
                                            dag.alu_val(Width::W64, AluOp::Sub, x, x_and_m);
                                        let sum_split =
                                            dag.alu_val(Width::W64, AluOp::Add, b, x_and_m);
                                        let sub_sum =
                                            dag.alu_val(Width::W64, AluOp::Sub, sum_split, x_and_m);
                                        if let (
                                            Some(u_sum_x),
                                            Some(u_m_x),
                                            Some(u_xam_m),
                                            Some(eq_split),
                                            Some(eq_sub_b),
                                        ) = (
                                            self.try_emit(
                                                dag,
                                                Constraint::Ule { a: sum_lm, b: x },
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_lm_x,
                                                    eq_idx: eq_sum,
                                                },
                                            ),
                                            self.try_emit(
                                                dag,
                                                Constraint::Ule { a: c_m, b: x },
                                                ProofRule::OrderBasic {
                                                    p1: Some(u_m_lm),
                                                    p2: Some(u_lm_x),
                                                },
                                            ),
                                            self.try_emit(
                                                dag,
                                                Constraint::Ule { a: x_and_m, b: c_m },
                                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                            ),
                                            self.try_emit(
                                                dag,
                                                Constraint::Eq { a: sum_split, b: x },
                                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                            ),
                                            self.prove_eq(dag, sub_sum, b),
                                        ) {
                                            if let (
                                                Some(u_lo_subxm),
                                                Some(u_subxm_subxam),
                                                Some(eq_split_sym),
                                            ) = (
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a, b: sub_xm },
                                                    ProofRule::AddSubOrder {
                                                        p1: no_ovf,
                                                        p2: Some(u_sum_x),
                                                        p3: None,
                                                    },
                                                ),
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Ule {
                                                        a: sub_xm,
                                                        b: sub_x_xam,
                                                    },
                                                    ProofRule::AddSubOrder {
                                                        p1: u_xam_m,
                                                        p2: Some(u_m_x),
                                                        p3: None,
                                                    },
                                                ),
                                                self.emit_eq_sym(dag, eq_split),
                                            ) {
                                                if let Some(eq_cong) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq {
                                                        a: sub_x_xam,
                                                        b: sub_sum,
                                                    },
                                                    ProofRule::Congruence {
                                                        eq1: Some(eq_split_sym),
                                                        eq2: None,
                                                        eq3: None,
                                                        feq: None,
                                                    },
                                                ) {
                                                    if let Some(eq_subxam_b) = self.try_emit(
                                                        dag,
                                                        Constraint::Eq { a: sub_x_xam, b },
                                                        ProofRule::EqTrans {
                                                            idx1: eq_cong,
                                                            idx2: eq_sub_b,
                                                        },
                                                    ) {
                                                        if let Some(u_subxm_b) = self.try_emit(
                                                            dag,
                                                            Constraint::Ule { a: sub_xm, b },
                                                            ProofRule::SubstConstraint {
                                                                c_idx: u_subxm_subxam,
                                                                eq_idx: eq_subxam_b,
                                                            },
                                                        ) {
                                                            if let Some(res) = self.try_emit(
                                                                dag,
                                                                target,
                                                                ProofRule::OrderBasic {
                                                                    p1: Some(u_lo_subxm),
                                                                    p2: Some(u_subxm_b),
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
                // `ShrLowerBound`: `Ule(Const(lo << ck), y) ==> Ule(Const(lo), ShiftVal(Shr, W64, y, Const(ck)))`
                if let Some(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shr,
                    w: Width::W64,
                    a: y,
                    cnt,
                }) = dag.nodes.get(b as usize).copied()
                {
                    if let Some(ck) = dag.const_of(cnt) {
                        if ck > 0 && ck < 64 && lo_val <= (u64::MAX >> ck) {
                            let cb = lo_val << ck;
                            let c_cb = dag.const_u64(cb);
                            let next_d = if y < b { depth } else { depth - 1 };
                            if let Some(u_cb_y) = self.prove_ule_depth(dag, c_cb, y, next_d) {
                                if let Some(res) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::BitwiseShiftMul {
                                        p1: Some(u_cb_y),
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

        let (lb_base, lb_disp) = if db > 0 && db < (1u64 << 62) {
            (Some(rb), db)
        } else {
            match dag.nodes.get(b as usize).copied() {
                Some(SymNode::AddrVal {
                    base: None,
                    index: Some(ix),
                    scale,
                    disp,
                    mask: u64::MAX,
                }) if disp > 0 && disp < (1u64 << 62) => {
                    let sc_n = dag.const_u64(scale as u64);
                    let m = if scale == 1 {
                        ix
                    } else {
                        dag.mul_lo(Width::W64, false, ix, sc_n)
                    };
                    (Some(m), disp)
                }
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: ba,
                    b: bb,
                    cf_in: AbsFlagPub::Const(false),
                }) => match (dag.const_of(ba), dag.const_of(bb)) {
                    (Some(c), None) if c > 0 && c < (1u64 << 62) => (Some(bb), c),
                    (None, Some(c)) if c > 0 && c < (1u64 << 62) => (Some(ba), c),
                    _ => (None, 0),
                },
                _ => (None, 0),
            }
        };
        if let Some(rb_eff) = lb_base {
            if let Some(ca_val) = dag.const_of(a) {
                if ca_val <= lb_disp {
                    let c_db = dag.const_u64(lb_disp);
                    if let Some(no_ovf) =
                        self.prove_no_overflow_add_depth(dag, rb_eff, c_db, depth - 1)
                    {
                        let b_alu = dag.alu_val(Width::W64, AluOp::Add, rb_eff, c_db);
                        if let Some(u_db_balu) = self.try_emit(
                            dag,
                            Constraint::Ule { a: c_db, b: b_alu },
                            ProofRule::AddSubOrder {
                                p1: no_ovf,
                                p2: None,
                                p3: None,
                            },
                        ) {
                            let u_db_b_opt = if b_alu == b {
                                Some(u_db_balu)
                            } else {
                                self.prove_eq(dag, b_alu, b).and_then(|eq_b| {
                                    self.try_emit(
                                        dag,
                                        Constraint::Ule { a: c_db, b },
                                        ProofRule::SubstConstraint {
                                            c_idx: u_db_balu,
                                            eq_idx: eq_b,
                                        },
                                    )
                                })
                            };
                            if let Some(u_db_b) = u_db_b_opt {
                                if a == c_db {
                                    return Some(u_db_b);
                                }
                                if let Some(u_a_db) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b: c_db },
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
                                            p1: Some(u_a_db),
                                            p2: Some(u_db_b),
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
}
