//! Forward-chaining constraint saturation over `ProofCtx`.

use super::{ProofCtx, SymDag, prof};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub fn import_premises_and_saturate(&mut self, dag: &mut SymDag) {
        self.import_premises_and_saturate_from(dag, 0);
    }
    pub fn import_premises_and_saturate_from(&mut self, dag: &mut SymDag, sat_start: usize) {
        let before = self.steps.len();
        let num_assumptions = self.assumptions.len();
        for i in 0..num_assumptions {
            let c = self.assumptions[i];
            let _ = self.try_emit(dag, c, ProofRule::Premise { idx: i as u16 });
        }
        if sat_start < self.steps.len() {
            self.saturate_from(dag, sat_start);
        }
        if self.steps.len() > before {
            self.sat_epoch = self.sat_epoch.wrapping_add(1);
        }
    }
    /// Derive immediate arithmetic consequences from `FlagEq`, `Sub`, `Neg`, and `Ult` steps.
    #[allow(dead_code)]
    pub fn saturate_local(&mut self, dag: &mut SymDag) {
        self.saturate_from(dag, 0);
    }
    pub fn saturate_from(&mut self, dag: &mut SymDag, start_cursor: usize) {
        let _g = prof::Guard::new(&prof::SAT_NS, &prof::SAT_CNT);
        let before_sat = self.steps.len();
        let const_0 = dag.const_u64(0);
        let const_1 = dag.const_u64(1);

        let mut cursor = start_cursor;
        for wave in 0..8 {
            let wave_end = self.steps.len();
            if cursor >= wave_end {
                break;
            }
            if wave >= 4 && wave_end >= 4500 {
                break;
            }
            while cursor < wave_end {
                let p_idx = cursor as u16;
                let cur = self.steps[cursor].out;
                cursor += 1;

                match cur {
                    Constraint::FlagEq { flag_node, val } => {
                        self.derive_from_flag_eq(dag, p_idx, flag_node, val, const_0);
                    }
                    Constraint::Ult { a, b } => {
                        self.derive_wrap_range_bounds(dag, p_idx, cur);
                        if let Some((bx, eq_b_bx)) = self.try_prove_adc_zero_eq(dag, b) {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ult { a, b: bx },
                                ProofRule::SubstConstraint {
                                    c_idx: p_idx,
                                    eq_idx: eq_b_bx,
                                },
                            );
                        }
                        // `Ule(x, y) && Ult(0, Sub(y, x)) ==> Ult(x, y)`
                        if dag.const_of(a) == Some(0) {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: sy,
                                b: sx,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(b as usize).copied()
                            {
                                if let Some(u_xy) =
                                    self.find_step(&Constraint::Ule { a: sx, b: sy })
                                {
                                    if let Some(no_ovf) = self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd { a: sx, b },
                                        ProofRule::AddSubOrder {
                                            p1: u_xy,
                                            p2: None,
                                            p3: None,
                                        },
                                    ) {
                                        let sum_n = dag.alu_val(Width::W64, AluOp::Add, sx, b);
                                        if let Some(ult_sum) = self.try_emit(
                                            dag,
                                            Constraint::Ult { a: sx, b: sum_n },
                                            ProofRule::AddSubOrder {
                                                p1: no_ovf,
                                                p2: Some(p_idx),
                                                p3: None,
                                            },
                                        ) {
                                            if let Some(eq_sum_y) = self.prove_eq(dag, sum_n, sy) {
                                                let _ = self.try_emit(
                                                    dag,
                                                    Constraint::Ult { a: sx, b: sy },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: ult_sum,
                                                        eq_idx: eq_sum_y,
                                                    },
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let (ca, eq_a) = self.normalize_node(dag, a);
                        let (cb, eq_b) = self.normalize_node(dag, b);
                        if ca != a || cb != b {
                            let _ = self.transport_binary_constraint(
                                dag,
                                p_idx,
                                a,
                                ca,
                                eq_a,
                                b,
                                cb,
                                eq_b,
                                |x, y| Constraint::Ult { a: x, b: y },
                            );
                        }
                        if let Some(cb_val) = dag.const_of(b) {
                            if cb_val > 0 {
                                if let Some(cm1) = dag.find(SymNode::Const(cb_val - 1)) {
                                    let ne_opt = self
                                        .find_step(&Constraint::Ne { a, b: cm1 })
                                        .or_else(|| {
                                            let rev =
                                                self.find_step(&Constraint::Ne { a: cm1, b: a })?;
                                            self.try_emit(
                                                dag,
                                                Constraint::Ne { a, b: cm1 },
                                                ProofRule::NeSym { idx: rev },
                                            )
                                        });
                                    if let Some(ne_s) = ne_opt {
                                        if let Some(u_cm1) =
                                            self.emit_ult_const_to_ule_pred(dag, p_idx, a, b, cm1)
                                        {
                                            let _ = self.try_emit(
                                                dag,
                                                Constraint::Ult { a, b: cm1 },
                                                ProofRule::OrderBasic {
                                                    p1: Some(u_cm1),
                                                    p2: Some(ne_s),
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(ca_val) = dag.const_of(a) {
                            if ca_val < u64::MAX {
                                let add1_alu = dag.alu_val(Width::W64, AluOp::Add, a, const_1);
                                if let Some(u_add1) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: add1_alu, b },
                                    ProofRule::SuccPredOrder {
                                        p_idx,
                                        const_node: const_1,
                                    },
                                ) {
                                    let c_next = dag.const_u64(ca_val + 1);
                                    if let Some(eq_add) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: add1_alu,
                                            b: c_next,
                                        },
                                        ProofRule::EvalConst {
                                            eq1: None,
                                            eq2: None,
                                            eq3: None,
                                        },
                                    ) {
                                        if let Some(mut cur_ule) = self.try_emit(
                                            dag,
                                            Constraint::Ule { a: c_next, b },
                                            ProofRule::SubstConstraint {
                                                c_idx: u_add1,
                                                eq_idx: eq_add,
                                            },
                                        ) {
                                            // Chain `Ule(k, b) && Ne(b, k) ==> Ult(k, b) ==> Ule(k + 1, b)`
                                            // within a single saturation wave so unrolled bounded-loop ladders
                                            // (`x != 0, ..., x != 31, x <= 32`) collapse to `x == 32` without
                                            // exhausting the wave cap.
                                            let mut cur_val = ca_val + 1;
                                            let mut cur_node = c_next;
                                            for _ in 0..64 {
                                                if cur_val == u64::MAX {
                                                    break;
                                                }
                                                let ne_opt = self
                                                    .find_step(&Constraint::Ne { a: cur_node, b })
                                                    .or_else(|| {
                                                        let rev =
                                                            self.find_step(&Constraint::Ne {
                                                                a: b,
                                                                b: cur_node,
                                                            })?;
                                                        self.try_emit(
                                                            dag,
                                                            Constraint::Ne { a: cur_node, b },
                                                            ProofRule::NeSym { idx: rev },
                                                        )
                                                    });
                                                let Some(ne_idx) = ne_opt else {
                                                    break;
                                                };
                                                let Some(ult_idx) = self.try_emit(
                                                    dag,
                                                    Constraint::Ult { a: cur_node, b },
                                                    ProofRule::OrderBasic {
                                                        p1: Some(cur_ule),
                                                        p2: Some(ne_idx),
                                                    },
                                                ) else {
                                                    break;
                                                };
                                                let next_add = dag.alu_val(
                                                    Width::W64,
                                                    AluOp::Add,
                                                    cur_node,
                                                    const_1,
                                                );
                                                let Some(u_next_add) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a: next_add, b },
                                                    ProofRule::SuccPredOrder {
                                                        p_idx: ult_idx,
                                                        const_node: const_1,
                                                    },
                                                ) else {
                                                    break;
                                                };
                                                cur_val += 1;
                                                cur_node = dag.const_u64(cur_val);
                                                let Some(eq_next) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq {
                                                        a: next_add,
                                                        b: cur_node,
                                                    },
                                                    ProofRule::EvalConst {
                                                        eq1: None,
                                                        eq2: None,
                                                        eq3: None,
                                                    },
                                                ) else {
                                                    break;
                                                };
                                                let Some(next_ule) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a: cur_node, b },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_next_add,
                                                        eq_idx: eq_next,
                                                    },
                                                ) else {
                                                    break;
                                                };
                                                cur_ule = next_ule;
                                            }
                                            if cur_node != b {
                                                if let Some(rev) =
                                                    self.find_step(&Constraint::Ule {
                                                        a: b,
                                                        b: cur_node,
                                                    })
                                                {
                                                    if let Some(eq_cb) = self.try_emit(
                                                        dag,
                                                        Constraint::Eq { a: cur_node, b },
                                                        ProofRule::OrderBasic {
                                                            p1: Some(cur_ule),
                                                            p2: Some(rev),
                                                        },
                                                    ) {
                                                        let _ = self.emit_eq_sym(dag, eq_cb);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        } else if wave <= 2 && self.steps.len() < 4500 {
                            let _ = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a, b: const_1 },
                                ProofRule::SuccPredOrder {
                                    p_idx,
                                    const_node: const_1,
                                },
                            );
                            let add1_addr = dag.addr_offset(a, 1);
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a: add1_addr, b },
                                ProofRule::SuccPredOrder {
                                    p_idx,
                                    const_node: const_1,
                                },
                            );
                            let add1_alu = dag.alu_val(Width::W64, AluOp::Add, a, const_1);
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a: add1_alu, b },
                                ProofRule::SuccPredOrder {
                                    p_idx,
                                    const_node: const_1,
                                },
                            );
                        } else if self.steps.len() < 4500 {
                            let succ_opt = match dag.nodes.get(a as usize).copied() {
                                Some(SymNode::AddrVal {
                                    base: Some(x),
                                    index: None,
                                    disp,
                                    mask: u64::MAX,
                                    ..
                                }) => {
                                    let next_d = disp.wrapping_add(1);
                                    if next_d == 0 {
                                        Some(x)
                                    } else {
                                        dag.find(SymNode::AddrVal {
                                            base: Some(x),
                                            index: None,
                                            scale: 1,
                                            disp: next_d,
                                            mask: u64::MAX,
                                        })
                                    }
                                }
                                _ => dag.find(SymNode::AddrVal {
                                    base: Some(a),
                                    index: None,
                                    scale: 1,
                                    disp: 1,
                                    mask: u64::MAX,
                                }),
                            };
                            if let Some(succ) = succ_opt {
                                if self.find_step(&Constraint::Ne { a: succ, b }).is_some()
                                    || self.find_step(&Constraint::Ne { a: b, b: succ }).is_some()
                                {
                                    if let Some(u_succ) = self
                                        .emit_succ_pred_ule_lift(dag, p_idx, a, succ, b, const_1)
                                    {
                                        let ne_sb_opt = self
                                            .find_step(&Constraint::Ne { a: succ, b })
                                            .or_else(|| {
                                                let rev = self
                                                    .find_step(&Constraint::Ne { a: b, b: succ })?;
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Ne { a: succ, b },
                                                    ProofRule::NeSym { idx: rev },
                                                )
                                            });
                                        if let Some(ne_sb) = ne_sb_opt {
                                            let _ = self.try_emit(
                                                dag,
                                                Constraint::Ult { a: succ, b },
                                                ProofRule::OrderBasic {
                                                    p1: Some(u_succ),
                                                    p2: Some(ne_sb),
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        let _ = self.try_emit(
                            dag,
                            Constraint::Ule { a, b },
                            ProofRule::OrderBasic {
                                p1: Some(p_idx),
                                p2: None,
                            },
                        );
                        if wave <= 2 && self.steps.len() < 4500 {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ne { a, b },
                                ProofRule::OrderBasic {
                                    p1: Some(p_idx),
                                    p2: None,
                                },
                            );
                        }
                        // `Ult(a, AddrVal(x, -k)) && Ule(k, x) ==> Ult(AddrVal(a, k), x)` (`1 <= k <= 16`)
                        // Restrict to wave <= 1 and non-nested atoms so derived steps never cascade.
                        let (a_root, a_d0) = dag.as_base_plus_disp(a);
                        let a_is_simple = wave <= 1
                            && a_d0 <= 256
                            && matches!(
                                dag.nodes.get(a_root as usize),
                                Some(
                                    SymNode::Var(_)
                                        | SymNode::Const(_)
                                        | SymNode::LoadPub { .. }
                                        | SymNode::AluVal {
                                            bin_op: AluOp::Sub,
                                            ..
                                        }
                                )
                            );
                        if a_is_simple {
                            if let Some(SymNode::AddrVal {
                                base: Some(sx),
                                index: None,
                                disp,
                                mask: u64::MAX,
                                ..
                            }) = dag.nodes.get(b as usize).copied()
                            {
                                let k = 0u64.wrapping_sub(disp);
                                if (1..=16).contains(&k) {
                                    let k_n = dag.const_u64(k);
                                    if let Some(ule_kx) = self.prove_ule_depth(dag, k_n, sx, 1) {
                                        let sub_xk = dag.alu_val(Width::W64, AluOp::Sub, sx, k_n);
                                        if let Some(no_ovf_k_sub) = self.try_emit(
                                            dag,
                                            Constraint::NoOverflowAdd { a: k_n, b: sub_xk },
                                            ProofRule::AddSubOrder {
                                                p1: ule_kx,
                                                p2: None,
                                                p3: None,
                                            },
                                        ) {
                                            let ult_a_sub = if b == sub_xk {
                                                Some(p_idx)
                                            } else {
                                                self.prove_eq(dag, b, sub_xk).and_then(|eq_bs| {
                                                    self.try_emit(
                                                        dag,
                                                        Constraint::Ult { a, b: sub_xk },
                                                        ProofRule::SubstConstraint {
                                                            c_idx: p_idx,
                                                            eq_idx: eq_bs,
                                                        },
                                                    )
                                                })
                                            };
                                            if let (Some(ult_a_sub), Some(u_kk)) =
                                                (ult_a_sub, self.prove_ule_depth(dag, k_n, k_n, 0))
                                            {
                                                if let Some(u_a_sub) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a, b: sub_xk },
                                                    ProofRule::OrderBasic {
                                                        p1: Some(ult_a_sub),
                                                        p2: None,
                                                    },
                                                ) {
                                                    if let Some(no_ovf_ka) = self.try_emit(
                                                        dag,
                                                        Constraint::NoOverflowAdd { a: k_n, b: a },
                                                        ProofRule::OverflowAndRegion {
                                                            p1: no_ovf_k_sub,
                                                            p2: Some(u_kk),
                                                            p3: Some(u_a_sub),
                                                            p4: None,
                                                        },
                                                    ) {
                                                        let _ = self.try_emit(
                                                            dag,
                                                            Constraint::NoOverflowAdd { a, b: k_n },
                                                            ProofRule::OverflowAndRegion {
                                                                p1: no_ovf_ka,
                                                                p2: None,
                                                                p3: None,
                                                                p4: None,
                                                            },
                                                        );
                                                    }
                                                }
                                                let sum_ka =
                                                    dag.alu_val(Width::W64, AluOp::Add, k_n, a);
                                                let sum_ksub = dag.alu_val(
                                                    Width::W64,
                                                    AluOp::Add,
                                                    k_n,
                                                    sub_xk,
                                                );
                                                if let Some(ult_sum) = self.try_emit(
                                                    dag,
                                                    Constraint::Ult {
                                                        a: sum_ka,
                                                        b: sum_ksub,
                                                    },
                                                    ProofRule::AddSubOrder {
                                                        p1: u_kk,
                                                        p2: Some(ult_a_sub),
                                                        p3: Some(no_ovf_k_sub),
                                                    },
                                                ) {
                                                    let a_plus_k = dag
                                                        .addr_offset(a_root, a_d0.wrapping_add(k));
                                                    if let (Some(eq_l), Some(eq_r)) = (
                                                        self.prove_eq(dag, sum_ka, a_plus_k),
                                                        self.prove_eq(dag, sum_ksub, sx),
                                                    ) {
                                                        if let Some(ult_ak_sx) = self
                                                            .transport_binary_constraint(
                                                                dag,
                                                                ult_sum,
                                                                sum_ka,
                                                                a_plus_k,
                                                                Some(eq_l),
                                                                sum_ksub,
                                                                sx,
                                                                Some(eq_r),
                                                                |p, q| Constraint::Ult {
                                                                    a: p,
                                                                    b: q,
                                                                },
                                                            )
                                                        {
                                                            let ub_steps: Vec<(u16, u16)> = self
                                                                .ule_by_lhs
                                                                .get(&sx)
                                                                .map(|v| {
                                                                    v.iter()
                                                                        .copied()
                                                                        .filter_map(|ui| match self
                                                                            .steps
                                                                            [ui as usize]
                                                                            .out
                                                                        {
                                                                            Constraint::Ule {
                                                                                a: ua,
                                                                                b: ub,
                                                                            } if ua == sx
                                                                                && ub != sx =>
                                                                            {
                                                                                Some((ub, ui))
                                                                            }
                                                                            _ => None,
                                                                        })
                                                                        .collect()
                                                                })
                                                                .unwrap_or_default();
                                                            for (ub, ui) in ub_steps {
                                                                let _ = self.try_emit(
                                                                    dag,
                                                                    Constraint::Ult {
                                                                        a: a_plus_k,
                                                                        b: ub,
                                                                    },
                                                                    ProofRule::OrderBasic {
                                                                        p1: Some(ult_ak_sx),
                                                                        p2: Some(ui),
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
                        // `Ult(a, And(w, ax, ay)) ==> Ult(a, ax)` and `Ult(a, ay)` via `AndBound` + `OrderBasic`.
                        if let Some(SymNode::AluVal {
                            bin_op: AluOp::And,
                            a: ax,
                            b: ay,
                            cf_in: AbsFlagPub::Const(false),
                            ..
                        }) = dag.nodes.get(b as usize).copied()
                        {
                            for op in [ax, ay] {
                                if op != a {
                                    if let Some(u_and_op) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: b, b: op },
                                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                    ) {
                                        let _ = self.try_emit(
                                            dag,
                                            Constraint::Ult { a, b: op },
                                            ProofRule::OrderBasic {
                                                p1: Some(p_idx),
                                                p2: Some(u_and_op),
                                            },
                                        );
                                    }
                                }
                            }
                        }
                        // `Ult(0, x & m) ==> Ult(x & !m, x)` via `AndSplitSum` (`m` small mask).
                        if dag.const_of(a) == Some(0) {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::And,
                                w: Width::W64,
                                a: ax,
                                b: am,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(b as usize).copied()
                            {
                                if let Some(cm) = dag.const_of(am) {
                                    if cm >= 1 && cm <= 15 {
                                        let hi_m = dag.const_u64(!cm);
                                        let hi_and = dag.alu_val(Width::W64, AluOp::And, ax, hi_m);
                                        if let Some(no_ovf) = self.try_emit(
                                            dag,
                                            Constraint::NoOverflowAdd { a: hi_and, b },
                                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                        ) {
                                            let sum_n =
                                                dag.alu_val(Width::W64, AluOp::Add, hi_and, b);
                                            if let Some(ult_sum) = self.try_emit(
                                                dag,
                                                Constraint::Ult {
                                                    a: hi_and,
                                                    b: sum_n,
                                                },
                                                ProofRule::AddSubOrder {
                                                    p1: no_ovf,
                                                    p2: Some(p_idx),
                                                    p3: None,
                                                },
                                            ) {
                                                if let Some(eq_sum) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq { a: sum_n, b: ax },
                                                    ProofRule::BitwiseShiftMul {
                                                        p1: None,
                                                        p2: None,
                                                    },
                                                ) {
                                                    let _ = self.try_emit(
                                                        dag,
                                                        Constraint::Ult { a: hi_and, b: ax },
                                                        ProofRule::SubstConstraint {
                                                            c_idx: ult_sum,
                                                            eq_idx: eq_sum,
                                                        },
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(SymNode::Ite { t_val, f_val, .. }) =
                            dag.nodes.get(b as usize).copied()
                        {
                            for arm_n in [t_val, f_val] {
                                if let Some(u_arm) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: b, b: arm_n },
                                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                ) {
                                    let _ = self.try_emit(
                                        dag,
                                        Constraint::Ult { a, b: arm_n },
                                        ProofRule::OrderBasic {
                                            p1: Some(p_idx),
                                            p2: Some(u_arm),
                                        },
                                    );
                                }
                            }
                            let snap = self.steps.len();
                            for idx in 0..snap {
                                if let Constraint::Ule { a: ua, b: dom } = self.steps[idx].out {
                                    if ua == b {
                                        let _ = self.try_emit(
                                            dag,
                                            Constraint::Ult { a, b: dom },
                                            ProofRule::OrderBasic {
                                                p1: Some(p_idx),
                                                p2: Some(idx as u16),
                                            },
                                        );
                                    }
                                }
                            }
                        }
                        // Strict `Ult(a, Sub(sx, sy)) && Ule(sy, sx) ==> Ult(Add(sy, a), sx)`
                        // (e.g. `rbp < out_cap - base_out` with `base_out <= out_cap`
                        //  ==> `base_out + rbp < out_cap`, refuting `(base_out - out_cap) + rbp == 0`).
                        if wave <= 2
                            && self.steps.len() < 3500
                            && a != const_0
                            && matches!(
                                dag.nodes.get(a as usize),
                                Some(SymNode::Var(_) | SymNode::LoadPub { .. })
                            )
                        {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: sx,
                                b: sy,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(b as usize).copied()
                            {
                                if a != sy {
                                    let ule_yx_opt = self
                                        .find_step(&Constraint::Ule { a: sy, b: sx })
                                        .or_else(|| {
                                            if matches!(
                                                dag.nodes.get(sy as usize),
                                                Some(SymNode::Ite { .. })
                                            ) {
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a: sy, b: sx },
                                                    ProofRule::BitwiseShiftMul {
                                                        p1: None,
                                                        p2: None,
                                                    },
                                                )
                                            } else {
                                                None
                                            }
                                        })
                                        .or_else(|| self.prove_ule_depth(dag, sy, sx, 1));
                                    if let Some(ule_yx) = ule_yx_opt {
                                        if let Some(no_ovf_yb) = self.try_emit(
                                            dag,
                                            Constraint::NoOverflowAdd { a: sy, b },
                                            ProofRule::AddSubOrder {
                                                p1: ule_yx,
                                                p2: None,
                                                p3: None,
                                            },
                                        ) {
                                            if let Some(u_yy) = self.prove_ule_depth(dag, sy, sy, 0)
                                            {
                                                let add_ya =
                                                    dag.alu_val(Width::W64, AluOp::Add, sy, a);
                                                let add_yb =
                                                    dag.alu_val(Width::W64, AluOp::Add, sy, b);
                                                if let Some(ult_sum) = self.try_emit(
                                                    dag,
                                                    Constraint::Ult {
                                                        a: add_ya,
                                                        b: add_yb,
                                                    },
                                                    ProofRule::AddSubOrder {
                                                        p1: u_yy,
                                                        p2: Some(p_idx),
                                                        p3: Some(no_ovf_yb),
                                                    },
                                                ) {
                                                    if let Some(eq_yb_x) =
                                                        self.prove_eq(dag, add_yb, sx)
                                                    {
                                                        let _ = self.try_emit(
                                                            dag,
                                                            Constraint::Ult { a: add_ya, b: sx },
                                                            ProofRule::SubstConstraint {
                                                                c_idx: ult_sum,
                                                                eq_idx: eq_yb_x,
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
                        // `DivQuotRemAdd1`: `Ult(MulLo(DivQuot(x, cd), cd), x) && Ule(x, Const(cb))`
                        // `==> Ule(DivQuot(x, cd) + 1, DivQuot(x + (cd - 1), cd))`
                        if let Some(SymNode::MulLo {
                            w: Width::W64,
                            a: m1,
                            b: m2,
                            ..
                        }) = dag.nodes.get(a as usize).copied()
                        {
                            let dq_pair = match (
                                dag.nodes.get(m1 as usize).copied(),
                                dag.nodes.get(m2 as usize).copied(),
                            ) {
                                (
                                    Some(SymNode::DivQuot {
                                        signed: false,
                                        w: Width::W64,
                                        lo,
                                        hi,
                                        div,
                                    }),
                                    Some(SymNode::Const(cd)),
                                ) if lo == b
                                    && dag.const_of(hi) == Some(0)
                                    && dag.const_of(div) == Some(cd)
                                    && cd >= 2 =>
                                {
                                    Some((m1, hi, div, cd))
                                }
                                (
                                    Some(SymNode::Const(cd)),
                                    Some(SymNode::DivQuot {
                                        signed: false,
                                        w: Width::W64,
                                        lo,
                                        hi,
                                        div,
                                    }),
                                ) if lo == b
                                    && dag.const_of(hi) == Some(0)
                                    && dag.const_of(div) == Some(cd)
                                    && cd >= 2 =>
                                {
                                    Some((m2, hi, div, cd))
                                }
                                _ => None,
                            };
                            if let Some((q_n, z_n, d_n, cd)) = dq_pair {
                                let snap = self.steps.len();
                                let mut ule_x_cb_opt: Option<(u16, u64)> = None;
                                for idx in 0..snap {
                                    if let Constraint::Ule { a: ux, b: ucb } = self.steps[idx].out {
                                        if ux == b {
                                            if let Some(cb) = dag.const_of(ucb) {
                                                if cb <= u64::MAX - (cd - 1) {
                                                    ule_x_cb_opt = Some((idx as u16, cb));
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                }
                                if let Some((ule_x_cb, cb)) = ule_x_cb_opt {
                                    let q_p1 = dag.addr_offset(q_n, 1);
                                    let rx = dag.addr_offset(b, cd - 1);
                                    let dq_rx = dag.div_quot(false, Width::W64, rx, z_n, d_n);
                                    if let Some(u_qp1) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: q_p1, b: dq_rx },
                                        ProofRule::BitwiseShiftMul {
                                            p1: Some(p_idx),
                                            p2: Some(ule_x_cb),
                                        },
                                    ) {
                                        // Also bound `q_n <= cb / cd` and `4 * q_n <= (cb / cd) * 4` so `4 * q_n + 4` has `NoOverflowAdd`.
                                        let cb_q0_n = dag.const_u64(cb / cd);
                                        let u_q0_opt = self.try_emit(
                                            dag,
                                            Constraint::Ule { a: q_n, b: cb_q0_n },
                                            ProofRule::BitwiseShiftMul {
                                                p1: Some(ule_x_cb),
                                                p2: None,
                                            },
                                        );
                                        // Lift `q + 1 <= (x + cd - 1) / cd` through `Shl(..., 2)` (`* 4`) if present.
                                        let c2_n = dag.const_u64(2);
                                        let shl_dq =
                                            dag.shift_val(Width::W64, ShiftOp::Shl, dq_rx, c2_n);
                                        let c4_n = dag.const_u64(4);
                                        if let Some(u_q0) = u_q0_opt {
                                            if let Some(cb_m4) = (cb / cd).checked_mul(4) {
                                                let m_q4_tmp =
                                                    dag.mul_lo(Width::W64, false, q_n, c4_n);
                                                let cb_m4_n = dag.const_u64(cb_m4);
                                                let _ = self.try_emit(
                                                    dag,
                                                    Constraint::Ule {
                                                        a: m_q4_tmp,
                                                        b: cb_m4_n,
                                                    },
                                                    ProofRule::BitwiseShiftMul {
                                                        p1: Some(u_q0),
                                                        p2: None,
                                                    },
                                                );
                                            }
                                        }
                                        let cb_rx_n = dag.const_u64(cb + cd - 1);
                                        let cb_q_n = dag.const_u64(cb.div_ceil(cd));
                                        if let Some(u_rx_cb) =
                                            self.prove_ule_depth(dag, rx, cb_rx_n, 2)
                                        {
                                            if let Some(u_dq_cbq) = self.try_emit(
                                                dag,
                                                Constraint::Ule {
                                                    a: dq_rx,
                                                    b: cb_q_n,
                                                },
                                                ProofRule::BitwiseShiftMul {
                                                    p1: Some(u_rx_cb),
                                                    p2: None,
                                                },
                                            ) {
                                                let m_qp1 =
                                                    dag.mul_lo(Width::W64, false, q_p1, c4_n);
                                                let m_dq =
                                                    dag.mul_lo(Width::W64, false, dq_rx, c4_n);
                                                if let Some(u_mul) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a: m_qp1, b: m_dq },
                                                    ProofRule::BitwiseShiftMul {
                                                        p1: Some(u_qp1),
                                                        p2: Some(u_dq_cbq),
                                                    },
                                                ) {
                                                    let m_q4 =
                                                        dag.mul_lo(Width::W64, false, q_n, c4_n);
                                                    let m_q4_p4 = dag.addr_offset(m_q4, 4);
                                                    let eq_l = self.prove_eq(dag, m_qp1, m_q4_p4);
                                                    let eq_r = self.prove_eq(dag, m_dq, shl_dq);
                                                    if eq_l.is_some() && eq_r.is_some() {
                                                        if let Some(u_q4p4_shl) = self
                                                            .transport_binary_constraint(
                                                                dag,
                                                                u_mul,
                                                                m_qp1,
                                                                m_q4_p4,
                                                                eq_l,
                                                                m_dq,
                                                                shl_dq,
                                                                eq_r,
                                                                |p, q| Constraint::Ule {
                                                                    a: p,
                                                                    b: q,
                                                                },
                                                            )
                                                        {
                                                            // Also transport `Ule(4*q + k, shl_dq)` onto `AddrVal(None, Some(q_n), 4, k)` (`k = 1..=4`)
                                                            // since `lea (,%q,4)` keeps `AddrVal(None, Some(q_n), 4, d)`.
                                                            for k in 1u64..=4u64 {
                                                                let ck_n = dag.const_u64(k);
                                                                let alu_q4_pk = dag.alu_val(
                                                                    Width::W64,
                                                                    AluOp::Add,
                                                                    m_q4,
                                                                    ck_n,
                                                                );
                                                                let u_alu_opt = if k == 4 {
                                                                    self.prove_eq(
                                                                        dag, m_q4_p4, alu_q4_pk,
                                                                    )
                                                                    .and_then(|eq_4| {
                                                                        self.try_emit(
                                                                            dag,
                                                                            Constraint::Ule {
                                                                                a: alu_q4_pk,
                                                                                b: shl_dq,
                                                                            },
                                                                            ProofRule::SubstConstraint {
                                                                                c_idx: u_q4p4_shl,
                                                                                eq_idx: eq_4,
                                                                            },
                                                                        )
                                                                    })
                                                                } else {
                                                                    self.prove_ule_depth(
                                                                        dag, alu_q4_pk, m_q4_p4, 3,
                                                                    )
                                                                    .and_then(|u_k4| {
                                                                        self.try_emit(
                                                                            dag,
                                                                            Constraint::Ule {
                                                                                a: alu_q4_pk,
                                                                                b: shl_dq,
                                                                            },
                                                                            ProofRule::OrderBasic {
                                                                                p1: Some(u_k4),
                                                                                p2: Some(
                                                                                    u_q4p4_shl,
                                                                                ),
                                                                            },
                                                                        )
                                                                    })
                                                                };
                                                                if let Some(u_alu) = u_alu_opt {
                                                                    let av_q4_pk = dag.addr_val(
                                                                        None,
                                                                        Some(q_n),
                                                                        4,
                                                                        k,
                                                                        u64::MAX,
                                                                    );
                                                                    if let Some(eq_av) = self
                                                                        .try_emit(
                                                                            dag,
                                                                            Constraint::Eq {
                                                                                a: av_q4_pk,
                                                                                b: alu_q4_pk,
                                                                            },
                                                                            ProofRule::RingAddrId {
                                                                                aux_node: None,
                                                                            },
                                                                        )
                                                                        .and_then(|s| {
                                                                            self.emit_eq_sym(dag, s)
                                                                        })
                                                                    {
                                                                        let _ = self.try_emit(
                                                                            dag,
                                                                            Constraint::Ule {
                                                                                a: av_q4_pk,
                                                                                b: shl_dq,
                                                                            },
                                                                            ProofRule::SubstConstraint {
                                                                                c_idx: u_alu,
                                                                                eq_idx: eq_av,
                                                                            },
                                                                        );
                                                                    }
                                                                }
                                                            }
                                                            // Also derive `Ule(4, shl_dq)` (`0 <= 4*q ==> 4 <= 4*q + 4 <= shl_dq`)
                                                            // for the `src_len < 3` path where `out_idx == 0`.
                                                            if let Some(u_4_q4p4) = self
                                                                .prove_ule_depth(
                                                                    dag, c4_n, m_q4_p4, 2,
                                                                )
                                                            {
                                                                let _ = self.try_emit(
                                                                    dag,
                                                                    Constraint::Ule {
                                                                        a: c4_n,
                                                                        b: shl_dq,
                                                                    },
                                                                    ProofRule::OrderBasic {
                                                                        p1: Some(u_4_q4p4),
                                                                        p2: Some(u_q4p4_shl),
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
                    Constraint::Ule { a, b } => {
                        self.saturate_ule_core(dag, cur, p_idx, a, b, const_0, wave);
                        self.saturate_ule_bounds(dag, p_idx, a, b, const_0, wave);
                    }
                    Constraint::Eq { a, b } => {
                        self.saturate_eq(dag, p_idx, a, b, const_0);
                    }
                    Constraint::Ne { a, b } => {
                        self.saturate_ne(dag, p_idx, a, b, const_0, const_1);
                    }
                    Constraint::Disjoint { b1, l1, b2, l2 } => {
                        let _ = self.try_emit(
                            dag,
                            Constraint::Disjoint {
                                b1: b2,
                                l1: l2,
                                b2: b1,
                                l2: l1,
                            },
                            ProofRule::DisjointRule {
                                p1: p_idx,
                                p2: None,
                                p3: None,
                                p4: None,
                                p5: None,
                            },
                        );
                    }
                    _ => {}
                }
            }
        }
        // Late pass for `Adc(x, 0, Cf(Cmp(x, 1))) == x`: `1 <= x` may only become derivable
        // after multi-wave `FlagEq(Or(setcc, setcc) == 0)` unpacking completes.
        if dag.nodes.iter().any(|nd| {
            matches!(
                nd,
                SymNode::AluVal {
                    bin_op: AluOp::Adc,
                    w: Width::W64,
                    ..
                }
            )
        }) {
            let post_adc_start = self.steps.len();
            let adc_cands: Vec<(u16, Constraint)> = self
                .steps
                .iter()
                .enumerate()
                .filter_map(|(i, st)| match st.out {
                    Constraint::Ult { a, b }
                    | Constraint::Ule { a, b }
                    | Constraint::Ne { a, b }
                        if matches!(
                            dag.nodes.get(a as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Adc,
                                w: Width::W64,
                                ..
                            })
                        ) || matches!(
                            dag.nodes.get(b as usize),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Adc,
                                w: Width::W64,
                                ..
                            })
                        ) =>
                    {
                        Some((i as u16, st.out))
                    }
                    _ => None,
                })
                .collect();
            for (si, c) in adc_cands {
                match c {
                    Constraint::Ult { a, b } => {
                        if let Some((bx, eq_b)) = self.try_prove_adc_zero_eq(dag, b) {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ult { a, b: bx },
                                ProofRule::SubstConstraint {
                                    c_idx: si,
                                    eq_idx: eq_b,
                                },
                            );
                        }
                    }
                    Constraint::Ule { a, b } => {
                        if let Some((bx, eq_b)) = self.try_prove_adc_zero_eq(dag, b) {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a, b: bx },
                                ProofRule::SubstConstraint {
                                    c_idx: si,
                                    eq_idx: eq_b,
                                },
                            );
                        }
                    }
                    Constraint::Ne { a, b } => {
                        if let Some((ax, eq_a)) = self.try_prove_adc_zero_eq(dag, a) {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ne { a: ax, b },
                                ProofRule::SubstConstraint {
                                    c_idx: si,
                                    eq_idx: eq_a,
                                },
                            );
                        }
                        if let Some((bx, eq_b)) = self.try_prove_adc_zero_eq(dag, b) {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ne { a, b: bx },
                                ProofRule::SubstConstraint {
                                    c_idx: si,
                                    eq_idx: eq_b,
                                },
                            );
                        }
                    }
                    _ => {}
                }
            }
            if self.steps.len() > post_adc_start {
                self.saturate_from(dag, post_adc_start);
            }
        }
        if self.steps.len() > before_sat {
            self.sat_epoch = self.sat_epoch.wrapping_add(1);
        }
    }
}
