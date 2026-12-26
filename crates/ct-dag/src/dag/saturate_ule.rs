//! Forward-chaining saturation for `Ule` constraints (antisymmetry, subtraction/offset shifts, `Ite`).

use super::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn saturate_ule_core(
        &mut self,
        dag: &mut SymDag,
        cur: Constraint,
        p_idx: u16,
        a: u16,
        b: u16,
        const_0: u16,
        wave: usize,
    ) {
        self.derive_wrap_range_bounds(dag, p_idx, cur);
        // Antisymmetry: `Ule(a, b) && Ule(b, a) ==> Eq(a, b)`
        if a != b {
            if let Some(rev) = self.find_step(&Constraint::Ule { a: b, b: a }) {
                let _ = self.try_emit(
                    dag,
                    Constraint::Eq { a, b },
                    ProofRule::OrderBasic {
                        p1: Some(p_idx),
                        p2: Some(rev),
                    },
                );
            }
        }
        // Reverse wave-order `Ule(y, x) && Ule(c, Sub(x, y)) ==> Ule(Add(y, c), x)`
        // (e.g. `parse_dns_a_response @ 0x14000ff24..0x14001004d` where `Ule(10, Sub(rdx, rcx))`
        // arrives in wave 1 while `Ule(rcx, rdx)` arrives in wave 3 from `setb; test; jne`).
        if wave <= 7 && self.steps.len() < 5000 {
            let mut y_cands: Vec<u16> = vec![a];
            if let Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: aa,
                b: ab,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(a as usize).copied()
            {
                let pair = if let Some(c) = dag.const_of(ab) {
                    Some((aa, c))
                } else if let Some(c) = dag.const_of(aa) {
                    Some((ab, c))
                } else {
                    None
                };
                if let Some((base_n, d)) = pair {
                    if let Some(av) = dag.find(SymNode::AddrVal {
                        base: Some(base_n),
                        index: None,
                        scale: 1,
                        disp: d,
                        mask: u64::MAX,
                    }) {
                        if !y_cands.contains(&av) {
                            y_cands.push(av);
                        }
                    }
                }
            }
            if let Some(eqs) = self.eq_adj.get(&a) {
                for &(na, _, _) in eqs {
                    if !y_cands.contains(&na) {
                        y_cands.push(na);
                    }
                }
            }
            for yc in y_cands {
                if let Some(sub_by) = dag.find(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: b,
                    b: yc,
                    cf_in: AbsFlagPub::Const(false),
                }) {
                    let c_list: Vec<(u16, u16)> = self
                        .ule_by_rhs
                        .get(&sub_by)
                        .map(|v| {
                            v.iter()
                                .copied()
                                .filter_map(|ui| match self.steps[ui as usize].out {
                                    Constraint::Ule { a: ca, b: cb }
                                        if cb == sub_by
                                            && ca != yc
                                            && matches!(dag.const_of(ca), Some(2..=256)) =>
                                    {
                                        Some((ca, ui))
                                    }
                                    _ => None,
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    if !c_list.is_empty() {
                        let ule_yb_opt = if yc == a {
                            Some(p_idx)
                        } else {
                            self.prove_eq(dag, a, yc).and_then(|eq_ay| {
                                self.try_emit(
                                    dag,
                                    Constraint::Ule { a: yc, b },
                                    ProofRule::SubstConstraint {
                                        c_idx: p_idx,
                                        eq_idx: eq_ay,
                                    },
                                )
                            })
                        };
                        if let Some(ule_yb) = ule_yb_opt {
                            if let (Some(no_ovf_ysub), Some(u_yy)) = (
                                self.try_emit(
                                    dag,
                                    Constraint::NoOverflowAdd { a: yc, b: sub_by },
                                    ProofRule::AddSubOrder {
                                        p1: ule_yb,
                                        p2: None,
                                        p3: None,
                                    },
                                ),
                                self.prove_ule_depth(dag, yc, yc, 0),
                            ) {
                                let add_ysub = dag.alu_val(Width::W64, AluOp::Add, yc, sub_by);
                                if let Some(eq_ysub_b) = self.prove_eq(dag, add_ysub, b) {
                                    for (ca, ule_c_sub) in c_list {
                                        let add_yc = dag.alu_val(Width::W64, AluOp::Add, yc, ca);
                                        if let Some(u_sum) = self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: add_yc,
                                                b: add_ysub,
                                            },
                                            ProofRule::AddSubOrder {
                                                p1: u_yy,
                                                p2: Some(ule_c_sub),
                                                p3: Some(no_ovf_ysub),
                                            },
                                        ) {
                                            let _ = self.try_emit(
                                                dag,
                                                Constraint::Ule { a: add_yc, b },
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_sum,
                                                    eq_idx: eq_ysub_b,
                                                },
                                            );
                                        }
                                        let _ = self.try_emit(
                                            dag,
                                            Constraint::NoOverflowAdd { a: yc, b: ca },
                                            ProofRule::OverflowAndRegion {
                                                p1: no_ovf_ysub,
                                                p2: Some(u_yy),
                                                p3: Some(ule_c_sub),
                                                p4: None,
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
        // Symmetric `Ule(a, b) && Ult(0, Sub(b, a)) ==> Ult(a, b)`
        if let Some(sub_ba) = dag.find(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: b,
            b: a,
            cf_in: AbsFlagPub::Const(false),
        }) {
            if let Some(ult_0_sub) = self.find_step(&Constraint::Ult {
                a: const_0,
                b: sub_ba,
            }) {
                if let Some(no_ovf) = self.try_emit(
                    dag,
                    Constraint::NoOverflowAdd { a, b: sub_ba },
                    ProofRule::AddSubOrder {
                        p1: p_idx,
                        p2: None,
                        p3: None,
                    },
                ) {
                    let sum_n = dag.alu_val(Width::W64, AluOp::Add, a, sub_ba);
                    if let Some(ult_sum) = self.try_emit(
                        dag,
                        Constraint::Ult { a, b: sum_n },
                        ProofRule::AddSubOrder {
                            p1: no_ovf,
                            p2: Some(ult_0_sub),
                            p3: None,
                        },
                    ) {
                        if let Some(eq_sum_b) = self.prove_eq(dag, sum_n, b) {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ult { a, b },
                                ProofRule::SubstConstraint {
                                    c_idx: ult_sum,
                                    eq_idx: eq_sum_b,
                                },
                            );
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
                    Constraint::Ule { a: x, b: y }
                });
        }
        // Reverse wave-order trigger for `Ult(x, AddrVal(sx, -k)) && Ule(k, sx)
        // ==> Ult(AddrVal(x, k), sx)` (`1 <= k <= 16`) when `Ule(k, sx)` arrives
        // in a later wave (e.g. wave 2 from `or %dl, %al; je` in `UdpPacket::parse`).
        if let Some(k) = dag.const_of(a) {
            if (1..=16).contains(&k) {
                let neg_k = 0u64.wrapping_sub(k);
                let mut sx_cands: Vec<u16> = vec![b];
                if let Some(eqs) = self.eq_adj.get(&b) {
                    for &(nb, _, _) in eqs {
                        if !sx_cands.contains(&nb) {
                            sx_cands.push(nb);
                        }
                    }
                }
                for sx in sx_cands {
                    if let Some(bk) = dag.find(SymNode::AddrVal {
                        base: Some(sx),
                        index: None,
                        scale: 1,
                        disp: neg_k,
                        mask: u64::MAX,
                    }) {
                        let lhs_list: Vec<(u16, u16)> = self
                            .ult_by_rhs
                            .get(&bk)
                            .map(|v| {
                                v.iter()
                                    .copied()
                                    .filter_map(|ult_idx| match self.steps[ult_idx as usize].out {
                                        Constraint::Ult { a: lx, .. } => {
                                            let (lx_root, lx_d0) = dag.as_base_plus_disp(lx);
                                            if lx_d0 <= 256
                                                && matches!(
                                                    dag.nodes.get(lx_root as usize),
                                                    Some(
                                                        SymNode::Var(_)
                                                            | SymNode::Const(_)
                                                            | SymNode::LoadPub { .. }
                                                            | SymNode::AluVal {
                                                                bin_op: AluOp::Sub,
                                                                ..
                                                            }
                                                    )
                                                )
                                            {
                                                Some((lx, ult_idx))
                                            } else {
                                                None
                                            }
                                        }
                                        _ => None,
                                    })
                                    .collect()
                            })
                            .unwrap_or_default();
                        if !lhs_list.is_empty() {
                            let ule_kx_opt = if sx == b {
                                Some(p_idx)
                            } else {
                                self.prove_ule_depth(dag, a, sx, 1)
                            };
                            if let Some(ule_kx) = ule_kx_opt {
                                let sub_xk = dag.alu_val(Width::W64, AluOp::Sub, sx, a);
                                if let (Some(no_ovf_k_sub), Some(u_kk), Some(eq_bs)) = (
                                    self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd { a, b: sub_xk },
                                        ProofRule::AddSubOrder {
                                            p1: ule_kx,
                                            p2: None,
                                            p3: None,
                                        },
                                    ),
                                    self.prove_ule_depth(dag, a, a, 0),
                                    self.prove_eq(dag, bk, sub_xk),
                                ) {
                                    for (lx, ult_idx) in lhs_list {
                                        if let Some(ult_lx_sub) = self.try_emit(
                                            dag,
                                            Constraint::Ult { a: lx, b: sub_xk },
                                            ProofRule::SubstConstraint {
                                                c_idx: ult_idx,
                                                eq_idx: eq_bs,
                                            },
                                        ) {
                                            if let Some(u_lx_sub) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a: lx, b: sub_xk },
                                                ProofRule::OrderBasic {
                                                    p1: Some(ult_lx_sub),
                                                    p2: None,
                                                },
                                            ) {
                                                if let Some(no_ovf_klx) = self.try_emit(
                                                    dag,
                                                    Constraint::NoOverflowAdd { a, b: lx },
                                                    ProofRule::OverflowAndRegion {
                                                        p1: no_ovf_k_sub,
                                                        p2: Some(u_kk),
                                                        p3: Some(u_lx_sub),
                                                        p4: None,
                                                    },
                                                ) {
                                                    let _ = self.try_emit(
                                                        dag,
                                                        Constraint::NoOverflowAdd { a: lx, b: a },
                                                        ProofRule::OverflowAndRegion {
                                                            p1: no_ovf_klx,
                                                            p2: None,
                                                            p3: None,
                                                            p4: None,
                                                        },
                                                    );
                                                }
                                            }
                                            let sum_klx =
                                                dag.alu_val(Width::W64, AluOp::Add, a, lx);
                                            let sum_ksub =
                                                dag.alu_val(Width::W64, AluOp::Add, a, sub_xk);
                                            if let Some(ult_sum) = self.try_emit(
                                                dag,
                                                Constraint::Ult {
                                                    a: sum_klx,
                                                    b: sum_ksub,
                                                },
                                                ProofRule::AddSubOrder {
                                                    p1: u_kk,
                                                    p2: Some(ult_lx_sub),
                                                    p3: Some(no_ovf_k_sub),
                                                },
                                            ) {
                                                let (lx_root, lx_d0) = dag.as_base_plus_disp(lx);
                                                let lx_plus_k =
                                                    dag.addr_offset(lx_root, lx_d0.wrapping_add(k));
                                                if let (Some(eq_l), Some(eq_r)) = (
                                                    self.prove_eq(dag, sum_klx, lx_plus_k),
                                                    self.prove_eq(dag, sum_ksub, sx),
                                                ) {
                                                    if let Some(ult_lx_sx) = self
                                                        .transport_binary_constraint(
                                                            dag,
                                                            ult_sum,
                                                            sum_klx,
                                                            lx_plus_k,
                                                            Some(eq_l),
                                                            sum_ksub,
                                                            sx,
                                                            Some(eq_r),
                                                            |p, q| Constraint::Ult { a: p, b: q },
                                                        )
                                                    {
                                                        let ub_steps: Vec<(u16, u16)> =
                                                            self.ule_by_lhs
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
                                                                    a: lx_plus_k,
                                                                    b: ub,
                                                                },
                                                                ProofRule::OrderBasic {
                                                                    p1: Some(ult_lx_sx),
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
                }
            }
        }
        // Forward `Ule(a, AddrVal(sx, -k)) && Ule(k, sx) ==> Ule(AddrVal(a_root, a_d0 + k), sx)`
        // plus 1-hop `Ule(sx, ub)` propagation (e.g. `Ule(rcx + 10, AddrVal(ulen, -8))`
        // in `parse_dns_a_response @ 0x14000ff47..0x14001004d`).
        if wave <= 7 && self.steps.len() < 6000 {
            if let Some((a_plus_k, ule_ak_sx, sx)) = self.shift_ule_addrval_neg(dag, p_idx, a, b) {
                let ub_steps: Vec<(u16, u16)> = self
                    .ule_by_lhs
                    .get(&sx)
                    .map(|v| {
                        v.iter()
                            .copied()
                            .filter_map(|ui| match self.steps[ui as usize].out {
                                Constraint::Ule { a: ua, b: ub } if ua == sx && ub != sx => {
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
                        Constraint::Ule { a: a_plus_k, b: ub },
                        ProofRule::OrderBasic {
                            p1: Some(ule_ak_sx),
                            p2: Some(ui),
                        },
                    );
                }
            }
        }
        // `Ule(a, Sub(x, y)) && Ule(y, x) ==> Ule(Add(y, a), x)` and `NoOverflowAdd(y, a)`
        // Restrict to wave 0 premises, wave <= 1 shallow symbolic atoms, or direct
        // `FlagBridge`-derived shallow atoms so derived steps never cascade.
        let is_shallow_atom = match dag.nodes.get(a as usize) {
            Some(SymNode::Var(_) | SymNode::LoadPub { .. }) => true,
            Some(SymNode::Const(c)) if (2..=64).contains(c) => true,
            Some(SymNode::AddrVal {
                base: Some(b0),
                index: None,
                ..
            }) => matches!(dag.nodes.get(*b0 as usize), Some(SymNode::Var(_))),
            Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                a: sa,
                ..
            }) => matches!(dag.nodes.get(*sa as usize), Some(SymNode::Var(_))),
            _ => false,
        };
        let a_is_simple = (wave == 0 && !matches!(dag.const_of(a), Some(0 | 1)))
            || (wave <= 1 && is_shallow_atom)
            || (wave <= 3 && matches!(dag.const_of(a), Some(2..=64)))
            || (matches!(
                self.steps[p_idx as usize].rule,
                ProofRule::FlagBridge { .. }
            ) && matches!(
                dag.nodes.get(a as usize),
                Some(
                    SymNode::Var(_)
                        | SymNode::LoadPub { .. }
                        | SymNode::ShiftVal { .. }
                        | SymNode::AluVal {
                            bin_op: AluOp::And | AluOp::Or,
                            ..
                        }
                )
            ));
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: sx,
            b: sy,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(b as usize).copied()
        {
            // `Ule(x + k, sx - sy)` with `0 < k <= 64` and `NoOverflowAdd(x, k)`
            // ==> `Ule(x, sx - (sy + k))` (e.g. `msg_len = body_len + 4 <= hs_len - m_off`
            // ==> `body_len <= hs_len - (m_off + 4)` for `&hs_stream[m_off + 4..m_off + 4 + body_len]`).
            if wave <= 1
                && matches!(
                    self.steps[p_idx as usize].rule,
                    ProofRule::FlagBridge { .. } | ProofRule::Premise { .. }
                )
            {
                let xk_opt: Option<(u16, u16)> = match dag.nodes.get(a as usize).copied() {
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: xa,
                        b: xb,
                        cf_in: AbsFlagPub::Const(false),
                    }) => {
                        if dag.const_of(xb).is_some_and(|k| (1..=64).contains(&k)) {
                            Some((xa, xb))
                        } else if dag.const_of(xa).is_some_and(|k| (1..=64).contains(&k)) {
                            Some((xb, xa))
                        } else {
                            None
                        }
                    }
                    Some(SymNode::AddrVal {
                        base: Some(xa),
                        index: None,
                        disp,
                        mask: u64::MAX,
                        ..
                    }) if (1..=64).contains(&disp) => Some((xa, dag.const_u64(disp))),
                    _ => None,
                };
                if let Some((x_raw, k_n)) = xk_opt {
                    let mut x_cands: Vec<u16> = vec![x_raw];
                    let pair_ab = match dag.nodes.get(x_raw as usize).copied() {
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: pa,
                            b: pb,
                            cf_in: AbsFlagPub::Const(false),
                        }) => Some((pa, pb)),
                        Some(SymNode::AddrVal {
                            base: Some(pa),
                            index: Some(pb),
                            scale: 1,
                            disp: 0,
                            mask: u64::MAX,
                        }) => Some((pa, pb)),
                        _ => None,
                    };
                    if let Some((pa, pb)) = pair_ab {
                        for cand in [
                            dag.find(SymNode::AddrVal {
                                base: Some(pa),
                                index: Some(pb),
                                scale: 1,
                                disp: 0,
                                mask: u64::MAX,
                            }),
                            dag.find(SymNode::AddrVal {
                                base: Some(pb),
                                index: Some(pa),
                                scale: 1,
                                disp: 0,
                                mask: u64::MAX,
                            }),
                            dag.find(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: pb,
                                b: pa,
                                cf_in: AbsFlagPub::Const(false),
                            }),
                            dag.find(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: pa,
                                b: pb,
                                cf_in: AbsFlagPub::Const(false),
                            }),
                        ]
                        .into_iter()
                        .flatten()
                        {
                            if !x_cands.contains(&cand) {
                                x_cands.push(cand);
                            }
                        }
                    }
                    let mut chosen_x: Option<(u16, u16)> = None;
                    for xc in x_cands {
                        if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, xc, k_n, 1) {
                            chosen_x = Some((xc, no_ovf));
                            break;
                        }
                    }
                    if let Some((x, no_ovf_xk)) = chosen_x {
                        let add_xk = dag.alu_val(Width::W64, AluOp::Add, x, k_n);
                        let u_add_opt = if a == add_xk {
                            Some(p_idx)
                        } else {
                            self.prove_eq(dag, a, add_xk).and_then(|eq_a| {
                                self.try_emit(
                                    dag,
                                    Constraint::Ule { a: add_xk, b },
                                    ProofRule::SubstConstraint {
                                        c_idx: p_idx,
                                        eq_idx: eq_a,
                                    },
                                )
                            })
                        };
                        if let Some(u_add) = u_add_opt {
                            let sub_b_k = dag.alu_val(Width::W64, AluOp::Sub, b, k_n);
                            if let Some(u_x_subbk) = self.try_emit(
                                dag,
                                Constraint::Ule { a: x, b: sub_b_k },
                                ProofRule::AddSubOrder {
                                    p1: no_ovf_xk,
                                    p2: Some(u_add),
                                    p3: None,
                                },
                            ) {
                                let sy_pk = dag.alu_val(Width::W64, AluOp::Add, sy, k_n);
                                let sub_sx_sypk = dag.alu_val(Width::W64, AluOp::Sub, sx, sy_pk);
                                if let Some(eq_assoc) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sub_b_k,
                                        b: sub_sx_sypk,
                                    },
                                    ProofRule::RingAddrId {
                                        aux_node: Some(k_n),
                                    },
                                ) {
                                    let _ = self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: x,
                                            b: sub_sx_sypk,
                                        },
                                        ProofRule::SubstConstraint {
                                            c_idx: u_x_subbk,
                                            eq_idx: eq_assoc,
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
            }
            if a_is_simple && a != const_0 && a != sy {
                let ule_yx_opt = self
                    .find_step(&Constraint::Ule { a: sy, b: sx })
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
                        if let Some(u_yy) = self.prove_ule_depth(dag, sy, sy, 0) {
                            let add_ya = dag.alu_val(Width::W64, AluOp::Add, sy, a);
                            let add_yb = dag.alu_val(Width::W64, AluOp::Add, sy, b);
                            if let Some(u_sum) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: add_ya,
                                    b: add_yb,
                                },
                                ProofRule::AddSubOrder {
                                    p1: u_yy,
                                    p2: Some(p_idx),
                                    p3: Some(no_ovf_yb),
                                },
                            ) {
                                if let Some(eq_yb_x) = self.prove_eq(dag, add_yb, sx) {
                                    if let Some(u_ya_x) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: add_ya, b: sx },
                                        ProofRule::SubstConstraint {
                                            c_idx: u_sum,
                                            eq_idx: eq_yb_x,
                                        },
                                    ) {
                                        if let Some(add_ay) = dag.find(SymNode::AluVal {
                                            bin_op: AluOp::Add,
                                            w: Width::W64,
                                            a,
                                            b: sy,
                                            cf_in: AbsFlagPub::Const(false),
                                        }) {
                                            if add_ay != add_ya {
                                                if let Some(eq_comm) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq {
                                                        a: add_ya,
                                                        b: add_ay,
                                                    },
                                                    ProofRule::RingAddrId { aux_node: None },
                                                ) {
                                                    let _ = self.try_emit(
                                                        dag,
                                                        Constraint::Ule { a: add_ay, b: sx },
                                                        ProofRule::SubstConstraint {
                                                            c_idx: u_ya_x,
                                                            eq_idx: eq_comm,
                                                        },
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if let Some(no_ovf_ya) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a: sy, b: a },
                                ProofRule::OverflowAndRegion {
                                    p1: no_ovf_yb,
                                    p2: Some(u_yy),
                                    p3: Some(p_idx),
                                    p4: None,
                                },
                            ) {
                                let _ = self.try_emit(
                                    dag,
                                    Constraint::NoOverflowAdd { a, b: sy },
                                    ProofRule::OverflowAndRegion {
                                        p1: no_ovf_ya,
                                        p2: None,
                                        p3: None,
                                        p4: None,
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
        if matches!(
            dag.nodes.get(a as usize).copied(),
            Some(SymNode::Ite { .. })
        ) {
            let ult_a_cands: Vec<u16> = self.ult_by_rhs.get(&a).cloned().unwrap_or_default();
            for idx in ult_a_cands {
                if let Constraint::Ult { a: low, b: ub } = self.steps[idx as usize].out {
                    if ub == a {
                        let _ = self.try_emit(
                            dag,
                            Constraint::Ult { a: low, b },
                            ProofRule::OrderBasic {
                                p1: Some(idx),
                                p2: Some(p_idx),
                            },
                        );
                    }
                }
            }
            if dag.const_of(b).is_some() || self.steps.len() < 1500 {
                let ule_a_cands: Vec<u16> = self.ule_by_rhs.get(&a).cloned().unwrap_or_default();
                for idx in ule_a_cands {
                    if let Constraint::Ule { a: low, b: ub } = self.steps[idx as usize].out {
                        if ub == a && low != b {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a: low, b },
                                ProofRule::OrderBasic {
                                    p1: Some(idx),
                                    p2: Some(p_idx),
                                },
                            );
                        }
                    }
                }
            }
        }
        if let Some(SymNode::Ite { t_val, f_val, .. }) = dag.nodes.get(b as usize).copied() {
            for arm_n in [t_val, f_val] {
                let _ = self.try_emit(
                    dag,
                    Constraint::Ule { a: b, b: arm_n },
                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                );
            }
            let ule_b_cands: Vec<u16> = self.ule_by_lhs.get(&b).cloned().unwrap_or_default();
            for idx in ule_b_cands {
                if let Constraint::Ule { a: ua, b: dom } = self.steps[idx as usize].out {
                    if ua == b
                        && dom != a
                        && (dag.const_of(dom).is_some()
                            || dom == t_val
                            || dom == f_val
                            || self.steps.len() < 1500)
                    {
                        let _ = self.try_emit(
                            dag,
                            Constraint::Ule { a, b: dom },
                            ProofRule::OrderBasic {
                                p1: Some(p_idx),
                                p2: Some(idx),
                            },
                        );
                    }
                }
            }
        }
    }

    /// `Ule(a, AddrVal(sx, -k)) && Ule(k, sx) ==> Ule(AddrVal(a_root, a_d0 + k), sx)` (`1 <= k <= 16`,
    /// `a_d0 <= 256`). `p_idx` must prove `Ule(a, b)`. Returns `(a_plus_k, step, sx)`.
    pub fn shift_ule_addrval_neg(
        &mut self,
        dag: &mut SymDag,
        p_idx: u16,
        a: u16,
        b: u16,
    ) -> Option<(u16, u16, u16)> {
        let Some(SymNode::AddrVal {
            base: Some(sx),
            index: None,
            disp,
            mask: u64::MAX,
            ..
        }) = dag.nodes.get(b as usize).copied()
        else {
            return None;
        };
        let k = 0u64.wrapping_sub(disp);
        let (a_root, a_d0) = dag.as_base_plus_disp(a);
        if !(1..=16).contains(&k)
            || a_d0 > 256
            || !matches!(
                dag.nodes.get(a_root as usize),
                Some(
                    SymNode::Var(_)
                        | SymNode::Const(_)
                        | SymNode::LoadPub { .. }
                        | SymNode::AluVal {
                            bin_op: AluOp::Sub | AluOp::And,
                            ..
                        }
                )
            )
        {
            return None;
        }
        let k_n = dag.const_u64(k);
        let ule_kx = self.prove_ule_depth(dag, k_n, sx, 1)?;
        let sub_xk = dag.alu_val(Width::W64, AluOp::Sub, sx, k_n);
        let no_ovf_k_sub = self.try_emit(
            dag,
            Constraint::NoOverflowAdd { a: k_n, b: sub_xk },
            ProofRule::AddSubOrder {
                p1: ule_kx,
                p2: None,
                p3: None,
            },
        )?;
        let u_kk = self.prove_ule_depth(dag, k_n, k_n, 0)?;
        let eq_bs = self.prove_eq(dag, b, sub_xk)?;
        let ule_a_sub = self.try_emit(
            dag,
            Constraint::Ule { a, b: sub_xk },
            ProofRule::SubstConstraint {
                c_idx: p_idx,
                eq_idx: eq_bs,
            },
        )?;
        let sum_ka = dag.alu_val(Width::W64, AluOp::Add, k_n, a);
        let sum_ksub = dag.alu_val(Width::W64, AluOp::Add, k_n, sub_xk);
        let ule_sum = self.try_emit(
            dag,
            Constraint::Ule {
                a: sum_ka,
                b: sum_ksub,
            },
            ProofRule::AddSubOrder {
                p1: u_kk,
                p2: Some(ule_a_sub),
                p3: Some(no_ovf_k_sub),
            },
        )?;
        let a_plus_k = dag.addr_offset(a_root, a_d0.wrapping_add(k));
        let eq_l = self.prove_eq(dag, sum_ka, a_plus_k)?;
        let eq_r = self.prove_eq(dag, sum_ksub, sx)?;
        let st = self.transport_binary_constraint(
            dag,
            ule_sum,
            sum_ka,
            a_plus_k,
            Some(eq_l),
            sum_ksub,
            sx,
            Some(eq_r),
            |p, q| Constraint::Ule { a: p, b: q },
        )?;
        Some((a_plus_k, st, sx))
    }
}
