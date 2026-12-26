//! Forward-chaining saturation for `Ule` constant lower bounds, bounded sums, and `Add`/`Sub` bridges.

use super::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn saturate_ule_bounds(
        &mut self,
        dag: &mut SymDag,
        p_idx: u16,
        a: u16,
        b: u16,
        const_0: u16,
        wave: usize,
    ) {
        if let Some(ca_val) = dag.const_of(a) {
            // `Ule(Const(lb), y) && NoOverflowAdd(x, y) && Ule(Add(x, y), Const(lim))`
            // `==> Ule(x, Const(lim - lb))` (unlocks header loads on parsed sub-slices!).
            if ca_val >= 1 && ca_val <= 65536 && dag.const_of(b).is_none() {
                let no_ovf_cands: Vec<(u16, u16)> = self
                    .steps
                    .iter()
                    .enumerate()
                    .filter_map(|(si, st)| match st.out {
                        Constraint::NoOverflowAdd { a: nx, b: ny } if ny == b => {
                            Some((si as u16, nx))
                        }
                        _ => None,
                    })
                    .collect();
                for (no_ovf_idx, nx) in no_ovf_cands {
                    let Some(sum_xy) = dag.find(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: nx,
                        b,
                        cf_in: AbsFlagPub::Const(false),
                    }) else {
                        continue;
                    };
                    let sum_lims: Vec<(u16, u16, u64)> = self
                        .ule_by_lhs
                        .get(&sum_xy)
                        .into_iter()
                        .flatten()
                        .filter_map(|&si| {
                            if let Constraint::Ule { b: lim_n, .. } = self.steps[si as usize].out {
                                dag.const_of(lim_n)
                                    .filter(|&lim| lim >= ca_val)
                                    .map(|lim| (si, lim_n, lim))
                            } else {
                                None
                            }
                        })
                        .collect();
                    for (u_sum, lim_n, lim) in sum_lims {
                        let Some(u_xx) = self.prove_ule_depth(dag, nx, nx, 0) else {
                            continue;
                        };
                        let Some(no_ovf_lb) = self.try_emit(
                            dag,
                            Constraint::NoOverflowAdd { a: nx, b: a },
                            ProofRule::OverflowAndRegion {
                                p1: no_ovf_idx,
                                p2: Some(u_xx),
                                p3: Some(p_idx),
                                p4: None,
                            },
                        ) else {
                            continue;
                        };
                        let add_xlb = dag.alu_val(Width::W64, AluOp::Add, nx, a);
                        let Some(u_xlb_xy) = self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: add_xlb,
                                b: sum_xy,
                            },
                            ProofRule::AddSubOrder {
                                p1: u_xx,
                                p2: Some(p_idx),
                                p3: Some(no_ovf_idx),
                            },
                        ) else {
                            continue;
                        };
                        let Some(u_xlb_lim) = self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: add_xlb,
                                b: lim_n,
                            },
                            ProofRule::OrderBasic {
                                p1: Some(u_xlb_xy),
                                p2: Some(u_sum),
                            },
                        ) else {
                            continue;
                        };
                        let sub_lim_lb = dag.alu_val(Width::W64, AluOp::Sub, lim_n, a);
                        let Some(u_x_sub) = self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: nx,
                                b: sub_lim_lb,
                            },
                            ProofRule::AddSubOrder {
                                p1: no_ovf_lb,
                                p2: Some(u_xlb_lim),
                                p3: None,
                            },
                        ) else {
                            continue;
                        };
                        let diff_n = dag.const_u64(lim - ca_val);
                        if let Some(eq_sub) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: sub_lim_lb,
                                b: diff_n,
                            },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ) {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a: nx, b: diff_n },
                                ProofRule::SubstConstraint {
                                    c_idx: u_x_sub,
                                    eq_idx: eq_sub,
                                },
                            );
                        }
                    }
                }
            }
            // `Ule(Const(lb), y) && Ule((x + y) + d, ub) ==> Ule(x + (lb + d), ub)`:
            // propagates lower bounds on variable field lengths (e.g. DHCP option `olen >= 2`)
            // through slice-end bounds (`(idx + olen) + 2 <= n ==> idx + 4 <= n`).
            let is_primary_lb = match self.steps[p_idx as usize].rule {
                ProofRule::Premise { .. } | ProofRule::FlagBridge { .. } => true,
                ProofRule::SubstConstraint { c_idx, .. } => matches!(
                    self.steps.get(c_idx as usize).map(|s| s.rule),
                    Some(ProofRule::SuccPredOrder { .. })
                ),
                _ => false,
            };
            if is_primary_lb
                && ca_val >= 1
                && ca_val <= 64
                && dag.const_of(b).is_none()
                && self.steps.len() < 12_000
            {
                let extract_sum_with_y = |dag: &SymDag, node: u16, y: u16| -> Option<(u16, u64)> {
                    let match_pair = |n: u16| -> Option<u16> {
                        match dag.nodes.get(n as usize).copied()? {
                            SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: px,
                                b: py,
                                cf_in: AbsFlagPub::Const(false),
                            }
                            | SymNode::AddrVal {
                                base: Some(px),
                                index: Some(py),
                                scale: 1,
                                disp: 0,
                                mask: u64::MAX,
                            } => {
                                if px == y && dag.const_of(py).is_none() {
                                    Some(py)
                                } else if py == y && dag.const_of(px).is_none() {
                                    Some(px)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        }
                    };
                    match dag.nodes.get(node as usize).copied()? {
                        SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: p,
                            b: q,
                            cf_in: AbsFlagPub::Const(false),
                        } => {
                            if let Some(d) = dag.const_of(q).filter(|&d| d <= 65536) {
                                return match_pair(p).map(|x| (x, d));
                            }
                            if let Some(d) = dag.const_of(p).filter(|&d| d <= 65536) {
                                return match_pair(q).map(|x| (x, d));
                            }
                            if p == y && dag.const_of(q).is_none() {
                                Some((q, 0))
                            } else if q == y && dag.const_of(p).is_none() {
                                Some((p, 0))
                            } else {
                                None
                            }
                        }
                        SymNode::AddrVal {
                            base: Some(p),
                            index: None,
                            disp: d,
                            mask: u64::MAX,
                            ..
                        } if d <= 65536 => match_pair(p).map(|x| (x, d)),
                        SymNode::AddrVal {
                            base: Some(p),
                            index: Some(q),
                            scale: 1,
                            disp: d,
                            mask: u64::MAX,
                        } if d <= 65536 => {
                            if p == y && dag.const_of(q).is_none() {
                                Some((q, d))
                            } else if q == y && dag.const_of(p).is_none() {
                                Some((p, d))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }
                };
                let hits: Vec<(u16, u16, u16, u16, u64)> = self
                    .ule_indices
                    .iter()
                    .copied()
                    .filter_map(|si| {
                        if let Constraint::Ule { a: lhs, b: ub } = self.steps[si as usize].out {
                            if let Some((x, d)) = extract_sum_with_y(dag, lhs, b) {
                                return Some((si, lhs, ub, x, d));
                            }
                        }
                        None
                    })
                    .collect();
                for (u_lhs_ub, lhs, ub, x, d) in hits {
                    let tot = match ca_val.checked_add(d) {
                        Some(t) if t <= 131_072 => t,
                        _ => continue,
                    };
                    if let Some(existing_av) = dag.find(SymNode::AddrVal {
                        base: Some(x),
                        index: None,
                        scale: 1,
                        disp: tot,
                        mask: u64::MAX,
                    }) {
                        if self
                            .find_step(&Constraint::Ule {
                                a: existing_av,
                                b: ub,
                            })
                            .is_some()
                        {
                            continue;
                        }
                    }
                    let Some(no_ovf_xy) = self.prove_no_overflow_add_depth(dag, x, b, 2) else {
                        continue;
                    };
                    let Some(u_xx) = self.prove_ule_depth(dag, x, x, 0) else {
                        continue;
                    };
                    let add_x_lb = dag.alu_val(Width::W64, AluOp::Add, x, a);
                    let add_xy = dag.alu_val(Width::W64, AluOp::Add, x, b);
                    let Some(u_xlb_xy) = self.try_emit(
                        dag,
                        Constraint::Ule {
                            a: add_x_lb,
                            b: add_xy,
                        },
                        ProofRule::AddSubOrder {
                            p1: u_xx,
                            p2: Some(p_idx),
                            p3: Some(no_ovf_xy),
                        },
                    ) else {
                        continue;
                    };
                    if d == 0 {
                        let u_xy_ub_opt = if add_xy == lhs {
                            Some(u_lhs_ub)
                        } else {
                            self.prove_eq(dag, lhs, add_xy).and_then(|eq_r| {
                                self.try_emit(
                                    dag,
                                    Constraint::Ule { a: add_xy, b: ub },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_lhs_ub,
                                        eq_idx: eq_r,
                                    },
                                )
                            })
                        };
                        let Some(u_xy_ub) = u_xy_ub_opt else {
                            continue;
                        };
                        if let Some(u_xlb_ub) = self.try_emit(
                            dag,
                            Constraint::Ule { a: add_x_lb, b: ub },
                            ProofRule::OrderBasic {
                                p1: Some(u_xlb_xy),
                                p2: Some(u_xy_ub),
                            },
                        ) {
                            let av_x_tot = dag.addr_offset(x, ca_val);
                            if let Some(eq_l) = self.prove_eq(dag, add_x_lb, av_x_tot) {
                                let _ = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: av_x_tot, b: ub },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_xlb_ub,
                                        eq_idx: eq_l,
                                    },
                                );
                            }
                        }
                    } else {
                        let d_n = dag.const_u64(d);
                        let Some(no_ovf_xyd) =
                            self.prove_no_overflow_add_depth(dag, add_xy, d_n, 2)
                        else {
                            continue;
                        };
                        let Some(u_dd) = self.prove_ule_depth(dag, d_n, d_n, 0) else {
                            continue;
                        };
                        let add_xlb_d = dag.alu_val(Width::W64, AluOp::Add, add_x_lb, d_n);
                        let add_xy_d = dag.alu_val(Width::W64, AluOp::Add, add_xy, d_n);
                        let Some(u_sum) = self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: add_xlb_d,
                                b: add_xy_d,
                            },
                            ProofRule::AddSubOrder {
                                p1: u_xlb_xy,
                                p2: Some(u_dd),
                                p3: Some(no_ovf_xyd),
                            },
                        ) else {
                            continue;
                        };
                        let u_xyd_ub_opt = if add_xy_d == lhs {
                            Some(u_lhs_ub)
                        } else {
                            self.prove_eq(dag, lhs, add_xy_d).and_then(|eq_r| {
                                self.try_emit(
                                    dag,
                                    Constraint::Ule { a: add_xy_d, b: ub },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_lhs_ub,
                                        eq_idx: eq_r,
                                    },
                                )
                            })
                        };
                        let Some(u_xyd_ub) = u_xyd_ub_opt else {
                            continue;
                        };
                        if let Some(u_xlbd_ub) = self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: add_xlb_d,
                                b: ub,
                            },
                            ProofRule::OrderBasic {
                                p1: Some(u_sum),
                                p2: Some(u_xyd_ub),
                            },
                        ) {
                            let tot_n = dag.const_u64(tot);
                            let add_x_tot = dag.alu_val(Width::W64, AluOp::Add, x, tot_n);
                            let av_x_tot = dag.addr_offset(x, tot);
                            if let Some(eq_av) = self.prove_eq(dag, add_xlb_d, av_x_tot) {
                                let _ = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: av_x_tot, b: ub },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_xlbd_ub,
                                        eq_idx: eq_av,
                                    },
                                );
                            }
                            if let Some(eq_add) = self.prove_eq(dag, add_xlb_d, add_x_tot) {
                                let _ = self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: add_x_tot,
                                        b: ub,
                                    },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_xlbd_ub,
                                        eq_idx: eq_add,
                                    },
                                );
                            }
                        }
                    }
                }
                let disp_hits: Vec<(u16, u16, u16, u64)> = if self
                    .tight_const_max_of(dag, b)
                    .is_some_and(|m| m <= 65536)
                {
                    self.ule_indices
                        .iter()
                        .copied()
                        .filter_map(|si| {
                            if let Constraint::Ule { a: lhs, b: ub } = self.steps[si as usize].out {
                                let (rb, d_tot) = dag.as_base_plus_disp(lhs);
                                if rb == b && d_tot >= 1 && d_tot <= 65536 {
                                    return Some((si, lhs, ub, d_tot));
                                }
                            }
                            None
                        })
                        .collect()
                } else {
                    Vec::new()
                };
                for (u_lhs_ub, lhs, ub, d_tot) in disp_hits {
                    let Some(tot) = ca_val.checked_add(d_tot).filter(|&t| t <= 131_072) else {
                        continue;
                    };
                    if dag.find(SymNode::Const(tot)).is_some_and(|tn| {
                        self.find_step(&Constraint::Ule { a: tn, b: ub }).is_some()
                    }) {
                        continue;
                    }
                    let d_n = dag.const_u64(d_tot);
                    let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, b, d_n, 2) else {
                        continue;
                    };
                    let Some(u_dd) = self.prove_ule_depth(dag, d_n, d_n, 0) else {
                        continue;
                    };
                    let add_lb_d = dag.alu_val(Width::W64, AluOp::Add, a, d_n);
                    let add_y_d = dag.alu_val(Width::W64, AluOp::Add, b, d_n);
                    let Some(u_sum) = self.try_emit(
                        dag,
                        Constraint::Ule {
                            a: add_lb_d,
                            b: add_y_d,
                        },
                        ProofRule::AddSubOrder {
                            p1: p_idx,
                            p2: Some(u_dd),
                            p3: Some(no_ovf),
                        },
                    ) else {
                        continue;
                    };
                    let u_yd_ub_opt = if lhs == add_y_d {
                        Some(u_lhs_ub)
                    } else {
                        self.prove_eq(dag, lhs, add_y_d).and_then(|eq_r| {
                            self.try_emit(
                                dag,
                                Constraint::Ule { a: add_y_d, b: ub },
                                ProofRule::SubstConstraint {
                                    c_idx: u_lhs_ub,
                                    eq_idx: eq_r,
                                },
                            )
                        })
                    };
                    let Some(u_yd_ub) = u_yd_ub_opt else {
                        continue;
                    };
                    if let Some(u_lbd_ub) = self.try_emit(
                        dag,
                        Constraint::Ule { a: add_lb_d, b: ub },
                        ProofRule::OrderBasic {
                            p1: Some(u_sum),
                            p2: Some(u_yd_ub),
                        },
                    ) {
                        let tot_n = dag.const_u64(tot);
                        if let Some(eq_tot) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: add_lb_d,
                                b: tot_n,
                            },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ) {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a: tot_n, b: ub },
                                ProofRule::SubstConstraint {
                                    c_idx: u_lbd_ub,
                                    eq_idx: eq_tot,
                                },
                            );
                        }
                    }
                }
            }
            // `Ule(Const(k), b) && Ule(b, Sub(len, x)) && Ule(x, len)`
            // `==> Ule(Add(x, k), len)` (+ normalized `Const` / `AddrVal(root, d0 + k)` and `NoOverflowAdd`).
            if wave <= 2 && ca_val >= 1 && ca_val <= 64 && dag.const_of(b).is_none() {
                let sub_targets: Vec<(u16, u16, u16, u16)> = self
                    .ule_by_lhs
                    .get(&b)
                    .into_iter()
                    .flatten()
                    .filter_map(|&si| {
                        if let Constraint::Ule { b: sub_n, .. } = self.steps[si as usize].out {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: len_n,
                                b: x_n,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(sub_n as usize).copied()
                            {
                                return Some((si, sub_n, len_n, x_n));
                            }
                        }
                        None
                    })
                    .collect();
                for (u_b_sub, sub_n, len_n, x_n) in sub_targets {
                    let Some(u_x_len) = self
                        .find_step(&Constraint::Ule { a: x_n, b: len_n })
                        .or_else(|| self.prove_ule_depth(dag, x_n, len_n, 1))
                    else {
                        continue;
                    };
                    let Some(u_k_sub) = self.try_emit(
                        dag,
                        Constraint::Ule { a, b: sub_n },
                        ProofRule::OrderBasic {
                            p1: Some(p_idx),
                            p2: Some(u_b_sub),
                        },
                    ) else {
                        continue;
                    };
                    let Some(no_ovf_x_sub) = self.try_emit(
                        dag,
                        Constraint::NoOverflowAdd { a: x_n, b: sub_n },
                        ProofRule::AddSubOrder {
                            p1: u_x_len,
                            p2: None,
                            p3: None,
                        },
                    ) else {
                        continue;
                    };
                    let Some(u_xx) = self.prove_ule_depth(dag, x_n, x_n, 0) else {
                        continue;
                    };
                    let _ = self.try_emit(
                        dag,
                        Constraint::NoOverflowAdd { a: x_n, b: a },
                        ProofRule::OverflowAndRegion {
                            p1: no_ovf_x_sub,
                            p2: Some(u_xx),
                            p3: Some(u_k_sub),
                            p4: None,
                        },
                    );
                    let add_xk = dag.alu_val(Width::W64, AluOp::Add, x_n, a);
                    let add_x_sub = dag.alu_val(Width::W64, AluOp::Add, x_n, sub_n);
                    let Some(u_add) = self.try_emit(
                        dag,
                        Constraint::Ule {
                            a: add_xk,
                            b: add_x_sub,
                        },
                        ProofRule::AddSubOrder {
                            p1: u_xx,
                            p2: Some(u_k_sub),
                            p3: Some(no_ovf_x_sub),
                        },
                    ) else {
                        continue;
                    };
                    let Some(eq_rhs) = self.prove_eq(dag, add_x_sub, len_n) else {
                        continue;
                    };
                    let Some(u_xk_len) = self.try_emit(
                        dag,
                        Constraint::Ule {
                            a: add_xk,
                            b: len_n,
                        },
                        ProofRule::SubstConstraint {
                            c_idx: u_add,
                            eq_idx: eq_rhs,
                        },
                    ) else {
                        continue;
                    };
                    let (c_xk, eq_xk) = self.normalize_node(dag, add_xk);
                    if c_xk != add_xk {
                        if let Some(eq_s) = eq_xk {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a: c_xk, b: len_n },
                                ProofRule::SubstConstraint {
                                    c_idx: u_xk_len,
                                    eq_idx: eq_s,
                                },
                            );
                        }
                    }
                    // If `x_n == root + d0` (`d0 <= 64`), also expose `Ule(Add(root, d0 + k), len_n)`
                    // and `Ult(Add(root, d0 + k - 1), len_n)` for `cmp %len, (root + d0 + k - 1)`!
                    let (root, d0) = dag.as_base_plus_disp(x_n);
                    if root != x_n && d0 > 0 && d0 <= 64 {
                        let tot_d = d0 + ca_val;
                        let tot_dn = dag.const_u64(tot_d);
                        let add_root_tot = dag.alu_val(Width::W64, AluOp::Add, root, tot_dn);
                        if let Some(eq_rt) = self.prove_eq(dag, add_xk, add_root_tot) {
                            if let Some(u_rt_len) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: add_root_tot,
                                    b: len_n,
                                },
                                ProofRule::SubstConstraint {
                                    c_idx: u_xk_len,
                                    eq_idx: eq_rt,
                                },
                            ) {
                                let prev_dn = dag.const_u64(tot_d - 1);
                                let add_prev = dag.alu_val(Width::W64, AluOp::Add, root, prev_dn);
                                if let Some(u_prev_rt) =
                                    self.prove_ult_depth(dag, add_prev, add_root_tot, 2)
                                {
                                    let _ = self.try_emit(
                                        dag,
                                        Constraint::Ult {
                                            a: add_prev,
                                            b: len_n,
                                        },
                                        ProofRule::OrderBasic {
                                            p1: Some(u_prev_rt),
                                            p2: Some(u_rt_len),
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
            }
            if ca_val >= 1
                && matches!(
                    dag.nodes.get(b as usize).copied(),
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        cf_in: AbsFlagPub::Const(false),
                        ..
                    })
                )
            {
                let const_0 = dag.const_u64(0);
                if let Some(u_0_a) = self.try_emit(
                    dag,
                    Constraint::Ult { a: const_0, b: a },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                ) {
                    let _ = self.try_emit(
                        dag,
                        Constraint::Ult { a: const_0, b },
                        ProofRule::OrderBasic {
                            p1: Some(u_0_a),
                            p2: Some(p_idx),
                        },
                    );
                }
            }
        }
        if let Some(n1) = self.find_step(&Constraint::Ne { a, b }) {
            let _ = self.try_emit(
                dag,
                Constraint::Ult { a, b },
                ProofRule::OrderBasic {
                    p1: Some(p_idx),
                    p2: Some(n1),
                },
            );
        } else if let Some(n2) = self.find_step(&Constraint::Ne { a: b, b: a }) {
            if let Some(ne_ab) =
                self.try_emit(dag, Constraint::Ne { a, b }, ProofRule::NeSym { idx: n2 })
            {
                let _ = self.try_emit(
                    dag,
                    Constraint::Ult { a, b },
                    ProofRule::OrderBasic {
                        p1: Some(p_idx),
                        p2: Some(ne_ab),
                    },
                );
            }
        }
        // `Ule(x, Const(0)) ==> Eq(x, Const(0))` (via `Ule(0, x)` + antisymmetry).
        if b == const_0 && a != const_0 {
            if let Some(u0) = self.try_emit(
                dag,
                Constraint::Ule { a: const_0, b: a },
                ProofRule::OrderBasic { p1: None, p2: None },
            ) {
                let _ = self.try_emit(
                    dag,
                    Constraint::Eq { a, b: const_0 },
                    ProofRule::OrderBasic {
                        p1: Some(p_idx),
                        p2: Some(u0),
                    },
                );
            }
        }
        // `Ule(Add(x, c), b) && NoOverflowAdd(x, c) ==> Ule(x, Sub(b, c))`
        // (e.g. `PtrInRegion` with `min_rem_len == reg.len` gives `ptr_off <= 0 ==> ptr == reg.base`).
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: ax,
            b: ac,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        {
            if b == ac
                || matches!(
                    (dag.const_of(b), dag.const_of(ac)),
                    (Some(cb), Some(cc)) if cb >= cc
                )
            {
                if let Some(no_ovf) = self.find_step(&Constraint::NoOverflowAdd { a: ax, b: ac }) {
                    let diff_bc = dag.alu_val(Width::W64, AluOp::Sub, b, ac);
                    if let Some(u_diff) = self.try_emit(
                        dag,
                        Constraint::Ule { a: ax, b: diff_bc },
                        ProofRule::AddSubOrder {
                            p1: no_ovf,
                            p2: Some(p_idx),
                            p3: None,
                        },
                    ) {
                        let (cd, eq_d) = self.normalize_node(dag, diff_bc);
                        if cd != diff_bc {
                            if let Some(eq_step) = eq_d {
                                let _ = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: ax, b: cd },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_diff,
                                        eq_idx: eq_step,
                                    },
                                );
                            }
                        }
                    }
                }
            }
            // `Ule(Add(ax, ac), b) && NoOverflowAdd(ax, ac) ==> Ule(ax, b) && Ule(ac, b)`
            // for symbolic `b` with a tighter constant upper bound (propagates
            // slice bounds like `ev_rel + ip_len <= data_len` onto `ip_len`).
            if wave <= 1 && self.steps.len() < 3500 && dag.const_of(b).is_none() {
                if let Some(mb) = self.tight_const_max_of(dag, b) {
                    if let Some(no_ovf) = self
                        .find_step(&Constraint::NoOverflowAdd { a: ax, b: ac })
                        .or_else(|| self.find_step(&Constraint::NoOverflowAdd { a: ac, b: ax }))
                    {
                        for part in [ax, ac] {
                            if part != b
                                && dag.const_of(part).is_none()
                                && self.tight_const_max_of(dag, part).is_none_or(|mp| mb < mp)
                            {
                                if let Some(u_part_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: part, b: a },
                                    ProofRule::AddSubOrder {
                                        p1: no_ovf,
                                        p2: None,
                                        p3: None,
                                    },
                                ) {
                                    let _ = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: part, b },
                                        ProofRule::OrderBasic {
                                            p1: Some(u_part_sum),
                                            p2: Some(p_idx),
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        // `Ule(Add(sx, sy) [+ disp], Const(cb))` -> decompose bounded nested sums:
        // - `disp > 0 && cb >= disp`: `Ule(Add(sx, sy), Const(cb - disp))`
        // - `disp == 0`: `Ule(sx, Const(cb))` and `Ule(sy, Const(cb))` when tightening
        if self.steps.len() < 1500 {
            if let Some(cb) = dag.const_of(b).filter(|&cb| cb < (1u64 << 32)) {
                let sum_decomp = match dag.nodes.get(a as usize).copied() {
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: sx,
                        b: sy,
                        cf_in: AbsFlagPub::Const(false),
                    }) => Some((sx, sy, 0u64)),
                    Some(SymNode::AddrVal {
                        base: Some(sx),
                        index: Some(sy),
                        scale: 1,
                        disp,
                        mask: u64::MAX,
                    }) if disp < (1u64 << 48) => Some((sx, sy, disp)),
                    _ => None,
                };
                let emit_disp_sub_ub =
                    |ctx: &mut ProofCtx, dag: &mut SymDag, inner: u16, disp: u64| -> Option<u16> {
                        let cd = dag.const_u64(disp);
                        let outer_alu = dag.alu_val(Width::W64, AluOp::Add, inner, cd);
                        let no_ovf_outer = ctx.prove_no_overflow_add_depth(dag, inner, cd, 3)?;
                        let eq_a_outer = ctx.prove_eq(dag, a, outer_alu)?;
                        let u_outer = ctx.try_emit(
                            dag,
                            Constraint::Ule { a: outer_alu, b },
                            ProofRule::SubstConstraint {
                                c_idx: p_idx,
                                eq_idx: eq_a_outer,
                            },
                        )?;
                        let diff_bc = dag.alu_val(Width::W64, AluOp::Sub, b, cd);
                        let u_diff = ctx.try_emit(
                            dag,
                            Constraint::Ule {
                                a: inner,
                                b: diff_bc,
                            },
                            ProofRule::AddSubOrder {
                                p1: no_ovf_outer,
                                p2: Some(u_outer),
                                p3: None,
                            },
                        )?;
                        let rem_cb = dag.const_u64(cb - disp);
                        let eq_d = ctx.prove_eq(dag, diff_bc, rem_cb)?;
                        ctx.try_emit(
                            dag,
                            Constraint::Ule {
                                a: inner,
                                b: rem_cb,
                            },
                            ProofRule::SubstConstraint {
                                c_idx: u_diff,
                                eq_idx: eq_d,
                            },
                        )
                    };
                if let Some((sx, sy, disp)) = sum_decomp {
                    if let (Some(mx), Some(my)) = (
                        self.tight_const_max_of(dag, sx),
                        self.tight_const_max_of(dag, sy),
                    ) {
                        if let Some(mxy) = mx.checked_add(my) {
                            if mxy.checked_add(disp).is_some() {
                                if disp > 0 && cb >= disp {
                                    if mxy > cb - disp {
                                        let inner_alu = dag.alu_val(Width::W64, AluOp::Add, sx, sy);
                                        if let Some(u_inner) =
                                            emit_disp_sub_ub(self, dag, inner_alu, disp)
                                        {
                                            let rem_cb = dag.const_u64(cb - disp);
                                            for (p, q) in [(sx, sy), (sy, sx)] {
                                                if let Some(inner_addr) =
                                                    dag.find(SymNode::AddrVal {
                                                        base: Some(p),
                                                        index: Some(q),
                                                        scale: 1,
                                                        disp: 0,
                                                        mask: u64::MAX,
                                                    })
                                                {
                                                    if let Some(eq_ia) =
                                                        self.prove_eq(dag, inner_alu, inner_addr)
                                                    {
                                                        let _ = self.try_emit(
                                                            dag,
                                                            Constraint::Ule {
                                                                a: inner_addr,
                                                                b: rem_cb,
                                                            },
                                                            ProofRule::SubstConstraint {
                                                                c_idx: u_inner,
                                                                eq_idx: eq_ia,
                                                            },
                                                        );
                                                    }
                                                }
                                            }
                                        }
                                    }
                                } else if disp == 0 && (mx > cb || my > cb) {
                                    if let Some(no_ovf) =
                                        self.prove_no_overflow_add_depth(dag, sx, sy, 3)
                                    {
                                        let add_xy = dag.alu_val(Width::W64, AluOp::Add, sx, sy);
                                        let u_add_b_opt = if add_xy == a {
                                            Some(p_idx)
                                        } else {
                                            self.prove_eq(dag, a, add_xy).and_then(|eq_a| {
                                                self.try_emit(
                                                    dag,
                                                    Constraint::Ule { a: add_xy, b },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: p_idx,
                                                        eq_idx: eq_a,
                                                    },
                                                )
                                            })
                                        };
                                        if let Some(u_add_b) = u_add_b_opt {
                                            for (term, term_max) in [(sx, mx), (sy, my)] {
                                                if dag.const_of(term).is_none() && term_max > cb {
                                                    if let Some(u_t_sum) = self.try_emit(
                                                        dag,
                                                        Constraint::Ule { a: term, b: add_xy },
                                                        ProofRule::AddSubOrder {
                                                            p1: no_ovf,
                                                            p2: None,
                                                            p3: None,
                                                        },
                                                    ) {
                                                        let _ = self.try_emit(
                                                            dag,
                                                            Constraint::Ule { a: term, b },
                                                            ProofRule::OrderBasic {
                                                                p1: Some(u_t_sum),
                                                                p2: Some(u_add_b),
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
                } else if let Some(SymNode::AddrVal {
                    base: Some(x),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) = dag.nodes.get(a as usize).copied()
                {
                    if disp > 0 && disp < (1u64 << 48) && cb >= disp {
                        if let Some(mx) = self.tight_const_max_of(dag, x) {
                            if mx.checked_add(disp).is_some() && mx > cb - disp {
                                let _ = emit_disp_sub_ub(self, dag, x, disp);
                            }
                        }
                    }
                }
            } else if dag.const_of(b).is_none() {
                // `Ule(AddrVal(x, +disp), b)` with `Ule(b, Const(cb))` (`disp <= cb < 2^32`):
                // bridge to `Ule(AddrVal(x, +disp), Const(cb))` so `x <= cb - disp` follows
                // (e.g. `5 + rec_len <= record.len() <= 2048` in `decrypt_tls13_record`).
                if let Some(SymNode::AddrVal {
                    base: Some(x),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) = dag.nodes.get(a as usize).copied()
                {
                    if disp > 0 && disp < (1u64 << 48) {
                        let mx_ok = self
                            .tight_const_max_of(dag, x)
                            .filter(|mx| mx.checked_add(disp).is_some());
                        let mut best_b_const: Option<(u64, u16, u16)> = None;
                        let mut var_ubs: [(u16, u16); 6] = [(0, 0); 6];
                        let mut var_ub_len = 0usize;
                        if let Some(v) = self.ule_by_lhs.get(&b) {
                            for &st in v {
                                if let Constraint::Ule { a: lhs_st, b: rhs } =
                                    self.steps[st as usize].out
                                {
                                    if lhs_st != b || rhs == b || rhs == a {
                                        continue;
                                    }
                                    if let Some(cb) = dag.const_of(rhs) {
                                        if let Some(mx) = mx_ok {
                                            if cb >= disp
                                                && cb < (1u64 << 32)
                                                && mx > cb - disp
                                                && best_b_const
                                                    .is_none_or(|(best_cb, _, _)| cb < best_cb)
                                            {
                                                best_b_const = Some((cb, rhs, st));
                                            }
                                        }
                                    } else if var_ub_len < var_ubs.len()
                                        && matches!(
                                            dag.nodes.get(rhs as usize),
                                            Some(SymNode::Var(_))
                                        )
                                    {
                                        var_ubs[var_ub_len] = (rhs, st);
                                        var_ub_len += 1;
                                    }
                                }
                            }
                        }
                        if let Some((_cb, rhs_c, u_b_c)) = best_b_const {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a, b: rhs_c },
                                ProofRule::OrderBasic {
                                    p1: Some(p_idx),
                                    p2: Some(u_b_c),
                                },
                            );
                        }
                        // Also bridge `Ule(AddrVal(x, +disp), b)` + `Ule(b, Var)`
                        // so 2-hop sub-slice bounds (`5 + body_len <= arg_len <= rec_len`
                        // or `issuer_start + 81 <= cert_len <= der_len`) reach
                        // `ule_by_rhs[der_len]` even when `x` has no constant max.
                        for &(rhs_v, u_b_v) in &var_ubs[..var_ub_len] {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a, b: rhs_v },
                                ProofRule::OrderBasic {
                                    p1: Some(p_idx),
                                    p2: Some(u_b_v),
                                },
                            );
                        }
                    }
                }
            }
        }
        // Symmetric trigger: when `Ule(lhs, b)` arrives after
        // `Eq(lhs, AddrVal(x, +disp))`, transport to `Ule(AddrVal(x, +disp), b)`.
        let lhs_eq_bridgeable = matches!(
            dag.nodes.get(a as usize),
            Some(
                SymNode::Var(_)
                    | SymNode::AddrVal {
                        base: Some(_),
                        index: Some(_),
                        disp: 0,
                        mask: u64::MAX,
                        ..
                    }
                    | SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        cf_in: AbsFlagPub::Const(false),
                        ..
                    }
            )
        );
        if self.steps.len() < 2500 && lhs_eq_bridgeable {
            let eq_av_cands: Vec<(u16, u16, bool)> = self
                .eq_adj
                .get(&a)
                .into_iter()
                .flatten()
                .filter(|&&(m, _, _)| {
                    m != b
                        && matches!(
                            dag.nodes.get(m as usize),
                            Some(SymNode::AddrVal {
                                base: Some(_),
                                index: None,
                                disp,
                                mask: u64::MAX,
                                ..
                            }) if *disp > 0 && *disp < (1u64 << 48)
                        )
                })
                .copied()
                .take(4)
                .collect();
            for (av_n, eq_si, is_fwd) in eq_av_cands {
                let eq_a_av = if is_fwd {
                    Some(eq_si)
                } else {
                    self.emit_eq_sym(dag, eq_si)
                };
                if let Some(eq_a_av) = eq_a_av {
                    let _ = self.try_emit(
                        dag,
                        Constraint::Ule { a: av_n, b },
                        ProofRule::SubstConstraint {
                            c_idx: p_idx,
                            eq_idx: eq_a_av,
                        },
                    );
                }
            }
        }
        // `Ule(Sub(x, c), b) && Ule(c, x) && NoOverflowAdd(b, c) ==> Ule(x, Add(b, c))`
        if wave <= 1
            && self.steps.len() < 1500
            && !matches!(
                dag.nodes.get(b as usize),
                Some(
                    SymNode::AluVal {
                        bin_op: AluOp::Add,
                        ..
                    } | SymNode::AddrVal { .. }
                )
            )
        {
            if let Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: sx,
                b: sc,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(a as usize).copied()
            {
                if self.find_step(&Constraint::Ule { a: sc, b: sx }).is_some() {
                    if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, b, sc, 1) {
                        if let Some(u_cc) = self.prove_ule_depth(dag, sc, sc, 0) {
                            let lhs_sum = dag.alu_val(Width::W64, AluOp::Add, a, sc);
                            let rhs_sum = dag.alu_val(Width::W64, AluOp::Add, b, sc);
                            if let Some(u_sum) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: lhs_sum,
                                    b: rhs_sum,
                                },
                                ProofRule::AddSubOrder {
                                    p1: p_idx,
                                    p2: Some(u_cc),
                                    p3: Some(no_ovf),
                                },
                            ) {
                                if let Some(eq_x) = self.prove_eq(dag, lhs_sum, sx) {
                                    if let Some(u_x_rhs) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: sx, b: rhs_sum },
                                        ProofRule::SubstConstraint {
                                            c_idx: u_sum,
                                            eq_idx: eq_x,
                                        },
                                    ) {
                                        if dag.const_of(b).is_some() && dag.const_of(sc).is_some() {
                                            if let Some(ev) = dag.eval_ground_u64(rhs_sum) {
                                                let end_c = dag.const_u64(ev);
                                                if let Some(eq_rhs) =
                                                    self.prove_eq(dag, rhs_sum, end_c)
                                                {
                                                    let _ = self.try_emit(
                                                        dag,
                                                        Constraint::Ule { a: sx, b: end_c },
                                                        ProofRule::SubstConstraint {
                                                            c_idx: u_x_rhs,
                                                            eq_idx: eq_rhs,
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
        if wave <= 1 && self.steps.len() < 1500 {
            let pair_opt = dag.const_of(b).and_then(|rl_val| {
                let pair = match dag.nodes.get(a as usize).copied() {
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: ax,
                        b: ay,
                        cf_in: AbsFlagPub::Const(false),
                    })
                    | Some(SymNode::AddrVal {
                        base: Some(ax),
                        index: Some(ay),
                        scale: 1,
                        disp: 0,
                        mask: u64::MAX,
                    }) => Some((ax, ay)),
                    _ => None,
                }?;
                let no_ovf = self
                    .find_step(&Constraint::NoOverflowAdd {
                        a: pair.0,
                        b: pair.1,
                    })
                    .or_else(|| {
                        self.find_step(&Constraint::NoOverflowAdd {
                            a: pair.1,
                            b: pair.0,
                        })
                    })?;
                Some((rl_val, pair, no_ovf))
            });
            if let Some((rl_val, (ax, ay), no_ovf)) = pair_opt {
                for (sub_n, len) in [(ax, ay), (ay, ax)] {
                    let Some(SymNode::AluVal {
                        bin_op: AluOp::Sub,
                        w: Width::W64,
                        a: p,
                        b: rb,
                        cf_in: AbsFlagPub::Const(false),
                    }) = dag.nodes.get(sub_n as usize).copied()
                    else {
                        continue;
                    };
                    let Some(rb_val) = dag.const_of(rb).filter(|&v| v > 0) else {
                        continue;
                    };
                    let Some(end_val) = rb_val.checked_add(rl_val) else {
                        continue;
                    };
                    if self.find_step(&Constraint::Ule { a: rb, b: p }).is_none() {
                        continue;
                    }

                    if let Some(u_len_a) = self.try_emit(
                        dag,
                        Constraint::Ule { a: len, b: a },
                        ProofRule::AddSubOrder {
                            p1: no_ovf,
                            p2: None,
                            p3: None,
                        },
                    ) {
                        let _ = self.try_emit(
                            dag,
                            Constraint::Ule { a: len, b },
                            ProofRule::OrderBasic {
                                p1: Some(u_len_a),
                                p2: Some(p_idx),
                            },
                        );
                    }

                    let end_c = dag.const_u64(end_val);
                    let u_rb_rb = self.try_emit(
                        dag,
                        Constraint::Ule { a: rb, b: rb },
                        ProofRule::OrderBasic { p1: None, p2: None },
                    );
                    let sum_sub_rb = dag.alu_val(Width::W64, AluOp::Add, sub_n, rb);
                    let eq_sub_rb = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: sum_sub_rb,
                            b: p,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    );

                    let sub_len = dag.alu_val(Width::W64, AluOp::Add, sub_n, len);
                    let u_sublen_rl = if sub_len == a {
                        Some(p_idx)
                    } else {
                        self.prove_eq(dag, a, sub_len).and_then(|eq_a| {
                            self.try_emit(
                                dag,
                                Constraint::Ule { a: sub_len, b },
                                ProofRule::SubstConstraint {
                                    c_idx: p_idx,
                                    eq_idx: eq_a,
                                },
                            )
                        })
                    };
                    let no_ovf_rb_b = self.prove_no_overflow_add_depth(dag, rb, b, 2);
                    let no_ovf_sub_len = self
                        .find_step(&Constraint::NoOverflowAdd { a: sub_n, b: len })
                        .or_else(|| {
                            self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a: sub_n, b: len },
                                ProofRule::OverflowAndRegion {
                                    p1: no_ovf,
                                    p2: None,
                                    p3: None,
                                    p4: None,
                                },
                            )
                        });
                    let no_ovf_p_len_opt =
                        match (u_sublen_rl, u_rb_rb, no_ovf_rb_b, no_ovf_sub_len, eq_sub_rb) {
                            (Some(u_sl), Some(u_rr), Some(no_rb_b), Some(no_sl), Some(eq_sr)) => {
                                self.try_emit(
                                    dag,
                                    Constraint::NoOverflowAdd { a: rb, b: sub_len },
                                    ProofRule::OverflowAndRegion {
                                        p1: no_rb_b,
                                        p2: Some(u_rr),
                                        p3: Some(u_sl),
                                        p4: None,
                                    },
                                )
                                .and_then(|no_rb_sublen| {
                                    self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd {
                                            a: sum_sub_rb,
                                            b: len,
                                        },
                                        ProofRule::OverflowAndRegion {
                                            p1: no_sl,
                                            p2: Some(no_rb_sublen),
                                            p3: None,
                                            p4: None,
                                        },
                                    )
                                })
                                .and_then(|no_sum_len| {
                                    self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd { a: p, b: len },
                                        ProofRule::SubstConstraint {
                                            c_idx: no_sum_len,
                                            eq_idx: eq_sr,
                                        },
                                    )
                                })
                            }
                            _ => None,
                        };

                    let len_sub = dag.alu_val(Width::W64, AluOp::Add, len, sub_n);
                    let u_lensub_rl = if len_sub == a {
                        Some(p_idx)
                    } else {
                        self.prove_eq(dag, a, len_sub).and_then(|eq_a| {
                            self.try_emit(
                                dag,
                                Constraint::Ule { a: len_sub, b },
                                ProofRule::SubstConstraint {
                                    c_idx: p_idx,
                                    eq_idx: eq_a,
                                },
                            )
                        })
                    };
                    let no_ovf_b_rb = self.prove_no_overflow_add_depth(dag, b, rb, 2);
                    let u_plen_end_opt = match (u_lensub_rl, u_rb_rb, no_ovf_b_rb, eq_sub_rb) {
                        (Some(u_ls), Some(u_rr), Some(no_br), Some(eq_sr)) => {
                            let lhs_sum = dag.alu_val(Width::W64, AluOp::Add, len_sub, rb);
                            let rhs_sum = dag.alu_val(Width::W64, AluOp::Add, b, rb);
                            let mid = dag.alu_val(Width::W64, AluOp::Add, len, sum_sub_rb);
                            let add_len_p = dag.alu_val(Width::W64, AluOp::Add, len, p);
                            let add_p_len = dag.alu_val(Width::W64, AluOp::Add, p, len);
                            let eq_assoc = self.try_emit(
                                dag,
                                Constraint::Eq { a: lhs_sum, b: mid },
                                ProofRule::RingAddrId { aux_node: None },
                            );
                            let eq_cong = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: mid,
                                    b: add_len_p,
                                },
                                ProofRule::Congruence {
                                    eq1: Some(eq_sr),
                                    eq2: None,
                                    eq3: None,
                                    feq: None,
                                },
                            );
                            let eq_comm = if add_len_p == add_p_len {
                                Some(self.emit_eq_refl(dag, add_p_len))
                            } else {
                                self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: add_len_p,
                                        b: add_p_len,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                            };
                            let eq_lhs_1 = self.chain_eq(dag, eq_assoc, eq_cong);
                            self.chain_eq(dag, eq_lhs_1, eq_comm).and_then(|eq_lhs| {
                                let u_sum = self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: lhs_sum,
                                        b: rhs_sum,
                                    },
                                    ProofRule::AddSubOrder {
                                        p1: u_ls,
                                        p2: Some(u_rr),
                                        p3: Some(no_br),
                                    },
                                )?;
                                let u_pr = self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: add_p_len,
                                        b: rhs_sum,
                                    },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_sum,
                                        eq_idx: eq_lhs,
                                    },
                                )?;
                                let eq_rhs = self.prove_eq(dag, rhs_sum, end_c)?;
                                self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: add_p_len,
                                        b: end_c,
                                    },
                                    ProofRule::SubstConstraint {
                                        c_idx: u_pr,
                                        eq_idx: eq_rhs,
                                    },
                                )
                            })
                        }
                        _ => None,
                    };

                    if let (Some(no_pl), Some(u_ple)) = (no_ovf_p_len_opt, u_plen_end_opt) {
                        let add_p_len = dag.alu_val(Width::W64, AluOp::Add, p, len);
                        if let Some(u_p_pl) = self.try_emit(
                            dag,
                            Constraint::Ule { a: p, b: add_p_len },
                            ProofRule::AddSubOrder {
                                p1: no_pl,
                                p2: None,
                                p3: None,
                            },
                        ) {
                            let _ = self.try_emit(
                                dag,
                                Constraint::Ule { a: p, b: end_c },
                                ProofRule::OrderBasic {
                                    p1: Some(u_p_pl),
                                    p2: Some(u_ple),
                                },
                            );
                        }
                    }
                }
            }
        }
    }
}
