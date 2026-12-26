//! Memory region disjointness proof tactics.

use super::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub fn prove_disjoint(
        &mut self,
        dag: &mut SymDag,
        base1: u16,
        len1: u16,
        base2: u16,
        len2: u16,
    ) -> Option<u16> {
        let target = Constraint::Disjoint {
            b1: base1,
            l1: len1,
            b2: base2,
            l2: len2,
        };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        if let Some(rev) = self.find_step(&Constraint::Disjoint {
            b1: base2,
            l1: len2,
            b2: base1,
            l2: len1,
        }) {
            return self.try_emit(
                dag,
                target,
                ProofRule::DisjointRule {
                    p1: rev,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            );
        }
        let const_0 = dag.const_u64(0);
        if let Some(eq_z1) = self.prove_eq(dag, len1, const_0) {
            if let Some(s) = self.try_emit(
                dag,
                target,
                ProofRule::DisjointRule {
                    p1: eq_z1,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            ) {
                return Some(s);
            }
        }
        if let Some(eq_z2) = self.prove_eq(dag, len2, const_0) {
            if let Some(s) = self.try_emit(
                dag,
                target,
                ProofRule::DisjointRule {
                    p1: eq_z2,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            ) {
                return Some(s);
            }
        }
        if let Some(s) = self.try_disjoint_from_order(dag, base1, len1, base2, len2) {
            return Some(s);
        }
        if let Some(rev) = self.try_disjoint_from_order(dag, base2, len2, base1, len1) {
            return self.try_emit(
                dag,
                target,
                ProofRule::DisjointRule {
                    p1: rev,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            );
        }
        if let Some(s) = self.try_disjoint_subrange_both(dag, base1, len1, base2, len2) {
            return Some(s);
        }
        if let Some(s) = self.try_disjoint_via_sub_parent(dag, base1, len1, base2, len2) {
            return Some(s);
        }
        if let Some(rev) = self.try_disjoint_via_sub_parent(dag, base2, len2, base1, len1) {
            return self.try_emit(
                dag,
                target,
                ProofRule::DisjointRule {
                    p1: rev,
                    p2: None,
                    p3: None,
                    p4: None,
                    p5: None,
                },
            );
        }
        None
    }
    /// If `b1 == pb1 + off` (directly or via `eq_adj`) and `l1 == pl1 - off`, prove
    /// `Disjoint(pb1, pl1, b2, l2)` first and narrow the left interval to `(b1, l1)`.
    fn try_disjoint_via_sub_parent(
        &mut self,
        dag: &mut SymDag,
        b1: u16,
        l1: u16,
        b2: u16,
        l2: u16,
    ) -> Option<u16> {
        let SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: pl1,
            b: off1,
            cf_in: AbsFlagPub::Const(false),
        } = dag.nodes.get(l1 as usize).copied()?
        else {
            return None;
        };
        let mut cands: Vec<u16> = vec![b1];
        if let Some(adj) = self.eq_adj.get(&b1) {
            for &(nb, _, _) in adj {
                if !cands.contains(&nb) {
                    cands.push(nb);
                }
            }
        }
        for cand in cands {
            let pb1_opt = match dag.nodes.get(cand as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                }) if b == off1 => Some(a),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                }) if a == off1 => Some(b),
                _ => None,
            };
            let Some(pb1) = pb1_opt else {
                continue;
            };
            if pb1 == b1 {
                continue;
            }
            let disj_p = self
                .find_step(&Constraint::Disjoint {
                    b1: pb1,
                    l1: pl1,
                    b2,
                    l2,
                })
                .or_else(|| self.try_disjoint_from_order(dag, pb1, pl1, b2, l2))
                .or_else(|| {
                    let rev = self.try_disjoint_from_order(dag, b2, l2, pb1, pl1)?;
                    self.try_emit(
                        dag,
                        Constraint::Disjoint {
                            b1: pb1,
                            l1: pl1,
                            b2,
                            l2,
                        },
                        ProofRule::DisjointRule {
                            p1: rev,
                            p2: None,
                            p3: None,
                            p4: None,
                            p5: None,
                        },
                    )
                });
            if let Some(dp) = disj_p {
                if let Some(res) = self.narrow_disjoint_left(dag, dp, pb1, pl1, b2, l2, b1, l1) {
                    return Some(res);
                }
            }
        }
        None
    }
    fn try_disjoint_from_order(
        &mut self,
        dag: &mut SymDag,
        b1: u16,
        l1: u16,
        b2: u16,
        l2: u16,
    ) -> Option<u16> {
        if let (Some(cb1), Some(cl1), Some(cb2)) = (
            dag.eval_ground_u64(b1),
            dag.eval_ground_u64(l1),
            dag.eval_ground_u64(b2),
        ) {
            if cb1.checked_add(cl1).is_some_and(|end1| end1 <= cb2) {
                if let Some(no_ovf) = self.prove_no_overflow_add(dag, b1, l1) {
                    let sum_b1_l1 = dag.alu_val(Width::W64, AluOp::Add, b1, l1);
                    if let Some(ule_s) = self.prove_ule(dag, sum_b1_l1, b2) {
                        return self.try_emit(
                            dag,
                            Constraint::Disjoint { b1, l1, b2, l2 },
                            ProofRule::DisjointRule {
                                p1: no_ovf,
                                p2: Some(ule_s),
                                p3: None,
                                p4: None,
                                p5: None,
                            },
                        );
                    }
                }
            }
        }
        let (r1, d1) = dag.as_base_plus_disp(b1);
        let (r2, d2) = dag.as_base_plus_disp(b2);
        if r1 == r2 {
            if let Some(cl1) = dag.const_of(l1) {
                let neg1 = 0u64.wrapping_sub(d1);
                let neg2 = 0u64.wrapping_sub(d2);
                if neg1 < (1u64 << 32) && neg2 < (1u64 << 32) && cl1 <= neg1 && (neg1 - cl1) >= neg2
                {
                    if let Some(no_ovf) = self.prove_no_overflow_add(dag, b1, l1) {
                        let sum_b1_l1 = dag.alu_val(Width::W64, AluOp::Add, b1, l1);
                        let rem_gap = (neg1 - cl1) - neg2;
                        let ule_step = if rem_gap == 0 {
                            let eq_s = self.prove_eq(dag, sum_b1_l1, b2)?;
                            self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: sum_b1_l1,
                                    b: b2,
                                },
                                ProofRule::OrderBasic {
                                    p1: Some(eq_s),
                                    p2: None,
                                },
                            )?
                        } else {
                            let gap_n = dag.const_u64(rem_gap);
                            let no_ovf_gap = self.prove_no_overflow_add(dag, sum_b1_l1, gap_n)?;
                            let gap_sum = dag.alu_val(Width::W64, AluOp::Add, sum_b1_l1, gap_n);
                            let u0 = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: sum_b1_l1,
                                    b: gap_sum,
                                },
                                ProofRule::AddSubOrder {
                                    p1: no_ovf_gap,
                                    p2: None,
                                    p3: None,
                                },
                            )?;
                            let eq_gap_b2 = self.prove_eq(dag, gap_sum, b2)?;
                            self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: sum_b1_l1,
                                    b: b2,
                                },
                                ProofRule::SubstConstraint {
                                    c_idx: u0,
                                    eq_idx: eq_gap_b2,
                                },
                            )?
                        };
                        return self.try_emit(
                            dag,
                            Constraint::Disjoint { b1, l1, b2, l2 },
                            ProofRule::DisjointRule {
                                p1: no_ovf,
                                p2: Some(ule_step),
                                p3: None,
                                p4: None,
                                p5: None,
                            },
                        );
                    }
                }
                if d1 < (1u64 << 32) && d2 < (1u64 << 32) && d1 + cl1 <= d2 {
                    if let Some(no_ovf) = self.prove_no_overflow_add(dag, b1, l1) {
                        let sum_b1_l1 = dag.alu_val(Width::W64, AluOp::Add, b1, l1);
                        if let Some(ule_s) = self.prove_ule(dag, sum_b1_l1, b2) {
                            return self.try_emit(
                                dag,
                                Constraint::Disjoint { b1, l1, b2, l2 },
                                ProofRule::DisjointRule {
                                    p1: no_ovf,
                                    p2: Some(ule_s),
                                    p3: None,
                                    p4: None,
                                    p5: None,
                                },
                            );
                        }
                    }
                }
            }
        }

        if let Some(no_ovf) = self.prove_no_overflow_add(dag, b1, l1) {
            let sum_b1_l1 = dag.alu_val(Width::W64, AluOp::Add, b1, l1);
            if let Some(ule_s) = self.prove_ule_depth(dag, sum_b1_l1, b2, 3) {
                return self.try_emit(
                    dag,
                    Constraint::Disjoint { b1, l1, b2, l2 },
                    ProofRule::DisjointRule {
                        p1: no_ovf,
                        p2: Some(ule_s),
                        p3: None,
                        p4: None,
                        p5: None,
                    },
                );
            }
        }

        None
    }
    fn try_disjoint_subrange_both(
        &mut self,
        dag: &mut SymDag,
        b1: u16,
        l1: u16,
        b2: u16,
        l2: u16,
    ) -> Option<u16> {
        let snap = self.steps.len();
        for idx in 0..snap {
            if let Constraint::Disjoint {
                b1: pb1,
                l1: pl1,
                b2: pb2,
                l2: pl2,
            } = self.steps[idx].out
            {
                if let Some(step_mid) =
                    self.narrow_disjoint_left(dag, idx as u16, pb1, pl1, pb2, pl2, b1, l1)
                {
                    if pb2 == b2 && pl2 == l2 {
                        return Some(step_mid);
                    }
                    let sym_mid = self.try_emit(
                        dag,
                        Constraint::Disjoint {
                            b1: pb2,
                            l1: pl2,
                            b2: b1,
                            l2: l1,
                        },
                        ProofRule::DisjointRule {
                            p1: step_mid,
                            p2: None,
                            p3: None,
                            p4: None,
                            p5: None,
                        },
                    )?;
                    if let Some(step_both) =
                        self.narrow_disjoint_left(dag, sym_mid, pb2, pl2, b1, l1, b2, l2)
                    {
                        return self.try_emit(
                            dag,
                            Constraint::Disjoint { b1, l1, b2, l2 },
                            ProofRule::DisjointRule {
                                p1: step_both,
                                p2: None,
                                p3: None,
                                p4: None,
                                p5: None,
                            },
                        );
                    }
                }
            }
        }
        None
    }
    #[allow(clippy::too_many_arguments)]
    fn narrow_disjoint_left(
        &mut self,
        dag: &mut SymDag,
        disj_step: u16,
        pb1: u16,
        pl1: u16,
        pb2: u16,
        pl2: u16,
        b1: u16,
        l1: u16,
    ) -> Option<u16> {
        if pb1 == b1 && pl1 == l1 {
            return Some(disj_step);
        }
        let (rb1, db1) = dag.as_base_plus_disp(b1);
        let (rpb1, dpb1) = dag.as_base_plus_disp(pb1);
        let off_n = if rb1 == rpb1 {
            let off = db1.wrapping_sub(dpb1);
            if off >= (1u64 << 32) {
                return None;
            }
            dag.const_u64(off)
        } else if let (Some(cb1), Some(cpb1)) = (dag.eval_ground_u64(b1), dag.eval_ground_u64(pb1))
        {
            if cb1 < cpb1 || (cb1 - cpb1) >= (1u64 << 32) {
                return None;
            }
            dag.const_u64(cb1 - cpb1)
        } else {
            let (cb1, _) = self.normalize_node(dag, b1);
            let mut cands: Vec<u16> = vec![b1, cb1];
            if let Some(adj) = self.eq_adj.get(&b1) {
                for &(nb, _, _) in adj {
                    if !cands.contains(&nb) {
                        cands.push(nb);
                    }
                }
            }
            if cb1 != b1 {
                if let Some(adj) = self.eq_adj.get(&cb1) {
                    for &(nb, _, _) in adj {
                        if !cands.contains(&nb) {
                            cands.push(nb);
                        }
                    }
                }
            }
            let mut found = None;
            for cand in cands {
                match dag.nodes.get(cand as usize).copied() {
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a,
                        b,
                        cf_in: AbsFlagPub::Const(false),
                    }) => {
                        if a == pb1 {
                            found = Some(b);
                            break;
                        } else if b == pb1 {
                            found = Some(a);
                            break;
                        } else if let Some(cpb) = dag.const_of(pb1) {
                            for (cs, ds) in [(a, b), (b, a)] {
                                if let Some(d) = dag.const_of(cs) {
                                    if d >= cpb && (d - cpb) < (1u64 << 32) {
                                        found = Some(if d == cpb {
                                            ds
                                        } else {
                                            dag.addr_offset(ds, d - cpb)
                                        });
                                        break;
                                    }
                                }
                            }
                            if found.is_some() {
                                break;
                            }
                        }
                    }
                    Some(SymNode::AddrVal {
                        base: Some(a),
                        index: Some(b),
                        scale: 1,
                        disp: 0,
                        mask: u64::MAX,
                    }) => {
                        if a == pb1 {
                            found = Some(b);
                            break;
                        } else if b == pb1 {
                            found = Some(a);
                            break;
                        }
                    }
                    Some(SymNode::AddrVal {
                        base: Some(ds),
                        index: None,
                        disp: d,
                        mask: u64::MAX,
                        ..
                    }) => {
                        if let Some(cpb) = dag.const_of(pb1) {
                            if d >= cpb && (d - cpb) < (1u64 << 32) {
                                found = Some(if d == cpb {
                                    ds
                                } else {
                                    dag.addr_offset(ds, d - cpb)
                                });
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
            found?
        };
        let rv = self.prove_region_valid(dag, pb1, pl1)?;
        let add_pb_off = dag.alu_val(Width::W64, AluOp::Add, pb1, off_n);
        let eq_b1 = self.prove_eq(dag, b1, add_pb_off)?;
        let no_ovf = self.prove_no_overflow_add(dag, off_n, l1)?;
        let off_plus_l1 = dag.alu_val(Width::W64, AluOp::Add, off_n, l1);
        let ule_end = self.prove_ule(dag, off_plus_l1, pl1)?;
        self.try_emit(
            dag,
            Constraint::Disjoint {
                b1,
                l1,
                b2: pb2,
                l2: pl2,
            },
            ProofRule::DisjointRule {
                p1: disj_step,
                p2: Some(rv),
                p3: Some(eq_b1),
                p4: Some(no_ovf),
                p5: Some(ule_end),
            },
        )
    }
}
