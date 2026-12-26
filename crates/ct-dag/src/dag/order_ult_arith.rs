//! Subtraction, constant-displacement, disjoint-mask, and additive `Ult` tactics.

use super::order_ult::const_add_diff_rec;
use super::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub(super) fn prove_ult_sub_and_disp(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        const_0: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ult { a, b };
        // `AddLtToLtSub`: `NoOverflowAdd(a, c) && Ult(a + c, sub_b) ==> Ult(a, sub_b - c)`
        let sub_rhs_opt = match dag.nodes.get(b as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: sub_b,
                b: sub_c,
                cf_in: AbsFlagPub::Const(false),
            }) => Some((sub_b, sub_c)),
            Some(SymNode::AddrVal {
                base: Some(sub_b),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) => {
                let c_neg = 0u64.wrapping_sub(disp);
                if c_neg > 0 && c_neg < (1u64 << 62) {
                    Some((sub_b, dag.const_u64(c_neg)))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some((sub_b, sub_c)) = sub_rhs_opt {
            let has_sub_b_upper = dag.const_of(sub_b).is_some()
                || self.ule_by_rhs.contains_key(&sub_b)
                || self.ult_by_rhs.contains_key(&sub_b);
            if has_sub_b_upper {
                let sub_depth = if dag.const_of(a).is_some() && dag.const_of(sub_b).is_some() {
                    depth - 1
                } else if dag.const_of(sub_c).is_some() || dag.const_of(a).is_some() {
                    (depth - 1).min(1)
                } else {
                    0
                };
                let sum_ac = dag.alu_val(Width::W64, AluOp::Add, a, sub_c);
                if let Some(ult_sum) = self.prove_ult_depth(dag, sum_ac, sub_b, sub_depth) {
                    if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, a, sub_c, depth - 1)
                    {
                        let diff_bc = dag.alu_val(Width::W64, AluOp::Sub, sub_b, sub_c);
                        if let Some(s_diff) = self.try_emit(
                            dag,
                            Constraint::Ult { a, b: diff_bc },
                            ProofRule::AddSubOrder {
                                p1: no_ovf,
                                p2: Some(ult_sum),
                                p3: None,
                            },
                        ) {
                            if diff_bc == b {
                                return Some(s_diff);
                            }
                            if let Some(eq_diff_b) = self.prove_eq(dag, diff_bc, b) {
                                if let Some(res) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::SubstConstraint {
                                        c_idx: s_diff,
                                        eq_idx: eq_diff_b,
                                    },
                                ) {
                                    return Some(res);
                                }
                            }
                        }
                    }
                }
            }
            if let Some(res) = self.prove_ord_const_sub_add_tree(dag, a, sub_b, sub_c, b, true) {
                return Some(res);
            }
        }

        // `x - k < b` whenever `1 <= k <= x <= b` (covers `Sub(x, Const(k))`, `AddrVal(x, -k)`,
        // and `Dec(x)` — e.g. `lea -1(%r15), %rcx; cmp %rdi, %rcx` in `x509_parse_spki`).
        if depth >= 1 {
            let dec_k_opt = match dag.nodes.get(a as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: sub_a,
                    b: sub_c,
                    cf_in: AbsFlagPub::Const(false),
                }) => dag
                    .const_of(sub_c)
                    .filter(|&k| k > 0 && k < (1u64 << 32))
                    .map(|k| (sub_a, sub_c, k)),
                Some(SymNode::AddrVal {
                    base: Some(sub_a),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) => {
                    let k = 0u64.wrapping_sub(disp);
                    if k > 0 && k < (1u64 << 32) {
                        Some((sub_a, dag.const_u64(k), k))
                    } else {
                        None
                    }
                }
                Some(SymNode::AddrVal {
                    base: Some(bx),
                    index: Some(ix),
                    scale: 1,
                    disp,
                    mask: u64::MAX,
                }) => {
                    let k = 0u64.wrapping_sub(disp);
                    if k > 0 && k < (1u64 << 32) {
                        let sum_bi = dag.addr_val(Some(bx), Some(ix), 1, 0, u64::MAX);
                        Some((sum_bi, dag.const_u64(k), k))
                    } else {
                        None
                    }
                }
                Some(SymNode::UnaryVal {
                    un_op: uws_x86_ct::isa::model::UnaryOp::Dec,
                    w: Width::W64,
                    a: sub_a,
                }) => Some((sub_a, dag.const_u64(1), 1)),
                _ => None,
            };
            if let Some((sub_a, sub_c, _k)) = dec_k_opt {
                if let (Some(u_c_a), Some(u_a_b)) = (
                    self.prove_ule_depth(dag, sub_c, sub_a, (depth - 1).min(2)),
                    self.prove_ule_depth(dag, sub_a, b, (depth - 1).min(2)),
                ) {
                    let sub_ac = dag.alu_val(Width::W64, AluOp::Sub, sub_a, sub_c);
                    let eq_sub_a_opt = if sub_ac == a {
                        Some(None)
                    } else {
                        self.prove_eq(dag, sub_ac, a).map(Some)
                    };
                    if let Some(eq_sub_a) = eq_sub_a_opt {
                        if let (Some(no_ovf_c_d), Some(ult_0_c)) = (
                            self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd {
                                    a: sub_c,
                                    b: sub_ac,
                                },
                                ProofRule::AddSubOrder {
                                    p1: u_c_a,
                                    p2: None,
                                    p3: None,
                                },
                            ),
                            self.try_emit(
                                dag,
                                Constraint::Ult {
                                    a: const_0,
                                    b: sub_c,
                                },
                                ProofRule::EvalConst {
                                    eq1: None,
                                    eq2: None,
                                    eq3: None,
                                },
                            ),
                        ) {
                            if let Some(no_ovf_d_c) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd {
                                    a: sub_ac,
                                    b: sub_c,
                                },
                                ProofRule::OverflowAndRegion {
                                    p1: no_ovf_c_d,
                                    p2: None,
                                    p3: None,
                                    p4: None,
                                },
                            ) {
                                let sum_dc = dag.alu_val(Width::W64, AluOp::Add, sub_ac, sub_c);
                                if let Some(ult_d_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ult {
                                        a: sub_ac,
                                        b: sum_dc,
                                    },
                                    ProofRule::AddSubOrder {
                                        p1: no_ovf_d_c,
                                        p2: Some(ult_0_c),
                                        p3: None,
                                    },
                                ) {
                                    if let Some(eq_sum_a) = self.prove_eq(dag, sum_dc, sub_a) {
                                        if let Some(ult_d_suba) = self.try_emit(
                                            dag,
                                            Constraint::Ult {
                                                a: sub_ac,
                                                b: sub_a,
                                            },
                                            ProofRule::SubstConstraint {
                                                c_idx: ult_d_sum,
                                                eq_idx: eq_sum_a,
                                            },
                                        ) {
                                            if let Some(ult_d_b) = self.try_emit(
                                                dag,
                                                Constraint::Ult { a: sub_ac, b },
                                                ProofRule::OrderBasic {
                                                    p1: Some(ult_d_suba),
                                                    p2: Some(u_a_b),
                                                },
                                            ) {
                                                if let Some(eq_s) = eq_sub_a {
                                                    if let Some(res) = self.try_emit(
                                                        dag,
                                                        target,
                                                        ProofRule::SubstConstraint {
                                                            c_idx: ult_d_b,
                                                            eq_idx: eq_s,
                                                        },
                                                    ) {
                                                        return Some(res);
                                                    }
                                                } else {
                                                    return Some(ult_d_b);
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

        // `Sub` on LHS: `Sub(sub_a, sub_c) < b` (or hoisted `Add(Sub(x, sub_c), z) == Sub(Add(z, x), sub_c) < b`):
        // When `Ule(sub_c, sub_a)` and `Ult(sub_a, lim)` where `lim == Add(r, sub_c)` (or `Add(sub_c, r)`)
        // and `Ule(r, b)`:
        //   `NoOverflowAdd(d, sub_c)` + `Ult(d + sub_c == sub_a, lim) ==> Ult(d, lim - sub_c == r) ==> Ult(d, b)`.
        let mut sub_lhs_cands: Vec<(u16, u16, u16, Option<u16>)> = Vec::new();
        match dag.nodes.get(a as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: sub_a,
                b: sub_c,
                cf_in: AbsFlagPub::Const(false),
            }) => {
                if depth >= 1 {
                    if let Some(k) = dag.const_of(sub_c) {
                        if k > 0 && k < (1u64 << 32) {
                            let lim = dag.addr_offset(b, k);
                            if let (Some(u_c_a), Some(ult_a_lim)) = (
                                self.prove_ule_depth(dag, sub_c, sub_a, 1),
                                self.prove_ult_depth(dag, sub_a, lim, (depth - 1).min(2)),
                            ) {
                                if let Some(no_ovf_c_a) = self.try_emit(
                                    dag,
                                    Constraint::NoOverflowAdd { a: sub_c, b: a },
                                    ProofRule::AddSubOrder {
                                        p1: u_c_a,
                                        p2: None,
                                        p3: None,
                                    },
                                ) {
                                    if let Some(no_ovf_a_c) = self.try_emit(
                                        dag,
                                        Constraint::NoOverflowAdd { a, b: sub_c },
                                        ProofRule::OverflowAndRegion {
                                            p1: no_ovf_c_a,
                                            p2: None,
                                            p3: None,
                                            p4: None,
                                        },
                                    ) {
                                        let a_plus_c =
                                            dag.alu_val(Width::W64, AluOp::Add, a, sub_c);
                                        if let Some(eq_ac_suba) =
                                            self.prove_eq(dag, a_plus_c, sub_a)
                                        {
                                            if let Some(eq_suba_ac) =
                                                self.emit_eq_sym(dag, eq_ac_suba)
                                            {
                                                if let Some(ult_ac_lim) = self.try_emit(
                                                    dag,
                                                    Constraint::Ult {
                                                        a: a_plus_c,
                                                        b: lim,
                                                    },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: ult_a_lim,
                                                        eq_idx: eq_suba_ac,
                                                    },
                                                ) {
                                                    let lim_sub_c = dag.alu_val(
                                                        Width::W64,
                                                        AluOp::Sub,
                                                        lim,
                                                        sub_c,
                                                    );
                                                    if let Some(ult_a_lsc) = self.try_emit(
                                                        dag,
                                                        Constraint::Ult { a, b: lim_sub_c },
                                                        ProofRule::AddSubOrder {
                                                            p1: no_ovf_a_c,
                                                            p2: Some(ult_ac_lim),
                                                            p3: None,
                                                        },
                                                    ) {
                                                        if let Some(eq_lsc_b) =
                                                            self.prove_eq(dag, lim_sub_c, b)
                                                        {
                                                            if let Some(res) = self.try_emit(
                                                                dag,
                                                                Constraint::Ult { a, b },
                                                                ProofRule::SubstConstraint {
                                                                    c_idx: ult_a_lsc,
                                                                    eq_idx: eq_lsc_b,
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
                if depth >= 2 && dag.const_of(sub_c).is_none() {
                    if self.ule_by_lhs.contains_key(&sub_c) {
                        sub_lhs_cands.push((a, sub_a, sub_c, None));
                    }
                    if matches!(
                        dag.nodes.get(sub_a as usize),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            cf_in: AbsFlagPub::Const(false),
                            ..
                        })
                    ) {
                        // Nested subtraction e.g. `((pos - p1) - p0) - p2 == pos - p3_start`:
                        // also try any existing `Sub(sx, sy)` in `dag.nodes` with `sy` in `ule_by_lhs`
                        // that equals `a` (even when `sub_c` itself happens to be in `ule_by_lhs`).
                        let eq_sub_cands: Vec<(u16, u16, u16)> = dag
                            .nodes
                            .iter()
                            .enumerate()
                            .filter_map(|(ni, &nd)| {
                                if let SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: sx,
                                    b: sy,
                                    cf_in: AbsFlagPub::Const(false),
                                } = nd
                                {
                                    if (ni as u16) != a
                                        && dag.const_of(sy).is_none()
                                        && self.ule_by_lhs.contains_key(&sy)
                                    {
                                        return Some((ni as u16, sx, sy));
                                    }
                                }
                                None
                            })
                            .collect();
                        for (sn, sx, sy) in eq_sub_cands {
                            if let Some(eq_a_sn) = self.prove_eq(dag, a, sn) {
                                sub_lhs_cands.push((sn, sx, sy, Some(eq_a_sn)));
                            }
                        }
                    }
                }
            }
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: add_l,
                b: add_r,
                cf_in: AbsFlagPub::Const(false),
            }) if depth >= 2 => {
                let sub_pair = match (
                    dag.nodes.get(add_l as usize).copied(),
                    dag.nodes.get(add_r as usize).copied(),
                ) {
                    (
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: sx,
                            b: sy,
                            cf_in: AbsFlagPub::Const(false),
                        }),
                        _,
                    ) => Some((add_l, sx, sy, add_r, true)),
                    (
                        _,
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: sx,
                            b: sy,
                            cf_in: AbsFlagPub::Const(false),
                        }),
                    ) => Some((add_r, sx, sy, add_l, false)),
                    _ => None,
                };
                if let Some((sub_xy, sx, sy, z, need_comm)) = sub_pair {
                    if dag.const_of(sy).is_none() && self.ule_by_lhs.contains_key(&sy) {
                        let z_plus_sub = if need_comm {
                            dag.alu_val(Width::W64, AluOp::Add, z, sub_xy)
                        } else {
                            a
                        };
                        let s_comm = if need_comm {
                            self.try_emit(
                                dag,
                                Constraint::Eq { a, b: z_plus_sub },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                        } else {
                            None
                        };
                        if !need_comm || s_comm.is_some() {
                            let zx = dag.alu_val(Width::W64, AluOp::Add, z, sx);
                            let sub_zx_y = dag.alu_val(Width::W64, AluOp::Sub, zx, sy);
                            if let Some(s_ring_fwd) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: sub_zx_y,
                                    b: z_plus_sub,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                if let Some(s_ring) = self.emit_eq_sym(dag, s_ring_fwd) {
                                    if let Some(eq_a_sub) = self.chain_eq(dag, s_comm, Some(s_ring))
                                    {
                                        sub_lhs_cands.push((sub_zx_y, zx, sy, Some(eq_a_sub)));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        for (sub_node, raw_sub_a, sub_c, eq_a_to_sub) in sub_lhs_cands {
            // Collect `(lim, r)` candidates from `dag.nodes` where `lim == Add(r, sub_c)` or `Add(sub_c, r)`
            // and `Ule(r, b)` holds, paired with `pos` candidates from `ule_by_lhs[sub_c]` (`sub_c <= pos`,
            // with `raw_sub_a == pos`) or `raw_sub_a` itself.
            let lim_cands: Vec<(u16, u16)> = dag
                .nodes
                .iter()
                .enumerate()
                .filter_map(|(ni, &nd)| match nd {
                    SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: lx,
                        b: ly,
                        cf_in: AbsFlagPub::Const(false),
                    }
                    | SymNode::AddrVal {
                        base: Some(lx),
                        index: Some(ly),
                        scale: 1,
                        disp: 0,
                        mask: u64::MAX,
                    } => {
                        if lx == sub_c {
                            Some((ni as u16, ly))
                        } else if ly == sub_c {
                            Some((ni as u16, lx))
                        } else {
                            None
                        }
                    }
                    _ => None,
                })
                .collect();
            let pos_cands: Vec<(u16, Option<u16>)> = {
                let mut v: Vec<(u16, Option<u16>)> = Vec::new();
                if let Some(ule_idxs) = self.ule_by_lhs.get(&sub_c).cloned() {
                    for si in ule_idxs {
                        if let Constraint::Ule { a: ua, b: pos } = self.steps[si as usize].out {
                            if ua == sub_c && !v.iter().any(|&(p, _)| p == pos) {
                                v.push((pos, Some(si)));
                            }
                        }
                    }
                }
                v
            };
            for (lim, r) in lim_cands {
                let Some(u_r_b) = self.prove_ule_depth(dag, r, b, 1) else {
                    continue;
                };
                for &(pos, u_c_pos_opt) in &pos_cands {
                    let eq_sub_a_pos = if raw_sub_a == pos {
                        None
                    } else {
                        match self.prove_eq(dag, raw_sub_a, pos) {
                            Some(e) => Some(e),
                            None => continue,
                        }
                    };
                    let Some(u_c_pos) =
                        u_c_pos_opt.or_else(|| self.prove_ule_depth(dag, sub_c, pos, 1))
                    else {
                        continue;
                    };
                    let Some(ult_pos_lim) = self.prove_ult_depth(dag, pos, lim, (depth - 1).min(2))
                    else {
                        continue;
                    };
                    let (eff_sub, eq_a_eff) = if let Some(eq_ap) = eq_sub_a_pos {
                        let pos_sub_c = dag.alu_val(Width::W64, AluOp::Sub, pos, sub_c);
                        let e_c = self.emit_eq_refl(dag, sub_c);
                        let Some(s_cong) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: sub_node,
                                b: pos_sub_c,
                            },
                            ProofRule::Congruence {
                                eq1: Some(eq_ap),
                                eq2: Some(e_c),
                                eq3: None,
                                feq: None,
                            },
                        ) else {
                            continue;
                        };
                        (pos_sub_c, self.chain_eq(dag, eq_a_to_sub, Some(s_cong)))
                    } else {
                        (sub_node, eq_a_to_sub)
                    };
                    if let Some(no_ovf_c_d) = self.try_emit(
                        dag,
                        Constraint::NoOverflowAdd {
                            a: sub_c,
                            b: eff_sub,
                        },
                        ProofRule::AddSubOrder {
                            p1: u_c_pos,
                            p2: None,
                            p3: None,
                        },
                    ) {
                        let no_ovf_d_c = self.try_emit(
                            dag,
                            Constraint::NoOverflowAdd {
                                a: eff_sub,
                                b: sub_c,
                            },
                            ProofRule::OverflowAndRegion {
                                p1: no_ovf_c_d,
                                p2: None,
                                p3: None,
                                p4: None,
                            },
                        );
                        if let Some(no_ovf_d_c) = no_ovf_d_c {
                            let d_plus_c = dag.alu_val(Width::W64, AluOp::Add, eff_sub, sub_c);
                            if let Some(eq_dc_pos) = self.prove_eq(dag, d_plus_c, pos) {
                                if let Some(eq_pos_dc) = self.emit_eq_sym(dag, eq_dc_pos) {
                                    if let Some(ult_dc_lim) = self.try_emit(
                                        dag,
                                        Constraint::Ult {
                                            a: d_plus_c,
                                            b: lim,
                                        },
                                        ProofRule::SubstConstraint {
                                            c_idx: ult_pos_lim,
                                            eq_idx: eq_pos_dc,
                                        },
                                    ) {
                                        let lim_sub_c =
                                            dag.alu_val(Width::W64, AluOp::Sub, lim, sub_c);
                                        if let Some(ult_d_lsc) = self.try_emit(
                                            dag,
                                            Constraint::Ult {
                                                a: eff_sub,
                                                b: lim_sub_c,
                                            },
                                            ProofRule::AddSubOrder {
                                                p1: no_ovf_d_c,
                                                p2: Some(ult_dc_lim),
                                                p3: None,
                                            },
                                        ) {
                                            if let Some(eq_lsc_r) = self.prove_eq(dag, lim_sub_c, r)
                                            {
                                                if let Some(ult_d_r) = self.try_emit(
                                                    dag,
                                                    Constraint::Ult { a: eff_sub, b: r },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: ult_d_lsc,
                                                        eq_idx: eq_lsc_r,
                                                    },
                                                ) {
                                                    if let Some(ult_d_b) = self.try_emit(
                                                        dag,
                                                        Constraint::Ult { a: eff_sub, b },
                                                        ProofRule::OrderBasic {
                                                            p1: Some(ult_d_r),
                                                            p2: Some(u_r_b),
                                                        },
                                                    ) {
                                                        if eff_sub == a {
                                                            return Some(ult_d_b);
                                                        }
                                                        if let Some(eq_eff_a) = eq_a_eff
                                                            .and_then(|e| self.emit_eq_sym(dag, e))
                                                        {
                                                            if let Some(res) = self.try_emit(
                                                                dag,
                                                                target,
                                                                ProofRule::SubstConstraint {
                                                                    c_idx: ult_d_b,
                                                                    eq_idx: eq_eff_a,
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
            }
        }

        // `Ult(x + d, b)` from existing `Ule(Add(x, Const(k)), b)` + `NoOverflowAdd(x, Const(k))` with `d < k`:
        // `Ule(x, x) && Ult(d, k) && NoOverflowAdd(x, k) ==> Ult(Add(x, d), Add(x, k)) <= b`.
        {
            let (ax_root, ax_disp) = dag.as_base_plus_disp(a);
            if ax_disp > 0 && ax_disp < 65536 {
                let cands: Vec<(u16, u16, u16)> = self
                    .ule_by_rhs
                    .get(&b)
                    .into_iter()
                    .flatten()
                    .filter_map(|&si| {
                        if let Constraint::Ule { a: lhs, .. } = self.steps[si as usize].out {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: p,
                                b: q,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(lhs as usize).copied()
                            {
                                if p == ax_root {
                                    if let Some(ck) = dag.const_of(q) {
                                        if ax_disp < ck {
                                            return Some((si, lhs, q));
                                        }
                                    }
                                }
                            }
                        }
                        None
                    })
                    .collect();
                for (u_xk_b, sum_xk, ck_n) in cands {
                    if let Some(no_ovf_xk) = self.find_step(&Constraint::NoOverflowAdd {
                        a: ax_root,
                        b: ck_n,
                    }) {
                        let d_n = dag.const_u64(ax_disp);
                        if let (Some(u_xx), Some(ult_dk)) = (
                            self.prove_ule_depth(dag, ax_root, ax_root, 0),
                            self.try_emit(
                                dag,
                                Constraint::Ult { a: d_n, b: ck_n },
                                ProofRule::EvalConst {
                                    eq1: None,
                                    eq2: None,
                                    eq3: None,
                                },
                            ),
                        ) {
                            let sum_xd = dag.alu_val(Width::W64, AluOp::Add, ax_root, d_n);
                            if let Some(ult_xd_xk) = self.try_emit(
                                dag,
                                Constraint::Ult {
                                    a: sum_xd,
                                    b: sum_xk,
                                },
                                ProofRule::AddSubOrder {
                                    p1: u_xx,
                                    p2: Some(ult_dk),
                                    p3: Some(no_ovf_xk),
                                },
                            ) {
                                if let Some(ult_xd_b) = self.try_emit(
                                    dag,
                                    Constraint::Ult { a: sum_xd, b },
                                    ProofRule::OrderBasic {
                                        p1: Some(ult_xd_xk),
                                        p2: Some(u_xk_b),
                                    },
                                ) {
                                    if sum_xd == a {
                                        return Some(ult_xd_b);
                                    }
                                    if let Some(eq_xd_a) = self.prove_eq(dag, sum_xd, a) {
                                        if let Some(res) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::SubstConstraint {
                                                c_idx: ult_xd_b,
                                                eq_idx: eq_xd_a,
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

        // Strip positive constant displacement `disp < cb`:
        // `Ult(inner, cb - disp) ==> Ult(inner + disp, cb)` (handles `AddrVal(x, y, 1, 80) < 120`
        // and `Add(AddrVal(x, 80), y) < 120` directly).
        if let Some(cb) = dag.const_of(b) {
            let disp_split = match dag.nodes.get(a as usize).copied() {
                Some(SymNode::AddrVal {
                    base: Some(x),
                    index: Some(y),
                    scale: 1,
                    disp,
                    mask: u64::MAX,
                }) if disp > 0 && disp < (1u64 << 32) && disp < cb => Some((
                    dag.alu_val(Width::W64, AluOp::Add, x, y),
                    Some((x, y)),
                    disp,
                )),
                Some(SymNode::AddrVal {
                    base: Some(x),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) if disp > 0 && disp < (1u64 << 32) && disp < cb => Some((x, None, disp)),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: la,
                    b: lb,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    let strip_const_disp = |dag: &SymDag, n: u16| -> Option<(u16, u64)> {
                        match dag.nodes.get(n as usize).copied() {
                            Some(SymNode::AddrVal {
                                base: Some(x),
                                index: None,
                                disp,
                                mask: u64::MAX,
                                ..
                            }) if disp > 0 && disp < (1u64 << 32) && disp < cb => Some((x, disp)),
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: ax,
                                b: ay,
                                cf_in: AbsFlagPub::Const(false),
                            }) => {
                                if let Some(d) = dag.const_of(ay) {
                                    if d > 0 && d < (1u64 << 32) && d < cb {
                                        return Some((ax, d));
                                    }
                                }
                                if let Some(d) = dag.const_of(ax) {
                                    if d > 0 && d < (1u64 << 32) && d < cb {
                                        return Some((ay, d));
                                    }
                                }
                                None
                            }
                            _ => None,
                        }
                    };
                    if let Some((x, disp)) = strip_const_disp(dag, la) {
                        Some((
                            dag.alu_val(Width::W64, AluOp::Add, x, lb),
                            Some((x, lb)),
                            disp,
                        ))
                    } else if let Some((x, disp)) = strip_const_disp(dag, lb) {
                        Some((
                            dag.alu_val(Width::W64, AluOp::Add, la, x),
                            Some((la, x)),
                            disp,
                        ))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((inner, xy_opt, disp)) = disp_split {
                let cb_rem = dag.const_u64(cb - disp);
                let ult_inner_opt =
                    self.prove_ult_depth(dag, inner, cb_rem, depth - 1)
                        .or_else(|| {
                            let (x, y) = xy_opt?;
                            let av0 = dag.addr_val(Some(x), Some(y), 1, 0, u64::MAX);
                            let u_av = self.prove_ult_depth(dag, av0, cb_rem, depth - 1)?;
                            let eq_av = self.prove_eq(dag, av0, inner)?;
                            self.try_emit(
                                dag,
                                Constraint::Ult {
                                    a: inner,
                                    b: cb_rem,
                                },
                                ProofRule::SubstConstraint {
                                    c_idx: u_av,
                                    eq_idx: eq_av,
                                },
                            )
                        });
                if let Some(ult_inner) = ult_inner_opt {
                    let disp_n = dag.const_u64(disp);
                    if let (Some(u_d), Some(no_ovf)) = (
                        self.prove_ule_depth(dag, disp_n, disp_n, 0),
                        self.try_emit(
                            dag,
                            Constraint::NoOverflowAdd {
                                a: disp_n,
                                b: cb_rem,
                            },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ),
                    ) {
                        let lhs_sum = dag.alu_val(Width::W64, AluOp::Add, disp_n, inner);
                        let rhs_sum = dag.alu_val(Width::W64, AluOp::Add, disp_n, cb_rem);
                        if let Some(ult_sum) = self.try_emit(
                            dag,
                            Constraint::Ult {
                                a: lhs_sum,
                                b: rhs_sum,
                            },
                            ProofRule::AddSubOrder {
                                p1: u_d,
                                p2: Some(ult_inner),
                                p3: Some(no_ovf),
                            },
                        ) {
                            let eq_l = self.prove_eq(dag, lhs_sum, a).or_else(|| {
                                let (x, y) = xy_opt?;
                                let av = dag.addr_val(Some(x), Some(y), 1, disp, u64::MAX);
                                let e1 = self.prove_eq(dag, lhs_sum, av)?;
                                let e2 = self.prove_eq(dag, av, a)?;
                                self.chain_eq(dag, Some(e1), Some(e2))
                            });
                            if let (Some(eq_l), Some(eq_r)) = (
                                eq_l,
                                self.try_emit(
                                    dag,
                                    Constraint::Eq { a: rhs_sum, b },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                ),
                            ) {
                                if let Some(res) = self.transport_binary_constraint(
                                    dag,
                                    ult_sum,
                                    lhs_sum,
                                    a,
                                    Some(eq_l),
                                    rhs_sum,
                                    b,
                                    Some(eq_r),
                                    |p, q| Constraint::Ult { a: p, b: q },
                                ) {
                                    return Some(res);
                                }
                            }
                        }
                    }
                }
            }
        }

        // `Ule(x, y) && Ult(dx, dy) && NoOverflowAdd(y, dy) ==> Ult(AddrVal(x, dx), AddrVal(y, dy))`
        // for `0 < dx < dy < 2^32` (e.g. `decode_der_integer_32`: `(ilen - v_iter) + 1 < ilen + 2`).
        if let (
            Some(SymNode::AddrVal {
                base: Some(ax),
                index: None,
                disp: dx,
                mask: u64::MAX,
                ..
            }),
            Some(SymNode::AddrVal {
                base: Some(by),
                index: None,
                disp: dy,
                mask: u64::MAX,
                ..
            }),
        ) = (
            dag.nodes.get(a as usize).copied(),
            dag.nodes.get(b as usize).copied(),
        ) {
            if dx > 0 && dx < dy && dy < (1u64 << 32) {
                let dx_n = dag.const_u64(dx);
                let dy_n = dag.const_u64(dy);
                if let (Some(u_xy), Some(ult_d), Some(no_ovf)) = (
                    self.prove_ule_depth(dag, ax, by, (depth - 1).min(2)),
                    self.try_emit(
                        dag,
                        Constraint::Ult { a: dx_n, b: dy_n },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ),
                    self.prove_no_overflow_add_depth(dag, by, dy_n, (depth - 1).min(2)),
                ) {
                    let lhs_sum = dag.alu_val(Width::W64, AluOp::Add, ax, dx_n);
                    let rhs_sum = dag.alu_val(Width::W64, AluOp::Add, by, dy_n);
                    if let Some(ult_sum) = self.try_emit(
                        dag,
                        Constraint::Ult {
                            a: lhs_sum,
                            b: rhs_sum,
                        },
                        ProofRule::AddSubOrder {
                            p1: u_xy,
                            p2: Some(ult_d),
                            p3: Some(no_ovf),
                        },
                    ) {
                        if let (Some(eq_l), Some(eq_r)) = (
                            self.prove_eq(dag, lhs_sum, a),
                            self.prove_eq(dag, rhs_sum, b),
                        ) {
                            if let Some(res) = self.transport_binary_constraint(
                                dag,
                                ult_sum,
                                lhs_sum,
                                a,
                                Some(eq_l),
                                rhs_sum,
                                b,
                                Some(eq_r),
                                |p, q| Constraint::Ult { a: p, b: q },
                            ) {
                                return Some(res);
                            }
                        }
                    }
                }
            }
        }

        None
    }

    pub(super) fn prove_ult_add_and_mask(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        const_0: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ult { a, b };
        // Disjoint-mask `AddMono`: `(x & m1) + q1 < (x & m1) + (x & m2) == x <= b`
        let mut split_pairs: [(u16, u16); 4] = [(0, 0); 4];
        let mut split_pairs_len = 0usize;
        match dag.nodes.get(a as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: x,
                b: y,
                cf_in: AbsFlagPub::Const(false),
            }) => {
                split_pairs[0] = (x, y);
                split_pairs[1] = (y, x);
                split_pairs_len = 2;
            }
            Some(SymNode::AddrVal {
                base: Some(x),
                index: Some(y),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            }) => {
                split_pairs[0] = (x, y);
                split_pairs[1] = (y, x);
                split_pairs_len = 2;
            }
            Some(SymNode::AddrVal {
                base: Some(x),
                index: Some(y),
                scale: 1,
                disp,
                mask: u64::MAX,
            }) if disp < (1u64 << 32) => {
                let yd = dag.addr_offset(y, disp);
                let xd = dag.addr_offset(x, disp);
                split_pairs[0] = (x, yd);
                split_pairs[1] = (yd, x);
                split_pairs[2] = (y, xd);
                split_pairs[3] = (xd, y);
                split_pairs_len = 4;
            }
            Some(SymNode::AddrVal {
                base: Some(x),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) if disp < (1u64 << 62) => {
                let dc = dag.const_u64(disp);
                split_pairs[0] = (x, dc);
                split_pairs[1] = (dc, x);
                split_pairs_len = 2;
            }
            _ => {}
        }
        if split_pairs_len > 0 {
            for &(p1, q1) in &split_pairs[..split_pairs_len] {
                // `AddMono` via bounded constant max of `q1`: if `q1 <= q_max`, `AddrVal(p1, q_max)`
                // already exists in `dag`, `NoOverflowAdd(p1, q_max)`, and `Ult(AddrVal(p1, q_max), b)`,
                // then `p1 + q1 <= p1 + q_max < b` (e.g. `i + j <= i + (needle_len - 1) < hay_len`).
                if dag.const_of(q1).is_none() {
                    if let Some(q_max) = self.tight_const_max_of(dag, q1) {
                        if q_max > 0 && q_max < 65536 {
                            if let Some(av_max) = dag.find(SymNode::AddrVal {
                                base: Some(p1),
                                index: None,
                                scale: 1,
                                disp: q_max,
                                mask: u64::MAX,
                            }) {
                                let c_qm = dag.const_u64(q_max);
                                if let (Some(ult_av_b), Some(u_q_qm), Some(no_ovf)) = (
                                    self.prove_ult_depth(dag, av_max, b, (depth - 1).min(2)),
                                    self.prove_ule_depth(dag, q1, c_qm, 1),
                                    self.prove_no_overflow_add_depth(dag, p1, c_qm, 1),
                                ) {
                                    if let Some(u_p1) = self.prove_ule_depth(dag, p1, p1, 0) {
                                        let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                                        let rhs_alu = dag.alu_val(Width::W64, AluOp::Add, p1, c_qm);
                                        if let Some(u_sums) = self.try_emit(
                                            dag,
                                            Constraint::Ule {
                                                a: lhs_alu,
                                                b: rhs_alu,
                                            },
                                            ProofRule::AddSubOrder {
                                                p1: u_p1,
                                                p2: Some(u_q_qm),
                                                p3: Some(no_ovf),
                                            },
                                        ) {
                                            if let Some(eq_r) = self.prove_eq(dag, rhs_alu, av_max)
                                            {
                                                if let Some(u_lhs_av) = self.try_emit(
                                                    dag,
                                                    Constraint::Ule {
                                                        a: lhs_alu,
                                                        b: av_max,
                                                    },
                                                    ProofRule::SubstConstraint {
                                                        c_idx: u_sums,
                                                        eq_idx: eq_r,
                                                    },
                                                ) {
                                                    if let Some(ult_lhs_b) = self.try_emit(
                                                        dag,
                                                        Constraint::Ult { a: lhs_alu, b },
                                                        ProofRule::OrderBasic {
                                                            p1: Some(u_lhs_av),
                                                            p2: Some(ult_av_b),
                                                        },
                                                    ) {
                                                        if lhs_alu == a {
                                                            return Some(ult_lhs_b);
                                                        }
                                                        if let Some(eq_l) =
                                                            self.prove_eq(dag, lhs_alu, a)
                                                        {
                                                            if let Some(res) = self.try_emit(
                                                                dag,
                                                                target,
                                                                ProofRule::SubstConstraint {
                                                                    c_idx: ult_lhs_b,
                                                                    eq_idx: eq_l,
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
                // `AddMono` via `b` itself or an existing bounded sum `Ule(sum_pr, b)` where `a`
                // and `sum_pr` share one or more nested `W64 Add` / `AddrVal(base, disp)` common
                // addends `(p_1, ..., p_k)` (`k <= 4`), plus `Ult(q_leaf, r_leaf)` and
                // `NoOverflowAdd(p_i, r_i)`:
                // e.g. `Ule((ptr - base) + slice_len, rdata_len)` + `Ult(i, slice_len) ==> Ult((ptr - base) + i, rdata_len)`
                // or `Ule(x + (y + (z + 127)), b)` + `Ult(2*i + 58, 127) ==> Ult(x + (y + (z + (2*i + 58))), b)`.
                let match_rhs_with_p =
                    |dag: &SymDag, node: u16, p: u16| -> Option<(Option<u16>, u64)> {
                        match dag.nodes.get(node as usize).copied() {
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: sx,
                                b: sy,
                                cf_in: AbsFlagPub::Const(false),
                            }) => {
                                if sx == p {
                                    return Some((Some(sy), 0));
                                } else if sy == p {
                                    return Some((Some(sx), 0));
                                }
                                if matches!(
                                    dag.nodes.get(p as usize),
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        cf_in: AbsFlagPub::Const(false),
                                        ..
                                    })
                                ) {
                                    if let Some(d) = const_add_diff_rec(dag, node, p, 14) {
                                        if d > 0 && d < (1u64 << 62) {
                                            return Some((None, d));
                                        }
                                    }
                                }
                                None
                            }
                            Some(SymNode::AddrVal {
                                base: Some(sx),
                                index: None,
                                scale: 1,
                                disp,
                                mask: u64::MAX,
                            }) if sx == p && disp > 0 && disp < (1u64 << 62) => Some((None, disp)),
                            _ => None,
                        }
                    };
                let mut sum_ub_cands: [(Option<u16>, u16, u16, u16, Option<u16>, u64); 8] =
                    [(None, 0, 0, 0, None, 0); 8];
                let mut sum_ub_len = 0usize;
                if let Some((r_opt, r_disp)) = match_rhs_with_p(dag, b, p1) {
                    sum_ub_cands[sum_ub_len] = (None, b, p1, q1, r_opt, r_disp);
                    sum_ub_len += 1;
                }
                if let Some(cands) = self.ule_by_rhs.get(&b) {
                    for &si in cands {
                        if sum_ub_len >= sum_ub_cands.len() {
                            break;
                        }
                        if let Constraint::Ule { a: sum_pr, b: ub } = self.steps[si as usize].out {
                            if ub == b {
                                if let Some((r_opt, r_disp)) = match_rhs_with_p(dag, sum_pr, p1) {
                                    sum_ub_cands[sum_ub_len] =
                                        (Some(si), sum_pr, p1, q1, r_opt, r_disp);
                                    sum_ub_len += 1;
                                } else if dag.const_of(p1).is_some_and(|c| c > 0 && c < 65536) {
                                    // Reassociate `Add(Const(c), Add(qx, qy))` -> `Add(qx, Add(qy, Const(c)))`
                                    // when `sum_pr` matches `qx` (e.g. `8 + (pos + (2*i + 1))` vs `pos + 78 <= len`).
                                    if let Some(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        a: qx,
                                        b: qy,
                                        cf_in: AbsFlagPub::Const(false),
                                    }) = dag.nodes.get(q1 as usize).copied()
                                    {
                                        for (rx, ry) in [(qx, qy), (qy, qx)] {
                                            if sum_ub_len >= sum_ub_cands.len() {
                                                break;
                                            }
                                            if let Some((r_opt, r_disp)) =
                                                match_rhs_with_p(dag, sum_pr, rx)
                                            {
                                                let q_comb =
                                                    dag.alu_val(Width::W64, AluOp::Add, ry, p1);
                                                sum_ub_cands[sum_ub_len] =
                                                    (Some(si), sum_pr, rx, q_comb, r_opt, r_disp);
                                                sum_ub_len += 1;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                for &(ule_sum_b_opt, sum_pr, p_eff, q_eff, r_opt, r_disp) in
                    &sum_ub_cands[..sum_ub_len]
                {
                    let mut chain: [(u16, u16, u16, u16, Option<u16>, u64); 4] =
                        [(0, 0, 0, 0, None, 0); 4];
                    chain[0] = (a, sum_pr, p_eff, q_eff, r_opt, r_disp);
                    let mut chain_len = 1usize;
                    let mut cur_q = q_eff;
                    let mut cur_r_opt = r_opt;
                    let mut cur_r_disp = r_disp;
                    while let Some(cur_r) = cur_r_opt {
                        if chain_len >= chain.len() {
                            break;
                        }
                        let Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: qx,
                            b: qy,
                            cf_in: AbsFlagPub::Const(false),
                        }) = dag.nodes.get(cur_q as usize).copied()
                        else {
                            break;
                        };
                        let next_step = if let Some((nr_opt, nr_disp)) =
                            match_rhs_with_p(dag, cur_r, qx)
                        {
                            Some((qx, qy, nr_opt, nr_disp))
                        } else if let Some((nr_opt, nr_disp)) = match_rhs_with_p(dag, cur_r, qy) {
                            Some((qy, qx, nr_opt, nr_disp))
                        } else {
                            None
                        };
                        let Some((np, nq, nr_opt, nr_disp)) = next_step else {
                            break;
                        };
                        chain[chain_len] = (cur_q, cur_r, np, nq, nr_opt, nr_disp);
                        chain_len += 1;
                        cur_q = nq;
                        cur_r_opt = nr_opt;
                        cur_r_disp = nr_disp;
                    }
                    let leaf_r = cur_r_opt.unwrap_or_else(|| dag.const_u64(cur_r_disp));
                    if let Some(mut ult_cur) = self.prove_ult_depth(dag, cur_q, leaf_r, depth - 1) {
                        let mut no_ovfs = [0u16; 4];
                        let mut cr_nodes = [0u16; 4];
                        let mut ok = true;
                        for idx in (0..chain_len).rev() {
                            let (_, _, cp, _, cr_opt, cr_disp) = chain[idx];
                            let cr = if idx + 1 == chain_len {
                                leaf_r
                            } else {
                                cr_opt.unwrap_or_else(|| dag.const_u64(cr_disp))
                            };
                            cr_nodes[idx] = cr;
                            let Some(no_ovf) =
                                self.prove_no_overflow_add_depth(dag, cp, cr, depth - 1)
                            else {
                                ok = false;
                                break;
                            };
                            no_ovfs[idx] = no_ovf;
                        }
                        if ok {
                            for idx in (0..chain_len).rev() {
                                let (lhs_n, rhs_n, cp, cq, _, _) = chain[idx];
                                let cr = cr_nodes[idx];
                                let no_ovf = no_ovfs[idx];
                                let Some(u_cp) = self.prove_ule_depth(dag, cp, cp, 0) else {
                                    ok = false;
                                    break;
                                };
                                let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, cp, cq);
                                let rhs_alu = dag.alu_val(Width::W64, AluOp::Add, cp, cr);
                                let Some(s_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ult {
                                        a: lhs_alu,
                                        b: rhs_alu,
                                    },
                                    ProofRule::AddSubOrder {
                                        p1: u_cp,
                                        p2: Some(ult_cur),
                                        p3: Some(no_ovf),
                                    },
                                ) else {
                                    ok = false;
                                    break;
                                };
                                let eq_l = if lhs_alu == lhs_n {
                                    None
                                } else {
                                    let Some(e) = self.prove_eq(dag, lhs_alu, lhs_n) else {
                                        ok = false;
                                        break;
                                    };
                                    Some(e)
                                };
                                let eq_r = if rhs_alu == rhs_n {
                                    None
                                } else {
                                    let Some(e) = self.prove_eq(dag, rhs_alu, rhs_n) else {
                                        ok = false;
                                        break;
                                    };
                                    Some(e)
                                };
                                let Some(s_step) = self.transport_binary_constraint(
                                    dag,
                                    s_sum,
                                    lhs_alu,
                                    lhs_n,
                                    eq_l,
                                    rhs_alu,
                                    rhs_n,
                                    eq_r,
                                    |x, y| Constraint::Ult { a: x, b: y },
                                ) else {
                                    ok = false;
                                    break;
                                };
                                ult_cur = s_step;
                            }
                        }
                        if ok {
                            if let Some(ule_sum_b) = ule_sum_b_opt {
                                if let Some(res) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::OrderBasic {
                                        p1: Some(ult_cur),
                                        p2: Some(ule_sum_b),
                                    },
                                ) {
                                    return Some(res);
                                }
                            } else {
                                return Some(ult_cur);
                            }
                        }
                    }
                }
                // `Sub`-cancellation for `Ult`: `p1 <= b_eff && q1 < b_eff - p1 ==> p1 + q1 < b_eff`
                // (guarded via O(1) `dag.find` so `Sub(b_eff, p1)` already exists in the DAG,
                // resolving `eq_beff_b` lazily to avoid invalidating `fail_cache` on misses).
                let mut sub_b_hits: [(u16, u16, Option<(u16, bool)>, Option<u16>); 16] =
                    [(0, 0, None, None); 16];
                let mut sub_b_len = 0usize;
                let mut push_sub_hit =
                    |cand: u16, eq_cand_seed: Option<(u16, bool)>, eq_b_seed: Option<u16>| {
                        if sub_b_len < sub_b_hits.len()
                            && !sub_b_hits[..sub_b_len]
                                .iter()
                                .any(|&(x, _, _, _)| x == cand)
                        {
                            if let Some(rem) = dag.find(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: cand,
                                b: p1,
                                cf_in: AbsFlagPub::Const(false),
                            }) {
                                sub_b_hits[sub_b_len] = (cand, rem, eq_cand_seed, eq_b_seed);
                                sub_b_len += 1;
                            }
                        }
                    };
                push_sub_hit(b, None, None);
                if let Some(eq_cands) = self.eq_adj.get(&b) {
                    for &(eb, eq_step, forward) in eq_cands {
                        if eb != b {
                            push_sub_hit(eb, Some((eq_step, forward)), None);
                        }
                    }
                }
                if let Some(&(g, nb, eq_b_nb)) = self.norm_cache.get(b as usize) {
                    if g == self.norm_cache_gen && nb != b && eq_b_nb.is_some() {
                        push_sub_hit(nb, None, eq_b_nb);
                        if let Some(eq_cands) = self.eq_adj.get(&nb) {
                            for &(eb, eq_step, forward) in eq_cands {
                                if eb != b && eb != nb {
                                    push_sub_hit(eb, Some((eq_step, forward)), eq_b_nb);
                                }
                            }
                        }
                    }
                }
                for &(b_eff, rem, eq_cand_seed, eq_b_seed) in &sub_b_hits[..sub_b_len] {
                    if let Some(u_p1_b) = self.prove_ule_depth(dag, p1, b_eff, depth - 1) {
                        if let Some(ult_q_rem) = self.prove_ult_depth(dag, q1, rem, depth - 1) {
                            if let Some(no_ovf) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a: p1, b: rem },
                                ProofRule::AddSubOrder {
                                    p1: u_p1_b,
                                    p2: None,
                                    p3: None,
                                },
                            ) {
                                let sum_p_rem = dag.alu_val(Width::W64, AluOp::Add, p1, rem);
                                if let Some(eq_sum_beff) = self.prove_eq(dag, sum_p_rem, b_eff) {
                                    let eq_beff_b = match (eq_cand_seed, eq_b_seed) {
                                        (None, None) => Some(None),
                                        (None, Some(s_b_nb)) => {
                                            self.emit_eq_sym(dag, s_b_nb).map(Some)
                                        }
                                        (Some((eq_step, fwd)), None) => {
                                            if fwd {
                                                self.emit_eq_sym(dag, eq_step).map(Some)
                                            } else {
                                                Some(Some(eq_step))
                                            }
                                        }
                                        (Some((eq_step, fwd)), Some(s_b_nb)) => {
                                            let e1 = if fwd {
                                                self.emit_eq_sym(dag, eq_step)
                                            } else {
                                                Some(eq_step)
                                            };
                                            let e2 = self.emit_eq_sym(dag, s_b_nb);
                                            match (e1, e2) {
                                                (Some(s1), Some(s2)) => {
                                                    self.chain_eq(dag, Some(s1), Some(s2)).map(Some)
                                                }
                                                _ => None,
                                            }
                                        }
                                    };
                                    let Some(eq_beff_b) = eq_beff_b else {
                                        continue;
                                    };
                                    let eq_sum_b = match eq_beff_b {
                                        None => Some(eq_sum_beff),
                                        Some(eb_b) => {
                                            self.chain_eq(dag, Some(eq_sum_beff), Some(eb_b))
                                        }
                                    };
                                    if let Some(eq_sum_b) = eq_sum_b {
                                        if let Some(u_p1) = self.prove_ule_depth(dag, p1, p1, 0) {
                                            let lhs_alu =
                                                dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                                            if let Some(s_sum) = self.try_emit(
                                                dag,
                                                Constraint::Ult {
                                                    a: lhs_alu,
                                                    b: sum_p_rem,
                                                },
                                                ProofRule::AddSubOrder {
                                                    p1: u_p1,
                                                    p2: Some(ult_q_rem),
                                                    p3: Some(no_ovf),
                                                },
                                            ) {
                                                if let Some(eq_a) = self.prove_eq(dag, lhs_alu, a) {
                                                    if let Some(res) = self
                                                        .transport_binary_constraint(
                                                            dag,
                                                            s_sum,
                                                            lhs_alu,
                                                            a,
                                                            Some(eq_a),
                                                            sum_p_rem,
                                                            b,
                                                            Some(eq_sum_b),
                                                            |p, q| Constraint::Ult { a: p, b: q },
                                                        )
                                                    {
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
                if let Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64,
                    a: x_and,
                    b: m1_n,
                    cf_in: AbsFlagPub::Const(false),
                }) = dag.nodes.get(p1 as usize).copied()
                {
                    if let Some(cm1) = dag.const_of(m1_n) {
                        let comp_masks =
                            self.collect_disjoint_and_masks(dag, x_and, cm1, x_and == b, depth);
                        if !comp_masks.is_empty() {
                            let u_x_b_opt = if x_and == b {
                                Some(None)
                            } else {
                                self.prove_ule_depth(dag, x_and, b, depth - 1).map(Some)
                            };
                            if let Some(u_x_b) = u_x_b_opt {
                                for cand_cm2 in comp_masks {
                                    let comp_m = dag.const_u64(cand_cm2);
                                    let rem_and =
                                        dag.alu_val(Width::W64, AluOp::And, x_and, comp_m);
                                    if let Some(ult_q_rem) =
                                        self.prove_ult_depth(dag, q1, rem_and, depth - 1)
                                    {
                                        let sum_split =
                                            dag.alu_val(Width::W64, AluOp::Add, p1, rem_and);
                                        if let Some(no_ovf) = self.try_emit(
                                            dag,
                                            Constraint::NoOverflowAdd { a: p1, b: rem_and },
                                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                        ) {
                                            if let Some(u_p1) = self.prove_ule_depth(dag, p1, p1, 0)
                                            {
                                                let lhs_alu =
                                                    dag.alu_val(Width::W64, AluOp::Add, p1, q1);
                                                if let Some(s_sum) = self.try_emit(
                                                    dag,
                                                    Constraint::Ult {
                                                        a: lhs_alu,
                                                        b: sum_split,
                                                    },
                                                    ProofRule::AddSubOrder {
                                                        p1: u_p1,
                                                        p2: Some(ult_q_rem),
                                                        p3: Some(no_ovf),
                                                    },
                                                ) {
                                                    if let Some(res) = self.finish_disjoint_and_sum(
                                                        dag, a, b, x_and, cm1, cand_cm2, p1, q1,
                                                        rem_and, u_x_b, s_sum, true,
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

        // `Ult(0, x & !m) ==> Ult(x & m, x)` via `AndSplitSum`:
        // `NoOverflowAdd(x & m, x & !m) && Ult(0, x & !m) ==> Ult(x & m, (x & m) + (x & !m) == x)`.
        if let Some(SymNode::AluVal {
            bin_op: AluOp::And,
            w: Width::W64,
            a: ax,
            b: am,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(a as usize).copied()
        {
            if ax == b {
                if let Some(cm) = dag.const_of(am) {
                    let rem_m = !cm;
                    if rem_m != 0 {
                        let rem_m_n = dag.const_u64(rem_m);
                        let rem_and = dag.alu_val(Width::W64, AluOp::And, b, rem_m_n);
                        if let Some(ult_0_rem) =
                            self.prove_ult_depth(dag, const_0, rem_and, depth - 1)
                        {
                            if let Some(no_ovf) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a, b: rem_and },
                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                            ) {
                                let sum_n = dag.alu_val(Width::W64, AluOp::Add, a, rem_and);
                                if let Some(ult_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ult { a, b: sum_n },
                                    ProofRule::AddSubOrder {
                                        p1: no_ovf,
                                        p2: Some(ult_0_rem),
                                        p3: None,
                                    },
                                ) {
                                    if let Some(eq_sum) = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: sum_n, b },
                                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                    ) {
                                        if let Some(res) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::SubstConstraint {
                                                c_idx: ult_sum,
                                                eq_idx: eq_sum,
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

        // `Ule(p, b) && Ult(q, b - p) ==> Ult(p + q, b)` when `Sub(b, p)` already exists in `dag`.
        let add_xy_opt = match dag.nodes.get(a as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: x,
                b: y,
                cf_in: AbsFlagPub::Const(false),
            })
            | Some(SymNode::AddrVal {
                base: Some(x),
                index: Some(y),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            }) => Some((x, y)),
            _ => None,
        };
        if let Some((x, y)) = add_xy_opt {
            for (p, q) in [(x, y), (y, x)] {
                let sub_node = SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: b,
                    b: p,
                    cf_in: AbsFlagPub::Const(false),
                };
                if let Some(rem) = dag.find(sub_node) {
                    if let Some(u_p_b) = self.prove_ule_depth(dag, p, b, depth - 1) {
                        if let Some(ult_q_rem) = self.prove_ult_depth(dag, q, rem, depth - 1) {
                            if let Some(no_ovf) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a: p, b: rem },
                                ProofRule::AddSubOrder {
                                    p1: u_p_b,
                                    p2: None,
                                    p3: None,
                                },
                            ) {
                                if let Some(u_p_p) = self.prove_ule_depth(dag, p, p, 0) {
                                    let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, p, q);
                                    let rhs_alu = dag.alu_val(Width::W64, AluOp::Add, p, rem);
                                    if let Some(ult_sum) = self.try_emit(
                                        dag,
                                        Constraint::Ult {
                                            a: lhs_alu,
                                            b: rhs_alu,
                                        },
                                        ProofRule::AddSubOrder {
                                            p1: u_p_p,
                                            p2: Some(ult_q_rem),
                                            p3: Some(no_ovf),
                                        },
                                    ) {
                                        let eq_a = if lhs_alu == a {
                                            None
                                        } else {
                                            self.prove_eq(dag, lhs_alu, a)
                                        };
                                        let eq_b = self.prove_eq(dag, rhs_alu, b);
                                        if (lhs_alu == a || eq_a.is_some()) && eq_b.is_some() {
                                            if let Some(res) = self.transport_binary_constraint(
                                                dag,
                                                ult_sum,
                                                lhs_alu,
                                                a,
                                                eq_a,
                                                rhs_alu,
                                                b,
                                                eq_b,
                                                |u, v| Constraint::Ult { a: u, b: v },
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

            // `Ule(p + d, sx) && Ult(q, sx - (p + d)) && Ule(sx, cb + d) ==> Ult(p + q, cb)`
            // (handles e.g. `i < min(rx_len, 2048) - (rec_len + 5) ==> rec_len + i < 2043`).
            if let Some(cb) = dag.const_of(b) {
                if cb > 0 && cb < (1u64 << 48) {
                    for (p, q) in [(x, y), (y, x)] {
                        let sub_cands: Vec<(u16, u16, u16, u16, u64)> = self
                            .ult_by_lhs
                            .get(&q)
                            .map(|idxs| {
                                idxs.iter()
                                    .filter_map(|&s_idx| {
                                        let Constraint::Ult { a: lhs, b: rem } =
                                            self.steps.get(s_idx as usize)?.out
                                        else {
                                            return None;
                                        };
                                        if lhs != q {
                                            return None;
                                        }
                                        let Some(SymNode::AluVal {
                                            bin_op: AluOp::Sub,
                                            w: Width::W64,
                                            a: sx,
                                            b: sy,
                                            cf_in: AbsFlagPub::Const(false),
                                        }) = dag.nodes.get(rem as usize).copied()
                                        else {
                                            return None;
                                        };
                                        let d = if sy == p {
                                            0u64
                                        } else {
                                            match dag.nodes.get(sy as usize).copied() {
                                                Some(SymNode::AddrVal {
                                                    base: Some(p0),
                                                    index: None,
                                                    disp,
                                                    mask: u64::MAX,
                                                    ..
                                                }) if p0 == p && disp < (1u64 << 32) => disp,
                                                Some(SymNode::AluVal {
                                                    bin_op: AluOp::Add,
                                                    w: Width::W64,
                                                    a: p0,
                                                    b: cd,
                                                    cf_in: AbsFlagPub::Const(false),
                                                }) if p0 == p => dag
                                                    .const_of(cd)
                                                    .filter(|&c| c < (1u64 << 32))?,
                                                _ => return None,
                                            }
                                        };
                                        Some((s_idx, rem, sx, sy, d))
                                    })
                                    .collect()
                            })
                            .unwrap_or_default();
                        for (ult_q_rem, rem, sx, sy, d) in sub_cands {
                            let Some(lim) = cb.checked_add(d) else {
                                continue;
                            };
                            let c_lim = dag.const_u64(lim);
                            let Some(u_sy_sx) = self.prove_ule_depth(dag, sy, sx, depth - 1) else {
                                continue;
                            };
                            let Some(u_sx_lim) = self.prove_ule_depth(dag, sx, c_lim, depth - 1)
                            else {
                                continue;
                            };
                            let Some(no_ovf_sy_rem) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a: sy, b: rem },
                                ProofRule::AddSubOrder {
                                    p1: u_sy_sx,
                                    p2: None,
                                    p3: None,
                                },
                            ) else {
                                continue;
                            };
                            let Some(u_sy_sy) = self.prove_ule_depth(dag, sy, sy, 0) else {
                                continue;
                            };
                            let add_sy_q = dag.alu_val(Width::W64, AluOp::Add, sy, q);
                            let add_sy_rem = dag.alu_val(Width::W64, AluOp::Add, sy, rem);
                            let Some(ult_sum) = self.try_emit(
                                dag,
                                Constraint::Ult {
                                    a: add_sy_q,
                                    b: add_sy_rem,
                                },
                                ProofRule::AddSubOrder {
                                    p1: u_sy_sy,
                                    p2: Some(ult_q_rem),
                                    p3: Some(no_ovf_sy_rem),
                                },
                            ) else {
                                continue;
                            };
                            let Some(eq_rhs) = self.prove_eq(dag, add_sy_rem, sx) else {
                                continue;
                            };
                            let Some(ult_sx) = self.try_emit(
                                dag,
                                Constraint::Ult { a: add_sy_q, b: sx },
                                ProofRule::SubstConstraint {
                                    c_idx: ult_sum,
                                    eq_idx: eq_rhs,
                                },
                            ) else {
                                continue;
                            };
                            let Some(ult_lim) = self.try_emit(
                                dag,
                                Constraint::Ult {
                                    a: add_sy_q,
                                    b: c_lim,
                                },
                                ProofRule::OrderBasic {
                                    p1: Some(ult_sx),
                                    p2: Some(u_sx_lim),
                                },
                            ) else {
                                continue;
                            };
                            if d == 0 {
                                if add_sy_q == a {
                                    return Some(ult_lim);
                                }
                                if let Some(eq_lhs) = self.prove_eq(dag, add_sy_q, a) {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        Constraint::Ult { a, b },
                                        ProofRule::SubstConstraint {
                                            c_idx: ult_lim,
                                            eq_idx: eq_lhs,
                                        },
                                    ) {
                                        return Some(res);
                                    }
                                }
                            } else {
                                let c_d = dag.const_u64(d);
                                let add_a_d = dag.alu_val(Width::W64, AluOp::Add, a, c_d);
                                let Some(eq_lhs) = self.prove_eq(dag, add_sy_q, add_a_d) else {
                                    continue;
                                };
                                let Some(ult_a_d) = self.try_emit(
                                    dag,
                                    Constraint::Ult {
                                        a: add_a_d,
                                        b: c_lim,
                                    },
                                    ProofRule::SubstConstraint {
                                        c_idx: ult_lim,
                                        eq_idx: eq_lhs,
                                    },
                                ) else {
                                    continue;
                                };
                                let c_lim_m1 = dag.const_u64(lim - 1);
                                let Some(ule_a_d) = self.emit_ult_const_to_ule_pred(
                                    dag, ult_a_d, add_a_d, c_lim, c_lim_m1,
                                ) else {
                                    continue;
                                };
                                let Some(no_ovf_a_d) = self.prove_no_overflow_add_depth(
                                    dag,
                                    a,
                                    c_d,
                                    (depth - 1).max(1),
                                ) else {
                                    continue;
                                };
                                let sub_lim_d = dag.alu_val(Width::W64, AluOp::Sub, c_lim_m1, c_d);
                                let Some(ule_a_sub) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b: sub_lim_d },
                                    ProofRule::AddSubOrder {
                                        p1: no_ovf_a_d,
                                        p2: Some(ule_a_d),
                                        p3: None,
                                    },
                                ) else {
                                    continue;
                                };
                                let c_cb_m1 = dag.const_u64(cb - 1);
                                let Some(eq_sub) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sub_lim_d,
                                        b: c_cb_m1,
                                    },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                ) else {
                                    continue;
                                };
                                let Some(ule_a_cbm1) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a, b: c_cb_m1 },
                                    ProofRule::SubstConstraint {
                                        c_idx: ule_a_sub,
                                        eq_idx: eq_sub,
                                    },
                                ) else {
                                    continue;
                                };
                                let Some(ult_const) = self.try_emit(
                                    dag,
                                    Constraint::Ult { a: c_cb_m1, b },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                ) else {
                                    continue;
                                };
                                if let Some(res) = self.try_emit(
                                    dag,
                                    Constraint::Ult { a, b },
                                    ProofRule::OrderBasic {
                                        p1: Some(ule_a_cbm1),
                                        p2: Some(ult_const),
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

        None
    }
}
