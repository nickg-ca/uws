//! Algebraic equality tactics: address/offset flattening, disjoint masks, AC addition, and bitwise rewrites.

use super::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{AbsBytePub, AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    /// Prove `Add(x, Const(d)) == av` where `av` is `AddrVal(Some(x), None, _, d, MAX)`,
    /// going through `AddrVal(Some(x), Some(Const(d)), 1, 0, MAX)` so `Const(d)` need not
    /// have a smaller node id than `av`.
    pub(super) fn prove_add_const_eq_addr_offset(
        &mut self,
        dag: &mut SymDag,
        x: u16,
        d: u64,
        av: u16,
    ) -> Option<u16> {
        let c_d = dag.const_u64(d);
        let add_xd = dag.alu_val(Width::W64, AluOp::Add, x, c_d);
        let av_xcd = dag.addr_val(Some(x), Some(c_d), 1, 0, u64::MAX);
        let s1 = self.try_emit(
            dag,
            Constraint::Eq {
                a: add_xd,
                b: av_xcd,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let s2 = self.try_emit(
            dag,
            Constraint::Eq { a: av_xcd, b: av },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        self.chain_eq(dag, Some(s1), Some(s2))
    }
    /// Prove `Add(sb, off) == other_n` where `off` shifts an existential sub-slice offset
    /// `u = Sub(p, sub_base)` by `sd` (and optional dynamic `delta`), `sub_base == sb + sd`,
    /// and `other_n` is `p` (when `delta` is `None`) or `p + delta` (any W64 add / AddrVal form).
    pub(super) fn try_prove_add_base_sub_offset_eq(
        &mut self,
        dag: &mut SymDag,
        add_n: u16,
        other_n: u16,
    ) -> Option<u16> {
        let SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: xa,
            b: xb,
            cf_in: AbsFlagPub::Const(false),
        } = dag.nodes.get(add_n as usize).copied()?
        else {
            return None;
        };

        for &(sb, off, need_comm_outer) in &[(xa, xb, false), (xb, xa, true)] {
            let off_node = dag.nodes.get(off as usize).copied()?;
            // (u_node, opt_delta, sd, is_addr_val)
            let mut cands: Vec<(u16, Option<u16>, u64, bool)> = Vec::with_capacity(2);
            match off_node {
                SymNode::AddrVal {
                    base: Some(b0),
                    index: None,
                    disp: sd,
                    mask: u64::MAX,
                    ..
                } => cands.push((b0, None, sd, true)),
                SymNode::AddrVal {
                    base: Some(b0),
                    index: Some(ix0),
                    scale: 1,
                    disp: sd,
                    mask: u64::MAX,
                } => {
                    cands.push((b0, Some(ix0), sd, true));
                    if b0 != ix0 {
                        cands.push((ix0, Some(b0), sd, true));
                    }
                }
                SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: a0,
                    b: b0,
                    cf_in: AbsFlagPub::Const(false),
                } => {
                    cands.push((a0, Some(b0), 0, false));
                    if a0 != b0 {
                        cands.push((b0, Some(a0), 0, false));
                    }
                }
                SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    cf_in: AbsFlagPub::Const(false),
                    ..
                } => cands.push((off, None, 0, false)),
                _ => continue,
            }

            for (u, opt_delta, sd, is_addr_val) in cands {
                let Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: p,
                    b: sub_base,
                    cf_in: AbsFlagPub::Const(false),
                }) = dag.nodes.get(u as usize).copied()
                else {
                    continue;
                };

                // Fast structural match of `other_n` against `p` or `p + delta`.
                let s_sum_other = match opt_delta {
                    None => {
                        if other_n != p {
                            continue;
                        }
                        None
                    }
                    Some(delta) => {
                        let pair_opt = match dag.nodes.get(other_n as usize).copied() {
                            Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: oa,
                                b: ob,
                                cf_in: AbsFlagPub::Const(false),
                            }) => {
                                if oa == p {
                                    Some((ob, false))
                                } else if ob == p {
                                    Some((oa, true))
                                } else {
                                    None
                                }
                            }
                            Some(SymNode::AddrVal {
                                base: Some(oa),
                                index: Some(ob),
                                scale: 1,
                                disp: 0,
                                mask: u64::MAX,
                            }) => {
                                if oa == p {
                                    Some((ob, false))
                                } else if ob == p {
                                    Some((oa, true))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        let Some((other_delta, _)) = pair_opt else {
                            continue;
                        };
                        let add_p_delta = dag.alu_val(Width::W64, AluOp::Add, p, delta);
                        if other_n == add_p_delta {
                            None
                        } else if other_delta == delta {
                            let Some(s) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_p_delta,
                                    b: other_n,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) else {
                                continue;
                            };
                            Some(s)
                        } else {
                            let Some(eq_d) = self.prove_eq(dag, delta, other_delta) else {
                                continue;
                            };
                            let add_p_od = dag.alu_val(Width::W64, AluOp::Add, p, other_delta);
                            let r_p = self.emit_eq_refl(dag, p);
                            let Some(s_cong) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_p_delta,
                                    b: add_p_od,
                                },
                                ProofRule::Congruence {
                                    eq1: Some(r_p),
                                    eq2: Some(eq_d),
                                    eq3: None,
                                    feq: None,
                                },
                            ) else {
                                continue;
                            };
                            if add_p_od == other_n {
                                Some(s_cong)
                            } else {
                                let Some(s_ring) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: add_p_od,
                                        b: other_n,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) else {
                                    continue;
                                };
                                let Some(s_ch) = self.chain_eq(dag, Some(s_cong), Some(s_ring))
                                else {
                                    continue;
                                };
                                Some(s_ch)
                            }
                        }
                    }
                };

                // Prove `sb_eff == sub_base` where `sb_eff = sb` (if `sd == 0`) or `Add(sb, Const(sd))`.
                let (sb_eff, u_plus_sd) = if sd == 0 {
                    (sb, u)
                } else {
                    let c_sd = dag.const_u64(sd);
                    (
                        dag.alu_val(Width::W64, AluOp::Add, sb, c_sd),
                        dag.alu_val(Width::W64, AluOp::Add, c_sd, u),
                    )
                };
                let Some(eq_sbeff_sub) = self.prove_eq(dag, sb_eff, sub_base) else {
                    continue;
                };

                // Step 1: Prove `eq_inner: Add(sb, u_plus_sd) == p`.
                let add_sb_upsd = dag.alu_val(Width::W64, AluOp::Add, sb, u_plus_sd);
                let eq_inner = if sd == 0 {
                    let add_u_sb = dag.alu_val(Width::W64, AluOp::Add, u, sb);
                    let Some(s1) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: add_sb_upsd,
                            b: add_u_sb,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    ) else {
                        continue;
                    };
                    let add_u_sub = dag.alu_val(Width::W64, AluOp::Add, u, sub_base);
                    let s_refl_u = self.emit_eq_refl(dag, u);
                    let Some(s2) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: add_u_sb,
                            b: add_u_sub,
                        },
                        ProofRule::Congruence {
                            eq1: Some(s_refl_u),
                            eq2: Some(eq_sbeff_sub),
                            eq3: None,
                            feq: None,
                        },
                    ) else {
                        continue;
                    };
                    let Some(s3) = self.try_emit(
                        dag,
                        Constraint::Eq { a: add_u_sub, b: p },
                        ProofRule::RingAddrId { aux_node: None },
                    ) else {
                        continue;
                    };
                    let s12 = self.chain_eq(dag, Some(s1), Some(s2));
                    let Some(s123) = self.chain_eq(dag, s12, Some(s3)) else {
                        continue;
                    };
                    s123
                } else {
                    let add_sbeff_u = dag.alu_val(Width::W64, AluOp::Add, sb_eff, u);
                    let Some(s_assoc) = self
                        .try_emit(
                            dag,
                            Constraint::Eq {
                                a: add_sbeff_u,
                                b: add_sb_upsd,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        )
                        .and_then(|s| self.emit_eq_sym(dag, s))
                    else {
                        continue;
                    };
                    let add_u_sbeff = dag.alu_val(Width::W64, AluOp::Add, u, sb_eff);
                    let Some(s_comm) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: add_sbeff_u,
                            b: add_u_sbeff,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    ) else {
                        continue;
                    };
                    let add_u_sub = dag.alu_val(Width::W64, AluOp::Add, u, sub_base);
                    let s_refl_u = self.emit_eq_refl(dag, u);
                    let Some(s_cong) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: add_u_sbeff,
                            b: add_u_sub,
                        },
                        ProofRule::Congruence {
                            eq1: Some(s_refl_u),
                            eq2: Some(eq_sbeff_sub),
                            eq3: None,
                            feq: None,
                        },
                    ) else {
                        continue;
                    };
                    let Some(s_cancel) = self.try_emit(
                        dag,
                        Constraint::Eq { a: add_u_sub, b: p },
                        ProofRule::RingAddrId { aux_node: None },
                    ) else {
                        continue;
                    };
                    let c12 = self.chain_eq(dag, Some(s_assoc), Some(s_comm));
                    let c123 = self.chain_eq(dag, c12, Some(s_cong));
                    let Some(c1234) = self.chain_eq(dag, c123, Some(s_cancel)) else {
                        continue;
                    };
                    c1234
                };

                // Step 2: Handle outer commutativity `add_n == Add(sb, off)`.
                let add_sb_off = dag.alu_val(Width::W64, AluOp::Add, sb, off);
                let s_outer = if need_comm_outer {
                    let Some(sc) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: add_n,
                            b: add_sb_off,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    ) else {
                        continue;
                    };
                    Some(sc)
                } else {
                    None
                };

                // Step 3: Rewrite `Add(sb, off)` to `p` or `Add(p, delta)`.
                let s_body = match opt_delta {
                    None => {
                        let eq_off = if off == u_plus_sd {
                            None
                        } else if sd == 0 {
                            let Some(s) = self.try_emit(
                                dag,
                                Constraint::Eq { a: off, b: u },
                                ProofRule::RingAddrId { aux_node: None },
                            ) else {
                                continue;
                            };
                            Some(s)
                        } else {
                            let c_sd = dag.const_u64(sd);
                            let add_u_csd = dag.alu_val(Width::W64, AluOp::Add, u, c_sd);
                            let Some(s_off_add) = self
                                .prove_add_const_eq_addr_offset(dag, u, sd, off)
                                .and_then(|s| self.emit_eq_sym(dag, s))
                            else {
                                continue;
                            };
                            let Some(s_c) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_u_csd,
                                    b: u_plus_sd,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) else {
                                continue;
                            };
                            self.chain_eq(dag, Some(s_off_add), Some(s_c))
                        };
                        let s_lift = if let Some(eo) = eq_off {
                            let s_refl_sb = self.emit_eq_refl(dag, sb);
                            let Some(sc) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_sb_off,
                                    b: add_sb_upsd,
                                },
                                ProofRule::Congruence {
                                    eq1: Some(s_refl_sb),
                                    eq2: Some(eo),
                                    eq3: None,
                                    feq: None,
                                },
                            ) else {
                                continue;
                            };
                            Some(sc)
                        } else {
                            None
                        };
                        self.chain_eq(dag, s_lift, Some(eq_inner))
                    }
                    Some(delta) => {
                        let add_ud = dag.alu_val(Width::W64, AluOp::Add, u, delta);
                        let add_upsd_delta = dag.alu_val(Width::W64, AluOp::Add, u_plus_sd, delta);
                        // Prove `eq_off: off == Add(u_plus_sd, delta)`.
                        let eq_off = if !is_addr_val {
                            // `sd == 0`, `off` is `Add(u, delta)` or `Add(delta, u)`.
                            if off == add_upsd_delta {
                                None
                            } else {
                                let Some(sc) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: off,
                                        b: add_upsd_delta,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) else {
                                    continue;
                                };
                                Some(sc)
                            }
                        } else {
                            let SymNode::AddrVal {
                                base: Some(ab),
                                index: Some(aix),
                                ..
                            } = off_node
                            else {
                                continue;
                            };
                            let av0 = dag.addr_val(Some(ab), Some(aix), 1, 0, u64::MAX);
                            let Some(s_add_av0) = self.try_emit(
                                dag,
                                Constraint::Eq { a: add_ud, b: av0 },
                                ProofRule::RingAddrId { aux_node: None },
                            ) else {
                                continue;
                            };
                            if sd == 0 {
                                let Some(s_av0_add) = self.emit_eq_sym(dag, s_add_av0) else {
                                    continue;
                                };
                                Some(s_av0_add)
                            } else {
                                let c_sd = dag.const_u64(sd);
                                let w_av0 = dag.addr_offset(av0, sd);
                                let Some(s_w_off) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: w_av0, b: off },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) else {
                                    continue;
                                };
                                let w_add = dag.addr_offset(add_ud, sd);
                                let Some(s_w_cong) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: w_add, b: w_av0 },
                                    ProofRule::Congruence {
                                        eq1: Some(s_add_av0),
                                        eq2: None,
                                        eq3: None,
                                        feq: None,
                                    },
                                ) else {
                                    continue;
                                };
                                let Some(s_addcsd_wadd) =
                                    self.prove_add_const_eq_addr_offset(dag, add_ud, sd, w_add)
                                else {
                                    continue;
                                };
                                let s_addcsd_w0 =
                                    self.chain_eq(dag, Some(s_addcsd_wadd), Some(s_w_cong));
                                let Some(s_off_addcsd) = self
                                    .chain_eq(dag, s_addcsd_w0, Some(s_w_off))
                                    .and_then(|s| self.emit_eq_sym(dag, s))
                                else {
                                    continue;
                                };
                                let add_ud_csd = dag.alu_val(Width::W64, AluOp::Add, add_ud, c_sd);
                                let add_csd_ud = dag.alu_val(Width::W64, AluOp::Add, c_sd, add_ud);
                                let Some(s_c1) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: add_ud_csd,
                                        b: add_csd_ud,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) else {
                                    continue;
                                };
                                let Some(s_a1) = self
                                    .try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: add_upsd_delta,
                                            b: add_csd_ud,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    )
                                    .and_then(|s| self.emit_eq_sym(dag, s))
                                else {
                                    continue;
                                };
                                let s_p1 = self.chain_eq(dag, Some(s_off_addcsd), Some(s_c1));
                                self.chain_eq(dag, s_p1, Some(s_a1))
                            }
                        };
                        let add_sb_upsd_delta =
                            dag.alu_val(Width::W64, AluOp::Add, sb, add_upsd_delta);
                        let s_lift = if let Some(eo) = eq_off {
                            let s_refl_sb = self.emit_eq_refl(dag, sb);
                            let Some(sc) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_sb_off,
                                    b: add_sb_upsd_delta,
                                },
                                ProofRule::Congruence {
                                    eq1: Some(s_refl_sb),
                                    eq2: Some(eo),
                                    eq3: None,
                                    feq: None,
                                },
                            ) else {
                                continue;
                            };
                            Some(sc)
                        } else {
                            None
                        };
                        let add_inner_delta =
                            dag.alu_val(Width::W64, AluOp::Add, add_sb_upsd, delta);
                        let Some(s_assoc) = self
                            .try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_inner_delta,
                                    b: add_sb_upsd_delta,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                            .and_then(|s| self.emit_eq_sym(dag, s))
                        else {
                            continue;
                        };
                        let add_p_delta = dag.alu_val(Width::W64, AluOp::Add, p, delta);
                        let s_refl_delta = self.emit_eq_refl(dag, delta);
                        let Some(s_plug) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: add_inner_delta,
                                b: add_p_delta,
                            },
                            ProofRule::Congruence {
                                eq1: Some(eq_inner),
                                eq2: Some(s_refl_delta),
                                eq3: None,
                                feq: None,
                            },
                        ) else {
                            continue;
                        };
                        let s_12 = self.chain_eq(dag, s_lift, Some(s_assoc));
                        self.chain_eq(dag, s_12, Some(s_plug))
                    }
                };
                let s_12 = self.chain_eq(dag, s_outer, s_body);
                if let Some(s_tot) = self.chain_eq(dag, s_12, s_sum_other) {
                    return Some(s_tot);
                }
            }
        }
        None
    }
    /// Normalize `node` to a canonical representative `(canon, eq_step_from_node_to_canon)`.
    /// Prove `AddrVal(Some(b), Some(ix), 1, d, MAX) == AddrVal(Some(ix), Some(b), 1, d, MAX)`.
    pub(super) fn prove_addr_swap_base_index(
        &mut self,
        dag: &mut SymDag,
        b: u16,
        ix: u16,
        d: u64,
    ) -> Option<u16> {
        let av_bi0 = dag.addr_val(Some(b), Some(ix), 1, 0, u64::MAX);
        let av_ib0 = dag.addr_val(Some(ix), Some(b), 1, 0, u64::MAX);
        let add_bi = dag.alu_val(Width::W64, AluOp::Add, b, ix);
        let add_ib = dag.alu_val(Width::W64, AluOp::Add, ix, b);
        let e1 = self
            .try_emit(
                dag,
                Constraint::Eq {
                    a: add_bi,
                    b: av_bi0,
                },
                ProofRule::RingAddrId { aux_node: None },
            )
            .and_then(|s| self.emit_eq_sym(dag, s))?;
        let e2 = self.try_emit(
            dag,
            Constraint::Eq {
                a: add_bi,
                b: add_ib,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let e3 = self.try_emit(
            dag,
            Constraint::Eq {
                a: add_ib,
                b: av_ib0,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let e12 = self.chain_eq(dag, Some(e1), Some(e2));
        let eq0 = self.chain_eq(dag, e12, Some(e3))?;
        if d == 0 {
            return Some(eq0);
        }
        let av_bi = dag.addr_val(Some(b), Some(ix), 1, d, u64::MAX);
        let av_ib = dag.addr_val(Some(ix), Some(b), 1, d, u64::MAX);
        let w_bi = dag.addr_offset(av_bi0, d);
        let w_ib = dag.addr_offset(av_ib0, d);
        let f1 = self
            .try_emit(
                dag,
                Constraint::Eq { a: w_bi, b: av_bi },
                ProofRule::RingAddrId { aux_node: None },
            )
            .and_then(|s| self.emit_eq_sym(dag, s))?;
        let f2 = self.try_emit(
            dag,
            Constraint::Eq { a: w_bi, b: w_ib },
            ProofRule::Congruence {
                eq1: Some(eq0),
                eq2: None,
                eq3: None,
                feq: None,
            },
        )?;
        let f3 = self.try_emit(
            dag,
            Constraint::Eq { a: w_ib, b: av_ib },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let f12 = self.chain_eq(dag, Some(f1), Some(f2));
        self.chain_eq(dag, f12, Some(f3))
    }
    /// When `cur_node` is `AddrVal(MulLo, ...)` and an existing `AddrVal(MulLo, None, 1, d_eq)` in
    /// `eq_adj` equals `AluVal(And, W64, _, Const)`, rewrite `cur_node` to the masked `And` node
    /// (carrying any remaining displacement or index) so LLVM 8x-unrolled loop tails prove in-bounds.
    pub(super) fn try_rewrite_mullo_addr_eq(
        &mut self,
        dag: &mut SymDag,
        cur_node: u16,
    ) -> Option<(u16, u16)> {
        let Some(SymNode::AddrVal {
            base: Some(cb_n),
            index: cix_opt,
            scale: csc_v,
            disp: cd_v,
            mask: u64::MAX,
        }) = dag.nodes.get(cur_node as usize).copied()
        else {
            return None;
        };
        let find_mul_eq = |m_side: u16| -> Option<(u16, u64, u16, u16, bool)> {
            if !matches!(dag.nodes.get(m_side as usize), Some(SymNode::MulLo { .. })) {
                return None;
            }
            for (&k_eq, nbrs) in &self.eq_adj {
                let Some(SymNode::AddrVal {
                    base: Some(bm),
                    index: None,
                    disp: d_eq,
                    mask: u64::MAX,
                    ..
                }) = dag.nodes.get(k_eq as usize).copied()
                else {
                    continue;
                };
                if bm != m_side {
                    continue;
                }
                for &(and_n, step, fwd) in nbrs {
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::And,
                        w: Width::W64,
                        b: mask_n,
                        cf_in: AbsFlagPub::Const(false),
                        ..
                    }) = dag.nodes.get(and_n as usize).copied()
                    {
                        if dag.const_of(mask_n).is_some() {
                            return Some((k_eq, d_eq, and_n, step, fwd));
                        }
                    }
                }
            }
            None
        };
        let (mul_is_cb, (cand_av, d_eq, and_n, step, fwd)) = if let Some(hit) = find_mul_eq(cb_n) {
            (true, hit)
        } else if csc_v == 1 {
            cix_opt.and_then(|cix_n| find_mul_eq(cix_n).map(|h| (false, h)))?
        } else {
            return None;
        };
        let eq_av_and = if fwd {
            step
        } else {
            self.emit_eq_sym(dag, step)?
        };
        let rem_d = cd_v.wrapping_sub(d_eq);
        if let Some(cix_n) = cix_opt {
            let m_side = if mul_is_cb { cb_n } else { cix_n };
            let other_side = if mul_is_cb { cix_n } else { cb_n };
            if rem_d == 0 {
                let add_av = dag.alu_val(Width::W64, AluOp::Add, other_side, cand_av);
                let add_and = dag.alu_val(Width::W64, AluOp::Add, other_side, and_n);
                let s1 = self.prove_eq(dag, cur_node, add_av)?;
                let eq_other = self.emit_eq_refl(dag, other_side);
                let s2 = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: add_av,
                        b: add_and,
                    },
                    ProofRule::Congruence {
                        eq1: Some(eq_other),
                        eq2: Some(eq_av_and),
                        eq3: None,
                        feq: None,
                    },
                )?;
                let s12 = self.chain_eq(dag, Some(s1), Some(s2))?;
                return Some((add_and, s12));
            }
            let (target_av, s_swap_opt) = if mul_is_cb {
                let sw = dag.addr_val(Some(other_side), Some(m_side), 1, cd_v, u64::MAX);
                (
                    sw,
                    self.prove_addr_swap_base_index(dag, m_side, other_side, cd_v),
                )
            } else {
                (cur_node, None)
            };
            if mul_is_cb && s_swap_opt.is_none() {
                return None;
            }
            let av_mid = dag.addr_val(Some(other_side), Some(cand_av), 1, rem_d, u64::MAX);
            let av_and = dag.addr_val(Some(other_side), Some(and_n), 1, rem_d, u64::MAX);
            let s_ring = self.try_emit(
                dag,
                Constraint::Eq {
                    a: av_mid,
                    b: target_av,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let s_ring_sym = self.emit_eq_sym(dag, s_ring)?;
            let eq_other = self.emit_eq_refl(dag, other_side);
            let s_cong = self.try_emit(
                dag,
                Constraint::Eq {
                    a: av_mid,
                    b: av_and,
                },
                ProofRule::Congruence {
                    eq1: Some(eq_other),
                    eq2: Some(eq_av_and),
                    eq3: None,
                    feq: None,
                },
            )?;
            let s_mid = self.chain_eq(dag, s_swap_opt, Some(s_ring_sym));
            let s_tot = self.chain_eq(dag, s_mid, Some(s_cong))?;
            return Some((av_and, s_tot));
        }
        if rem_d == 0 && cand_av == cur_node {
            return Some((and_n, eq_av_and));
        }
        let wrap_av = dag.addr_offset(cand_av, rem_d);
        let wrap_and = dag.addr_offset(and_n, rem_d);
        let s1 = self.try_emit(
            dag,
            Constraint::Eq {
                a: wrap_av,
                b: cur_node,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let s1_sym = self.emit_eq_sym(dag, s1)?;
        let s2 = self.try_emit(
            dag,
            Constraint::Eq {
                a: wrap_av,
                b: wrap_and,
            },
            ProofRule::Congruence {
                eq1: Some(eq_av_and),
                eq2: None,
                eq3: None,
                feq: None,
            },
        )?;
        let s12 = self.chain_eq(dag, Some(s1_sym), Some(s2))?;
        Some((wrap_and, s12))
    }
    /// Collect disjoint masks `cm2` (`(cm1 & cm2) == 0`) paired with `x_and & cm1`, prioritizing
    /// existing `And(W64, x_and, Const(cm2))` nodes already present in `dag.nodes`.
    pub(super) fn collect_disjoint_and_masks(
        &self,
        dag: &SymDag,
        x_and: u16,
        cm1: u64,
        x_eq_b: bool,
        depth: u8,
    ) -> Vec<u64> {
        let mut comp_masks: Vec<u64> = Vec::new();
        for cand_cm2 in [!cm1, (!cm1) & 0xffff_ffff, (!cm1) & 0xffff, (!cm1) & 0xff] {
            if cand_cm2 == 0
                || (cm1 & cand_cm2) != 0
                || !matches!(cm1 | cand_cm2, u64::MAX | 0xffff_ffff | 0xffff | 0xff)
                || comp_masks.contains(&cand_cm2)
            {
                continue;
            }
            let in_dag = dag.nodes.iter().copied().any(|nd| {
                matches!(
                    nd,
                    SymNode::AluVal {
                        bin_op: AluOp::And,
                        w: Width::W64,
                        a: xa2,
                        b: m2_n,
                        cf_in: AbsFlagPub::Const(false),
                    } if xa2 == x_and && dag.const_of(m2_n) == Some(cand_cm2)
                )
            });
            if x_eq_b || (depth > 0 && (cm1 & 1) == 0 && in_dag) {
                if in_dag {
                    comp_masks.insert(0, cand_cm2);
                } else {
                    comp_masks.push(cand_cm2);
                }
            }
        }
        if x_eq_b || (depth > 0 && (cm1 & 1) == 0) {
            for &nd in &dag.nodes {
                if let SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64,
                    a: xa2,
                    b: m2_n,
                    cf_in: AbsFlagPub::Const(false),
                } = nd
                {
                    if xa2 == x_and {
                        if let Some(cm2) = dag.const_of(m2_n) {
                            if cm2 != 0 && (cm1 & cm2) == 0 && !comp_masks.contains(&cm2) {
                                comp_masks.insert(0, cm2);
                            }
                        }
                    }
                }
            }
        }
        comp_masks
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) fn finish_disjoint_and_sum(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        x_and: u16,
        cm1: u64,
        cand_cm2: u64,
        p1: u16,
        q1: u16,
        rem_and: u16,
        u_x_b: Option<u16>,
        s_sum: u16,
        strict: bool,
    ) -> Option<u16> {
        let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, p1, q1);
        let sum_split = dag.alu_val(Width::W64, AluOp::Add, p1, rem_and);
        let eq_a = self.prove_eq(dag, lhs_alu, a)?;
        let mk = |p: u16, q: u16| {
            if strict {
                Constraint::Ult { a: p, b: q }
            } else {
                Constraint::Ule { a: p, b: q }
            }
        };
        let u_a_x = if let Some(eq_split) = self.prove_eq(dag, sum_split, x_and) {
            self.transport_binary_constraint(
                dag,
                s_sum,
                lhs_alu,
                a,
                Some(eq_a),
                sum_split,
                x_and,
                Some(eq_split),
                mk,
            )?
        } else {
            let union_m = dag.const_u64(cm1 | cand_cm2);
            let union_and = dag.alu_val(Width::W64, AluOp::And, x_and, union_m);
            let eq_sum_union = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sum_split,
                    b: union_and,
                },
                ProofRule::BitwiseShiftMul { p1: None, p2: None },
            )?;
            let u_union_x = self.try_emit(
                dag,
                Constraint::Ule {
                    a: union_and,
                    b: x_and,
                },
                ProofRule::BitwiseShiftMul { p1: None, p2: None },
            )?;
            let rel_a_union = self.transport_binary_constraint(
                dag,
                s_sum,
                lhs_alu,
                a,
                Some(eq_a),
                sum_split,
                union_and,
                Some(eq_sum_union),
                mk,
            )?;
            self.try_emit(
                dag,
                mk(a, x_and),
                ProofRule::OrderBasic {
                    p1: Some(rel_a_union),
                    p2: Some(u_union_x),
                },
            )?
        };
        if let Some(uxb) = u_x_b {
            self.try_emit(
                dag,
                mk(a, b),
                ProofRule::OrderBasic {
                    p1: Some(u_a_x),
                    p2: Some(uxb),
                },
            )
        } else {
            Some(u_a_x)
        }
    }
    pub(super) fn try_flatten_base_disp_with_index(
        &mut self,
        dag: &mut SymDag,
        cur_node: u16,
        b_n: u16,
        ix_n: u16,
        csc: u8,
        cd2: u64,
    ) -> Option<(u16, u16)> {
        let SymNode::AddrVal {
            base: Some(b0_n),
            index: None,
            disp: d1,
            mask: u64::MAX,
            ..
        } = dag.nodes.get(b_n as usize).copied()?
        else {
            return None;
        };
        if d1 == 0 {
            let s_bn_b0 = self.try_emit(
                dag,
                Constraint::Eq { a: b_n, b: b0_n },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let refl_ix = self.emit_eq_refl(dag, ix_n);
            let flat_b = dag.addr_val(Some(b0_n), Some(ix_n), csc, cd2, u64::MAX);
            let st = self.try_emit(
                dag,
                Constraint::Eq {
                    a: cur_node,
                    b: flat_b,
                },
                ProofRule::Congruence {
                    eq1: Some(s_bn_b0),
                    eq2: Some(refl_ix),
                    eq3: None,
                    feq: None,
                },
            )?;
            return Some((flat_b, st));
        }

        let c_d1 = dag.const_u64(d1);
        let b_ix = dag.addr_val(Some(b0_n), Some(c_d1), 1, 0, u64::MAX);
        let s_bix_bn = self.try_emit(
            dag,
            Constraint::Eq { a: b_ix, b: b_n },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let s_bn_bix = self.emit_eq_sym(dag, s_bix_bn)?;
        let alu_bn = dag.alu_val(Width::W64, AluOp::Add, c_d1, b0_n);
        let s_alubn_bix = self.try_emit(
            dag,
            Constraint::Eq { a: alu_bn, b: b_ix },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let s_bix_alubn = self.emit_eq_sym(dag, s_alubn_bix)?;
        let eq_bn_alubn = self.chain_eq(dag, Some(s_bn_bix), Some(s_bix_alubn))?;

        let z0 = dag.addr_val(Some(b_n), Some(ix_n), csc, 0, u64::MAX);
        let (mul_ix, alu_z0, s_z0_aluz0) = if csc == 1 {
            let alu_z0 = dag.alu_val(Width::W64, AluOp::Add, b_n, ix_n);
            let s_rev = self.try_emit(
                dag,
                Constraint::Eq { a: alu_z0, b: z0 },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let s_fwd = self.emit_eq_sym(dag, s_rev)?;
            (ix_n, alu_z0, s_fwd)
        } else {
            let mul_ix = dag.addr_val(None, Some(ix_n), csc, 0, u64::MAX);
            let alu_z0 = dag.alu_val(Width::W64, AluOp::Add, b_n, mul_ix);
            let s_fwd = self.try_emit(
                dag,
                Constraint::Eq { a: z0, b: alu_z0 },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            (mul_ix, alu_z0, s_fwd)
        };

        let refl_mul = self.emit_eq_refl(dag, mul_ix);
        let alu_lhs = dag.alu_val(Width::W64, AluOp::Add, alu_bn, mul_ix);
        let s_aluz0_lhs = self.try_emit(
            dag,
            Constraint::Eq {
                a: alu_z0,
                b: alu_lhs,
            },
            ProofRule::Congruence {
                eq1: Some(eq_bn_alubn),
                eq2: Some(refl_mul),
                eq3: None,
                feq: None,
            },
        )?;

        let w0 = dag.addr_val(Some(b0_n), Some(ix_n), csc, 0, u64::MAX);
        let alu_w0 = dag.alu_val(Width::W64, AluOp::Add, b0_n, mul_ix);
        let alu_rhs = dag.alu_val(Width::W64, AluOp::Add, c_d1, alu_w0);
        let s_assoc = self.try_emit(
            dag,
            Constraint::Eq {
                a: alu_lhs,
                b: alu_rhs,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;

        let s_aluw0_w0 = if csc == 1 {
            self.try_emit(
                dag,
                Constraint::Eq { a: alu_w0, b: w0 },
                ProofRule::RingAddrId { aux_node: None },
            )?
        } else {
            let s_w0_aluw0 = self.try_emit(
                dag,
                Constraint::Eq { a: w0, b: alu_w0 },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            self.emit_eq_sym(dag, s_w0_aluw0)?
        };
        let refl_cd1 = self.emit_eq_refl(dag, c_d1);
        let alu_c_w0 = dag.alu_val(Width::W64, AluOp::Add, c_d1, w0);
        let s_rhs_cw0 = self.try_emit(
            dag,
            Constraint::Eq {
                a: alu_rhs,
                b: alu_c_w0,
            },
            ProofRule::Congruence {
                eq1: Some(refl_cd1),
                eq2: Some(s_aluw0_w0),
                eq3: None,
                feq: None,
            },
        )?;

        let w_ix = dag.addr_val(Some(w0), Some(c_d1), 1, 0, u64::MAX);
        let s_cw0_wix = self.try_emit(
            dag,
            Constraint::Eq {
                a: alu_c_w0,
                b: w_ix,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let w_d1 = dag.addr_offset(w0, d1);
        let s_wix_wd1 = self.try_emit(
            dag,
            Constraint::Eq { a: w_ix, b: w_d1 },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let mid_d1 = dag.addr_val(Some(b0_n), Some(ix_n), csc, d1, u64::MAX);
        let s_wd1_mid = self.try_emit(
            dag,
            Constraint::Eq { a: w_d1, b: mid_d1 },
            ProofRule::RingAddrId { aux_node: None },
        )?;

        let mut eq_z0_mid = Some(s_z0_aluz0);
        for st in [
            s_aluz0_lhs,
            s_assoc,
            s_rhs_cw0,
            s_cw0_wix,
            s_wix_wd1,
            s_wd1_mid,
        ] {
            eq_z0_mid = self.chain_eq(dag, eq_z0_mid, Some(st));
        }
        let eq_z0_mid = eq_z0_mid?;

        if cd2 == 0 {
            return Some((mid_d1, eq_z0_mid));
        }

        let z1 = dag.addr_offset(z0, cd2);
        let s_z1_cur = self.try_emit(
            dag,
            Constraint::Eq { a: z1, b: cur_node },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let s_cur_z1 = self.emit_eq_sym(dag, s_z1_cur)?;
        let z1_mid = dag.addr_offset(mid_d1, cd2);
        let s_z1_z1mid = self.try_emit(
            dag,
            Constraint::Eq { a: z1, b: z1_mid },
            ProofRule::Congruence {
                eq1: Some(eq_z0_mid),
                eq2: None,
                eq3: None,
                feq: None,
            },
        )?;
        let flat_b = dag.addr_val(Some(b0_n), Some(ix_n), csc, d1.wrapping_add(cd2), u64::MAX);
        let s_z1mid_flat = self.try_emit(
            dag,
            Constraint::Eq {
                a: z1_mid,
                b: flat_b,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let c12 = self.chain_eq(dag, Some(s_cur_z1), Some(s_z1_z1mid));
        let eq_cur_flat = self.chain_eq(dag, c12, Some(s_z1mid_flat))?;
        Some((flat_b, eq_cur_flat))
    }
    /// Associative-commutative ring equality for arbitrary nested `Add` / `AddrVal(scale=1)` trees
    /// (e.g. `AddrVal(AddrVal(rdi, rcx, 1, 80), rbx, 1, 0) == Add(rcx, Add(Add(rdi, 80), rbx))`).
    pub(super) fn prove_ac_add_eq(&mut self, dag: &mut SymDag, ca: u16, cb: u16) -> Option<u16> {
        fn collect_add_terms(dag: &SymDag, n: u16, terms: &mut Vec<u16>, k: &mut u64, depth: u8) {
            if depth == 0 || terms.len() > 10 {
                terms.push(n);
                return;
            }
            match dag.nodes.get(n as usize).copied() {
                Some(SymNode::Const(c)) => *k = k.wrapping_add(c),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    collect_add_terms(dag, a, terms, k, depth - 1);
                    collect_add_terms(dag, b, terms, k, depth - 1);
                }
                Some(SymNode::AddrVal {
                    base: Some(b),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) => {
                    *k = k.wrapping_add(disp);
                    collect_add_terms(dag, b, terms, k, depth - 1);
                }
                Some(SymNode::AddrVal {
                    base: Some(b),
                    index: Some(ix),
                    scale: 1,
                    disp,
                    mask: u64::MAX,
                }) => {
                    *k = k.wrapping_add(disp);
                    collect_add_terms(dag, b, terms, k, depth - 1);
                    collect_add_terms(dag, ix, terms, k, depth - 1);
                }
                Some(SymNode::UnaryVal {
                    un_op: UnaryOp::Inc,
                    w: Width::W64,
                    a,
                }) => {
                    *k = k.wrapping_add(1);
                    collect_add_terms(dag, a, terms, k, depth - 1);
                }
                Some(SymNode::UnaryVal {
                    un_op: UnaryOp::Dec,
                    w: Width::W64,
                    a,
                }) => {
                    *k = k.wrapping_sub(1);
                    collect_add_terms(dag, a, terms, k, depth - 1);
                }
                _ => terms.push(n),
            }
        }
        let mut ta = Vec::new();
        let mut ka = 0u64;
        collect_add_terms(dag, ca, &mut ta, &mut ka, 6);
        if ta.len() > 10 {
            return None;
        }
        let mut tb = Vec::new();
        let mut kb = 0u64;
        collect_add_terms(dag, cb, &mut tb, &mut kb, 6);
        if tb.len() > 10 || ka != kb {
            return None;
        }
        if ta.len() + usize::from(ka != 0) <= 1 && tb.len() + usize::from(kb != 0) <= 1 {
            return None;
        }
        ta.sort_unstable();
        tb.sort_unstable();
        if ta != tb {
            return None;
        }
        let (canon_a, eq_a) = self.prove_canonical_add_chain(dag, ca)?;
        let (canon_b, eq_b) = self.prove_canonical_add_chain(dag, cb)?;
        if canon_a != canon_b {
            return None;
        }
        let eq_b_rev = match eq_b {
            Some(s) => Some(self.emit_eq_sym(dag, s)?),
            None => None,
        };
        match (eq_a, eq_b_rev) {
            (Some(s1), Some(s2)) => self.chain_eq(dag, Some(s1), Some(s2)),
            (Some(s1), None) => Some(s1),
            (None, Some(s2)) => Some(s2),
            (None, None) => Some(self.emit_eq_refl(dag, ca)),
        }
    }
    /// Flatten an additive `Add`/`AddrVal(scale=1)` tree into a strictly right-associated,
    /// node-ID-sorted `Add` chain with constants folded at the tail.
    fn prove_canonical_add_chain(
        &mut self,
        dag: &mut SymDag,
        n: u16,
    ) -> Option<(u16, Option<u16>)> {
        let (flat, eq_flat) = self.prove_flatten_add_leaves(dag, n, 6)?;
        let (sorted, eq_sort) = self.prove_sort_add_chain(dag, flat)?;
        let (folded, eq_fold) = self.prove_fold_trailing_consts(dag, sorted)?;
        let eq12 = self.chain_eq(dag, eq_flat, eq_sort);
        let eq123 = self.chain_eq(dag, eq12, eq_fold);
        Some((folded, eq123))
    }
    fn prove_append_add_chain(
        &mut self,
        dag: &mut SymDag,
        lhs: u16,
        rhs: u16,
    ) -> Option<(u16, Option<u16>)> {
        let orig = dag.alu_val(Width::W64, AluOp::Add, lhs, rhs);
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: x,
            b: y,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(lhs as usize).copied()
        {
            let y_rhs = dag.alu_val(Width::W64, AluOp::Add, y, rhs);
            let assoc = dag.alu_val(Width::W64, AluOp::Add, x, y_rhs);
            let s_assoc = self.try_emit(
                dag,
                Constraint::Eq { a: orig, b: assoc },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let (yr_flat, eq_yr) = self.prove_append_add_chain(dag, y, rhs)?;
            if let Some(eyr) = eq_yr {
                let rx = self.emit_eq_refl(dag, x);
                let fin = dag.alu_val(Width::W64, AluOp::Add, x, yr_flat);
                let s_cong = self.try_emit(
                    dag,
                    Constraint::Eq { a: assoc, b: fin },
                    ProofRule::Congruence {
                        eq1: Some(rx),
                        eq2: Some(eyr),
                        eq3: None,
                        feq: None,
                    },
                )?;
                let eq = self.chain_eq(dag, Some(s_assoc), Some(s_cong));
                Some((fin, eq))
            } else {
                Some((assoc, Some(s_assoc)))
            }
        } else {
            Some((orig, None))
        }
    }
    fn prove_flatten_add_leaves(
        &mut self,
        dag: &mut SymDag,
        n: u16,
        depth: u8,
    ) -> Option<(u16, Option<u16>)> {
        if depth == 0 {
            return Some((n, None));
        }
        match dag.nodes.get(n as usize).copied()? {
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            } => {
                let (fa, eqa) = self.prove_flatten_add_leaves(dag, a, depth - 1)?;
                let (fb, eqb) = self.prove_flatten_add_leaves(dag, b, depth - 1)?;
                let eq_cong = if fa != a || fb != b {
                    let s1 = eqa.unwrap_or_else(|| self.emit_eq_refl(dag, a));
                    let s2 = eqb.unwrap_or_else(|| self.emit_eq_refl(dag, b));
                    let rebuilt = dag.alu_val(Width::W64, AluOp::Add, fa, fb);
                    Some(self.try_emit(
                        dag,
                        Constraint::Eq { a: n, b: rebuilt },
                        ProofRule::Congruence {
                            eq1: Some(s1),
                            eq2: Some(s2),
                            eq3: None,
                            feq: None,
                        },
                    )?)
                } else {
                    None
                };
                let (app, eq_app) = self.prove_append_add_chain(dag, fa, fb)?;
                Some((app, self.chain_eq(dag, eq_cong, eq_app)))
            }
            SymNode::AddrVal {
                base: Some(b),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            } => {
                if disp == 0 {
                    let s_eq = self
                        .try_emit(
                            dag,
                            Constraint::Eq { a: n, b },
                            ProofRule::RingAddrId { aux_node: None },
                        )
                        .or_else(|| {
                            let r = self.try_emit(
                                dag,
                                Constraint::Eq { a: b, b: n },
                                ProofRule::RingAddrId { aux_node: None },
                            )?;
                            self.emit_eq_sym(dag, r)
                        })?;
                    let (fb, eqb) = self.prove_flatten_add_leaves(dag, b, depth - 1)?;
                    Some((fb, self.chain_eq(dag, Some(s_eq), eqb)))
                } else {
                    let cd = dag.const_u64(disp);
                    let add_bd = dag.alu_val(Width::W64, AluOp::Add, b, cd);
                    let s_rev = self.try_emit(
                        dag,
                        Constraint::Eq { a: add_bd, b: n },
                        ProofRule::RingAddrId { aux_node: None },
                    )?;
                    let s_eq = self.emit_eq_sym(dag, s_rev)?;
                    let (flat, eq_f) = self.prove_flatten_add_leaves(dag, add_bd, depth - 1)?;
                    Some((flat, self.chain_eq(dag, Some(s_eq), eq_f)))
                }
            }
            SymNode::AddrVal {
                base: Some(b),
                index: Some(ix),
                scale: 1,
                disp,
                mask: u64::MAX,
            } => {
                if disp == 0 {
                    let add_bi = dag.alu_val(Width::W64, AluOp::Add, b, ix);
                    let s_rev = self.try_emit(
                        dag,
                        Constraint::Eq { a: add_bi, b: n },
                        ProofRule::RingAddrId { aux_node: None },
                    )?;
                    let s_eq = self.emit_eq_sym(dag, s_rev)?;
                    let (flat, eq_f) = self.prove_flatten_add_leaves(dag, add_bi, depth - 1)?;
                    Some((flat, self.chain_eq(dag, Some(s_eq), eq_f)))
                } else {
                    let ixd = dag.addr_offset(ix, disp);
                    let mid = dag.addr_val(Some(b), Some(ixd), 1, 0, u64::MAX);
                    let add_b_ixd = dag.alu_val(Width::W64, AluOp::Add, b, ixd);
                    let s1_rev = self.try_emit(
                        dag,
                        Constraint::Eq { a: mid, b: n },
                        ProofRule::RingAddrId { aux_node: None },
                    )?;
                    let s1 = self.emit_eq_sym(dag, s1_rev)?;
                    let s2_rev = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: add_b_ixd,
                            b: mid,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    )?;
                    let s2 = self.emit_eq_sym(dag, s2_rev)?;
                    let s12 = self.chain_eq(dag, Some(s1), Some(s2))?;
                    let (flat, eq_f) = self.prove_flatten_add_leaves(dag, add_b_ixd, depth - 1)?;
                    Some((flat, self.chain_eq(dag, Some(s12), eq_f)))
                }
            }
            SymNode::UnaryVal {
                un_op: UnaryOp::Inc,
                w: Width::W64,
                a,
            } => {
                let c1 = dag.const_u64(1);
                let add_a1 = dag.alu_val(Width::W64, AluOp::Add, a, c1);
                let s_eq = self
                    .try_emit(
                        dag,
                        Constraint::Eq { a: n, b: add_a1 },
                        ProofRule::RingAddrId { aux_node: None },
                    )
                    .or_else(|| {
                        let r = self.try_emit(
                            dag,
                            Constraint::Eq { a: add_a1, b: n },
                            ProofRule::RingAddrId { aux_node: None },
                        )?;
                        self.emit_eq_sym(dag, r)
                    })?;
                let (flat, eq_f) = self.prove_flatten_add_leaves(dag, add_a1, depth - 1)?;
                Some((flat, self.chain_eq(dag, Some(s_eq), eq_f)))
            }
            SymNode::UnaryVal {
                un_op: UnaryOp::Dec,
                w: Width::W64,
                a,
            } => {
                let cm1 = dag.const_u64(u64::MAX);
                let add_am1 = dag.alu_val(Width::W64, AluOp::Add, a, cm1);
                let s_eq = self
                    .try_emit(
                        dag,
                        Constraint::Eq { a: n, b: add_am1 },
                        ProofRule::RingAddrId { aux_node: None },
                    )
                    .or_else(|| {
                        let r = self.try_emit(
                            dag,
                            Constraint::Eq { a: add_am1, b: n },
                            ProofRule::RingAddrId { aux_node: None },
                        )?;
                        self.emit_eq_sym(dag, r)
                    })?;
                let (flat, eq_f) = self.prove_flatten_add_leaves(dag, add_am1, depth - 1)?;
                Some((flat, self.chain_eq(dag, Some(s_eq), eq_f)))
            }
            _ => Some((n, None)),
        }
    }
    fn prove_sort_add_chain(&mut self, dag: &mut SymDag, chain: u16) -> Option<(u16, Option<u16>)> {
        let key_of = |dag: &SymDag, t: u16| -> (bool, u16) { (dag.const_of(t).is_some(), t) };
        let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: head,
            b: tail,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(chain as usize).copied()
        else {
            return Some((chain, None));
        };
        // Recursively sort `tail`, then insert `head` into the sorted `tail`!
        let (stail, eq_tail) = self.prove_sort_add_chain(dag, tail)?;
        let (cur, mut cur_eq) = if let Some(et) = eq_tail {
            let rh = self.emit_eq_refl(dag, head);
            let rebuilt = dag.alu_val(Width::W64, AluOp::Add, head, stail);
            let sc = self.try_emit(
                dag,
                Constraint::Eq {
                    a: chain,
                    b: rebuilt,
                },
                ProofRule::Congruence {
                    eq1: Some(rh),
                    eq2: Some(et),
                    eq3: None,
                    feq: None,
                },
            )?;
            (rebuilt, Some(sc))
        } else {
            (chain, None)
        };
        // Insert `head` into right-associated sorted chain `stail`.
        let (fin, eq_ins) = self.prove_insert_sorted_add(dag, cur, &key_of)?;
        cur_eq = self.chain_eq(dag, cur_eq, eq_ins);
        Some((fin, cur_eq))
    }
    fn prove_insert_sorted_add(
        &mut self,
        dag: &mut SymDag,
        chain: u16,
        key_of: &impl Fn(&SymDag, u16) -> (bool, u16),
    ) -> Option<(u16, Option<u16>)> {
        let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: x,
            b: rest,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(chain as usize).copied()
        else {
            return Some((chain, None));
        };
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: y,
            b: z,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(rest as usize).copied()
        {
            if key_of(dag, x) <= key_of(dag, y) {
                return Some((chain, None));
            }
            // Swap `x` and `y`: `Add(x, Add(y, z)) == Add(Add(x, y), z) == Add(Add(y, x), z) == Add(y, Add(x, z))`.
            let xy = dag.alu_val(Width::W64, AluOp::Add, x, y);
            let yx = dag.alu_val(Width::W64, AluOp::Add, y, x);
            let left1 = dag.alu_val(Width::W64, AluOp::Add, xy, z);
            let left2 = dag.alu_val(Width::W64, AluOp::Add, yx, z);
            let xz = dag.alu_val(Width::W64, AluOp::Add, x, z);
            let right2 = dag.alu_val(Width::W64, AluOp::Add, y, xz);
            let s1_rev = self.try_emit(
                dag,
                Constraint::Eq { a: left1, b: chain },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let s1 = self.emit_eq_sym(dag, s1_rev)?;
            let s_comm = self.try_emit(
                dag,
                Constraint::Eq { a: xy, b: yx },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let rz = self.emit_eq_refl(dag, z);
            let s2 = self.try_emit(
                dag,
                Constraint::Eq { a: left1, b: left2 },
                ProofRule::Congruence {
                    eq1: Some(s_comm),
                    eq2: Some(rz),
                    eq3: None,
                    feq: None,
                },
            )?;
            let s3 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: left2,
                    b: right2,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let s12 = self.chain_eq(dag, Some(s1), Some(s2))?;
            let s123 = self.chain_eq(dag, Some(s12), Some(s3))?;
            let (xz_ins, eq_xz) = self.prove_insert_sorted_add(dag, xz, key_of)?;
            if let Some(exz) = eq_xz {
                let ry = self.emit_eq_refl(dag, y);
                let fin = dag.alu_val(Width::W64, AluOp::Add, y, xz_ins);
                let s4 = self.try_emit(
                    dag,
                    Constraint::Eq { a: right2, b: fin },
                    ProofRule::Congruence {
                        eq1: Some(ry),
                        eq2: Some(exz),
                        eq3: None,
                        feq: None,
                    },
                )?;
                Some((fin, self.chain_eq(dag, Some(s123), Some(s4))))
            } else {
                Some((right2, Some(s123)))
            }
        } else {
            if key_of(dag, x) <= key_of(dag, rest) {
                return Some((chain, None));
            }
            let swapped = dag.alu_val(Width::W64, AluOp::Add, rest, x);
            let s = self.try_emit(
                dag,
                Constraint::Eq {
                    a: chain,
                    b: swapped,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            Some((swapped, Some(s)))
        }
    }
    fn prove_fold_trailing_consts(
        &mut self,
        dag: &mut SymDag,
        chain: u16,
    ) -> Option<(u16, Option<u16>)> {
        let Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: x,
            b: tail,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(chain as usize).copied()
        else {
            return Some((chain, None));
        };
        let (ftail, eq_tail) = self.prove_fold_trailing_consts(dag, tail)?;
        let (cur, mut cur_eq) = if let Some(et) = eq_tail {
            let rx = self.emit_eq_refl(dag, x);
            let rebuilt = dag.alu_val(Width::W64, AluOp::Add, x, ftail);
            let sc = self.try_emit(
                dag,
                Constraint::Eq {
                    a: chain,
                    b: rebuilt,
                },
                ProofRule::Congruence {
                    eq1: Some(rx),
                    eq2: Some(et),
                    eq3: None,
                    feq: None,
                },
            )?;
            (rebuilt, Some(sc))
        } else {
            (chain, None)
        };
        if let (Some(cx), Some(ct)) = (dag.const_of(x), dag.const_of(ftail)) {
            let sum_c = dag.const_u64(cx.wrapping_add(ct));
            let se = self.try_emit(
                dag,
                Constraint::Eq { a: cur, b: sum_c },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            cur_eq = self.chain_eq(dag, cur_eq, Some(se));
            return Some((sum_c, cur_eq));
        }
        if dag.const_of(ftail) == Some(0) {
            let sz = self.try_emit(
                dag,
                Constraint::Eq { a: cur, b: x },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            cur_eq = self.chain_eq(dag, cur_eq, Some(sz));
            return Some((x, cur_eq));
        }
        Some((cur, cur_eq))
    }
    /// If `node == Sub(Const(c), AddrVal(Some(x), None, _, d, MAX))` with `c >= d && d > 0`,
    /// prove `Eq(node, Sub(Const(c - d), x))` via `(c - d) - x == c - (d + x)`.
    pub(super) fn prove_sub_const_addr_eq(
        &mut self,
        dag: &mut SymDag,
        node: u16,
    ) -> Option<(u16, u16)> {
        let SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: ca,
            b: cb,
            cf_in: AbsFlagPub::Const(false),
        } = dag.nodes.get(node as usize).copied()?
        else {
            return None;
        };
        let c_val = dag.const_of(ca)?;
        let SymNode::AddrVal {
            base: Some(x),
            index: None,
            disp: d_val,
            mask: u64::MAX,
            ..
        } = dag.nodes.get(cb as usize).copied()?
        else {
            return None;
        };
        if c_val < d_val || d_val == 0 {
            return None;
        }
        let d_n = dag.const_u64(d_val);
        let cd_n = dag.const_u64(c_val - d_val);
        let sub_cd = dag.alu_val(Width::W64, AluOp::Sub, ca, d_n);
        let add_dx = dag.alu_val(Width::W64, AluOp::Add, d_n, x);
        let add_xd = dag.alu_val(Width::W64, AluOp::Add, x, d_n);
        let lhs_nested = dag.alu_val(Width::W64, AluOp::Sub, sub_cd, x);
        let rhs_add = dag.alu_val(Width::W64, AluOp::Sub, ca, add_dx);
        let target = dag.alu_val(Width::W64, AluOp::Sub, cd_n, x);
        let e_dx_xd = self.try_emit(
            dag,
            Constraint::Eq {
                a: add_dx,
                b: add_xd,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let e_xd_cb = self.try_emit(
            dag,
            Constraint::Eq { a: add_xd, b: cb },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let e_sub_cd = self.try_emit(
            dag,
            Constraint::Eq { a: sub_cd, b: cd_n },
            ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        )?;
        let e_assoc = self.try_emit(
            dag,
            Constraint::Eq {
                a: lhs_nested,
                b: rhs_add,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        let e_dx_cb = self.chain_eq(dag, Some(e_dx_xd), Some(e_xd_cb))?;
        let e_rhs_cur = self.try_emit(
            dag,
            Constraint::Eq {
                a: rhs_add,
                b: node,
            },
            ProofRule::Congruence {
                eq1: None,
                eq2: Some(e_dx_cb),
                eq3: None,
                feq: None,
            },
        )?;
        let e_lhs_tgt = self.try_emit(
            dag,
            Constraint::Eq {
                a: lhs_nested,
                b: target,
            },
            ProofRule::Congruence {
                eq1: Some(e_sub_cd),
                eq2: None,
                eq3: None,
                feq: None,
            },
        )?;
        let e_cur_rhs = self.emit_eq_sym(dag, e_rhs_cur)?;
        let e_rhs_lhs = self.emit_eq_sym(dag, e_assoc)?;
        let s1 = self.chain_eq(dag, Some(e_cur_rhs), Some(e_rhs_lhs));
        let eq = self.chain_eq(dag, s1, Some(e_lhs_tgt))?;
        Some((target, eq))
    }
    /// If `node == Xor(W64, x, Const(m))` (or commuted) with `m = 2^k - 1 < u64::MAX` and `Ule(x, Const(m))`,
    /// prove `Eq(node, Sub(W64, Const(m), x))` via `BitwiseShiftMul` (`XorMaskSub`).
    pub(super) fn prove_xor_mask_sub_eq(
        &mut self,
        dag: &mut SymDag,
        node: u16,
        depth: u8,
    ) -> Option<(u16, u16)> {
        let SymNode::AluVal {
            bin_op: AluOp::Xor,
            w: Width::W64,
            a: xa,
            b: xb,
            cf_in: AbsFlagPub::Const(false),
        } = dag.nodes.get(node as usize).copied()?
        else {
            return None;
        };
        let (x, um, m) = if let Some(m) = dag.const_of(xb) {
            (xa, xb, m)
        } else if let Some(m) = dag.const_of(xa) {
            (xb, xa, m)
        } else {
            return None;
        };
        if m == u64::MAX || (m & m.wrapping_add(1)) != 0 {
            return None;
        }
        let u_x_m = self.prove_ule_depth(dag, x, um, depth)?;
        let target = dag.alu_val(Width::W64, AluOp::Sub, um, x);
        let eq = self.try_emit(
            dag,
            Constraint::Eq { a: node, b: target },
            ProofRule::BitwiseShiftMul {
                p1: Some(u_x_m),
                p2: None,
            },
        )?;
        Some((target, eq))
    }
    pub fn prove_and_w32_to_w64_eq(
        &mut self,
        dag: &mut SymDag,
        node: u16,
        depth: u8,
    ) -> Option<(u16, u16)> {
        if let Some(SymNode::PackBytes {
            b0:
                AbsBytePub::SymByte {
                    node: x,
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
        }) = dag.nodes.get(node as usize).copied()
        {
            if n1 == x && n2 == x && n3 == x {
                let u32_max_n = dag.const_u64(0xffff_ffffu64);
                if let Some(u_x) = self.prove_ule_depth(dag, x, u32_max_n, depth) {
                    let and_n = dag.alu_val(Width::W64, AluOp::And, x, u32_max_n);
                    if let (Some(eq1), Some(eq2)) = (
                        self.try_emit(
                            dag,
                            Constraint::Eq { a: node, b: and_n },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        ),
                        self.try_emit(
                            dag,
                            Constraint::Eq { a: and_n, b: x },
                            ProofRule::BitwiseShiftMul {
                                p1: Some(u_x),
                                p2: None,
                            },
                        ),
                    ) {
                        if let Some(eq_tot) = self.try_emit(
                            dag,
                            Constraint::Eq { a: node, b: x },
                            ProofRule::EqTrans {
                                idx1: eq1,
                                idx2: eq2,
                            },
                        ) {
                            if let Some((w64_n, eq_x_w64)) =
                                self.prove_and_w32_to_w64_eq(dag, x, depth)
                            {
                                if let Some(eq_chain) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: node, b: w64_n },
                                    ProofRule::EqTrans {
                                        idx1: eq_tot,
                                        idx2: eq_x_w64,
                                    },
                                ) {
                                    return Some((w64_n, eq_chain));
                                }
                            }
                            return Some((x, eq_tot));
                        }
                    }
                }
            }
        }
        let SymNode::AluVal {
            bin_op: AluOp::And,
            w,
            a: x,
            b: m32_n,
            cf_in: AbsFlagPub::Const(false),
        } = dag.nodes.get(node as usize).copied()?
        else {
            return None;
        };
        if !matches!(w, Width::W32 | Width::W64) {
            return None;
        }
        let cm32 = dag.const_of(m32_n)?;
        if matches!(w, Width::W64) && matches!(cm32, 0xffu64 | 0xffffu64 | 0xffff_ffffu64) {
            if let Some(u_x) = self.prove_ule_depth(dag, x, m32_n, depth) {
                if let Some(eq) = self.try_emit(
                    dag,
                    Constraint::Eq { a: node, b: x },
                    ProofRule::BitwiseShiftMul {
                        p1: Some(u_x),
                        p2: None,
                    },
                ) {
                    return Some((x, eq));
                }
            }
            return None;
        }
        if matches!(w, Width::W64) && cm32 > 0xffff_ffffu64 {
            return None;
        }
        for hi in [0xfffu64, 0xffffu64, 0xffff_ffffu64] {
            if cm32 > hi {
                continue;
            }
            let inv = (!cm32) & hi;
            if inv >= 1 && inv <= 7 && (inv + 1).is_power_of_two() {
                let hi_n = dag.const_u64(hi);
                if let Some(u_x) = self.prove_ule_depth(dag, x, hi_n, depth) {
                    let m64_n = dag.const_u64(!inv);
                    let target = dag.alu_val(Width::W64, AluOp::And, x, m64_n);
                    if let Some(eq) = self.try_emit(
                        dag,
                        Constraint::Eq { a: node, b: target },
                        ProofRule::BitwiseShiftMul {
                            p1: Some(u_x),
                            p2: None,
                        },
                    ) {
                        return Some((target, eq));
                    }
                }
                break;
            }
        }
        if let Some(res) = self.try_pow2_and_w32_to_w64_eq(dag, node, w, x, cm32, depth) {
            return Some(res);
        }
        None
    }
}
