//! Modular DAG proof tactics supporting ACME v2 / PKCS#10 / SHA-256 M2 certification.
//!
//! Kept in a dedicated submodule to minimize cross-file diffs with parallel M2 tracks.

use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

use super::{ProofCtx, SymDag};

impl ProofCtx {
    /// General power-of-two mask widening for `And(W32/W64, x, Const(cm32)) == And(W64, x, Const(!inv))`
    /// where `cm32 == hi & !inv`, `hi = 2^k - 1` (e.g. `0x1e` -> `hi=0x1f`, `0xf8` -> `hi=0xff`,
    /// `0x1ff8` -> `hi=0x1fff`), and `inv in {1, 3, 7}`, chained strictly through frozen
    /// `uws_x86_ct` rules (`AndW32ToW64`, `AndMaskId`, `AndMaskCombine`, `Congruence`, `EqSym`, `EqTrans`).
    pub(super) fn try_pow2_and_w32_to_w64_eq(
        &mut self,
        dag: &mut SymDag,
        node: u16,
        w: Width,
        x: u16,
        cm32: u64,
        depth: u8,
    ) -> Option<(u16, u16)> {
        if cm32 == 0 || cm32 > 0xffff_ffffu64 {
            return None;
        }
        let sh = cm32.trailing_zeros() as u64;
        if !(1..=3).contains(&sh) {
            return None;
        }
        let inv = (1u64 << sh) - 1;
        let hi = cm32 | inv;
        if hi == u64::MAX || (hi & (hi + 1)) != 0 {
            return None;
        }
        let (s0, n0) = (self.steps.len(), dag.nodes.len());
        let hi_n = dag.const_u64(hi);
        if let Some(u_x) = self.prove_ule_depth(dag, x, hi_n, depth) {
            let cm32_n = dag.const_u64(cm32);
            let and_w64_cm = if w == Width::W64 {
                node
            } else {
                dag.alu_val(Width::W64, AluOp::And, x, cm32_n)
            };
            let eq_w = if w == Width::W64 {
                Some(self.emit_eq_refl(dag, node))
            } else {
                self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: node,
                        b: and_w64_cm,
                    },
                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                )
            };
            let and_hi = dag.alu_val(Width::W64, AluOp::And, x, hi_n);
            let eq_hi = self.try_emit(
                dag,
                Constraint::Eq { a: and_hi, b: x },
                ProofRule::BitwiseShiftMul {
                    p1: Some(u_x),
                    p2: None,
                },
            );
            let m64_n = dag.const_u64(!inv);
            let nested = dag.alu_val(Width::W64, AluOp::And, and_hi, m64_n);
            let target = dag.alu_val(Width::W64, AluOp::And, x, m64_n);
            let eq_comb = self.try_emit(
                dag,
                Constraint::Eq {
                    a: nested,
                    b: and_w64_cm,
                },
                ProofRule::BitwiseShiftMul { p1: None, p2: None },
            );
            let refl_m64 = self.emit_eq_refl(dag, m64_n);
            if let (Some(eq_w), Some(eq_hi), Some(eq_comb)) = (eq_w, eq_hi, eq_comb) {
                if let Some(eq_cong) = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: nested,
                        b: target,
                    },
                    ProofRule::Congruence {
                        eq1: Some(eq_hi),
                        eq2: Some(refl_m64),
                        eq3: None,
                        feq: None,
                    },
                ) {
                    if let Some(eq_cm_nested) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: and_w64_cm,
                            b: nested,
                        },
                        ProofRule::EqSym { idx: eq_comb },
                    ) {
                        if let Some(eq_cm_target) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: and_w64_cm,
                                b: target,
                            },
                            ProofRule::EqTrans {
                                idx1: eq_cm_nested,
                                idx2: eq_cong,
                            },
                        ) {
                            let eq_final = if w == Width::W64 {
                                Some(eq_cm_target)
                            } else {
                                self.try_emit(
                                    dag,
                                    Constraint::Eq { a: node, b: target },
                                    ProofRule::EqTrans {
                                        idx1: eq_w,
                                        idx2: eq_cm_target,
                                    },
                                )
                            };
                            if let Some(eq_final) = eq_final {
                                return Some((target, eq_final));
                            }
                        }
                    }
                }
            }
        }
        self.rollback_to(dag, s0, n0);
        None
    }

    /// Prove `Ule(Const(cl), AddrVal { base: Some(b0), index: Some(ix), scale: 1, disp, mask: MAX })`
    /// by summing proven constant lower bounds of `b0`, `ix`, and non-negative `disp` via `AddMono`
    /// + `RingAddrId` (e.g. `4 <= r_len + s_len + 2` in `build_p256_csr_der`'s 4x DER copy loop).
    pub(super) fn try_prove_const_le_addr_base_index_disp(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        cl: u64,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let SymNode::AddrVal {
            base: Some(b0),
            index: Some(ix),
            scale: 1,
            disp,
            mask: u64::MAX,
        } = dag.nodes.get(b as usize).copied()?
        else {
            return None;
        };
        if disp >= (1u64 << 32) {
            return None;
        }
        let lb_b = self.proven_const_lb_of(dag, b0).unwrap_or(0);
        let lb_ix = self.proven_const_lb_of(dag, ix).unwrap_or(0);
        let lb_bi = lb_b.checked_add(lb_ix)?;
        let lb_tot = lb_bi.checked_add(disp)?;
        if lb_tot < cl {
            return None;
        }
        let (s0, n0) = (self.steps.len(), dag.nodes.len());
        let res = (|| -> Option<u16> {
            let lb_b_n = dag.const_u64(lb_b);
            let lb_ix_n = dag.const_u64(lb_ix);
            let u_b = self.prove_ule_depth(dag, lb_b_n, b0, depth.saturating_sub(1))?;
            let u_ix = self.prove_ule_depth(dag, lb_ix_n, ix, depth.saturating_sub(1))?;
            let no_bi = self.prove_no_overflow_add_depth(dag, b0, ix, 2)?;
            let sum_lb_bi = dag.alu_val(Width::W64, AluOp::Add, lb_b_n, lb_ix_n);
            let sum_bi = dag.alu_val(Width::W64, AluOp::Add, b0, ix);
            let u_bi_expr = self.try_emit(
                dag,
                Constraint::Ule {
                    a: sum_lb_bi,
                    b: sum_bi,
                },
                ProofRule::AddSubOrder {
                    p1: u_b,
                    p2: Some(u_ix),
                    p3: Some(no_bi),
                },
            )?;
            let lb_bi_n = dag.const_u64(lb_bi);
            let eq_sum_lb = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sum_lb_bi,
                    b: lb_bi_n,
                },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            let u_bi = self.try_emit(
                dag,
                Constraint::Ule {
                    a: lb_bi_n,
                    b: sum_bi,
                },
                ProofRule::SubstConstraint {
                    c_idx: u_bi_expr,
                    eq_idx: eq_sum_lb,
                },
            )?;

            let (lb_tot_n, u_tot_on_expr, expr_node) = if disp == 0 {
                (lb_bi_n, u_bi, sum_bi)
            } else {
                let disp_n = dag.const_u64(disp);
                let no_bid = self.prove_no_overflow_add_depth(dag, sum_bi, disp_n, 2)?;
                let u_disp_refl = self.prove_ule_depth(dag, disp_n, disp_n, 0)?;
                let sum_lb_tot = dag.alu_val(Width::W64, AluOp::Add, lb_bi_n, disp_n);
                let sum_bid = dag.alu_val(Width::W64, AluOp::Add, sum_bi, disp_n);
                let u_bid_expr = self.try_emit(
                    dag,
                    Constraint::Ule {
                        a: sum_lb_tot,
                        b: sum_bid,
                    },
                    ProofRule::AddSubOrder {
                        p1: u_bi,
                        p2: Some(u_disp_refl),
                        p3: Some(no_bid),
                    },
                )?;
                let lb_tot_n = dag.const_u64(lb_tot);
                let eq_lb_tot = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: sum_lb_tot,
                        b: lb_tot_n,
                    },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                )?;
                let u_bid = self.try_emit(
                    dag,
                    Constraint::Ule {
                        a: lb_tot_n,
                        b: sum_bid,
                    },
                    ProofRule::SubstConstraint {
                        c_idx: u_bid_expr,
                        eq_idx: eq_lb_tot,
                    },
                )?;
                (lb_tot_n, u_bid, sum_bid)
            };

            let eq_expr_b = self.prove_eq(dag, expr_node, b)?;
            let u_lb_b = self.try_emit(
                dag,
                Constraint::Ule { a: lb_tot_n, b },
                ProofRule::SubstConstraint {
                    c_idx: u_tot_on_expr,
                    eq_idx: eq_expr_b,
                },
            )?;
            if cl == lb_tot && a == lb_tot_n {
                return Some(u_lb_b);
            }
            let u_cl_lb = self.try_emit(
                dag,
                Constraint::Ule { a, b: lb_tot_n },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            self.try_emit(
                dag,
                Constraint::Ule { a, b },
                ProofRule::OrderBasic {
                    p1: Some(u_cl_lb),
                    p2: Some(u_lb_b),
                },
            )
        })();
        if res.is_none() {
            self.rollback_to(dag, s0, n0);
        }
        res
    }

    /// Prove `Ult(Const(ca), AddrVal { base: Some(b0), index: Some(ix), scale: 1, disp, mask: MAX })`
    /// by proving `Ule(Const(ca + 1), b)` via `try_prove_const_le_addr_base_index_disp` and chaining
    /// `Ult(Const(ca), Const(ca + 1))`.
    pub(super) fn try_prove_const_lt_addr_base_index_disp(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let ca = dag.const_of(a)?;
        let cp1 = ca.checked_add(1)?;
        match dag.nodes.get(b as usize).copied() {
            Some(SymNode::AddrVal {
                base: Some(_),
                index: Some(_),
                scale: 1,
                disp,
                mask: u64::MAX,
            }) if disp < (1u64 << 32) => {}
            _ => return None,
        }
        let (s0, n0) = (self.steps.len(), dag.nodes.len());
        let cp1_n = dag.const_u64(cp1);
        if let Some(u_cp1_b) =
            self.try_prove_const_le_addr_base_index_disp(dag, cp1_n, cp1, b, depth)
        {
            if let Some(u_ca_cp1) = self.try_emit(
                dag,
                Constraint::Ult { a, b: cp1_n },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            ) {
                if let Some(s) = self.try_emit(
                    dag,
                    Constraint::Ult { a, b },
                    ProofRule::OrderBasic {
                        p1: Some(u_ca_cp1),
                        p2: Some(u_cp1_b),
                    },
                ) {
                    return Some(s);
                }
            }
        }
        self.rollback_to(dag, s0, n0);
        None
    }

    /// Prove `Eq(rcx_node, zero_node)` when `rcx_node == Shr(W64, x, Const(k))` and
    /// `x <= (1 << k) - 1` (e.g. `memset(dst, 0, len)` with `len < 8` where the qword
    /// `rep stosq` count `(len - min(len, (-dst)&7)) >> 3` is always 0).
    pub fn try_prove_shr_eq_zero(
        &mut self,
        dag: &mut SymDag,
        rcx_node: u16,
        zero_node: u16,
    ) -> Option<u16> {
        let SymNode::ShiftVal {
            sh_op: ShiftOp::Shr,
            w: Width::W64,
            a: x,
            cnt,
        } = dag.nodes.get(rcx_node as usize).copied()?
        else {
            return None;
        };
        let k = dag.const_of(cnt)?;
        if k == 0 || k >= 64 {
            return None;
        }
        let max_x = (1u64 << k) - 1;
        let (s0, n0) = (self.steps.len(), dag.nodes.len());
        let res = (|| -> Option<u16> {
            let max_x_n = dag.const_u64(max_x);
            let u_x = self.prove_ule_depth(dag, x, max_x_n, 3)?;
            let u_shr_zero = self.try_emit(
                dag,
                Constraint::Ule {
                    a: rcx_node,
                    b: zero_node,
                },
                ProofRule::BitwiseShiftMul {
                    p1: Some(u_x),
                    p2: None,
                },
            )?;
            let u_zero_shr = self.prove_ule_depth(dag, zero_node, rcx_node, 0)?;
            self.try_emit(
                dag,
                Constraint::Eq {
                    a: rcx_node,
                    b: zero_node,
                },
                ProofRule::OrderBasic {
                    p1: Some(u_shr_zero),
                    p2: Some(u_zero_shr),
                },
            )
        })();
        if res.is_none() {
            self.rollback_to(dag, s0, n0);
        }
        res
    }

    /// Reassociate `Add(W64, x, AddrVal(Some(y), None, _, d, MAX))` (or commuted) into
    /// `Add(W64, Add(W64, x, Const(d)), y)` to prove `Ult(a, b)`.
    /// Handles 8x-unrolled tail loops where LLVM omits the `< 8` bypass phi and the loop
    /// widener represents `(8*k + 8) + t` as `(8*k) + (t + 8)` (`build_metadata_guest_attr_put_request`).
    pub(super) fn try_prove_add_addr_disp_lt(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        if depth == 0 {
            return None;
        }
        let SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: la,
            b: lb,
            cf_in: AbsFlagPub::Const(false),
        } = dag.nodes.get(a as usize).copied()?
        else {
            return None;
        };
        let extract =
            |side: u16, other: u16, side_is_right: bool| -> Option<(u16, u16, u16, u64, bool)> {
                match dag.nodes.get(side as usize).copied() {
                    Some(SymNode::AddrVal {
                        base: Some(y),
                        index: None,
                        disp,
                        mask: u64::MAX,
                        ..
                    }) if disp > 0 && disp < (1u64 << 32) => {
                        Some((other, side, y, disp, side_is_right))
                    }
                    _ => None,
                }
            };
        let (x, addr_yd, y, d, addr_on_right) =
            extract(lb, la, true).or_else(|| extract(la, lb, false))?;
        let (s0, n0) = (self.steps.len(), dag.nodes.len());
        let res = (|| -> Option<u16> {
            let d_n = dag.const_u64(d);
            let xd = dag.alu_val(Width::W64, AluOp::Add, x, d_n);
            let reassoc = dag.alu_val(Width::W64, AluOp::Add, xd, y);

            // Prove `reassoc < b` (or `hi + y < b` for an `eq_adj` partner `hi` of `x + d`)
            // BEFORE emitting the 10-step `reassoc == a` equality chain so misses do not churn
            // `steps`/`max_epoch`/`max_cache`.
            let direct_ult = self.prove_ult_depth(dag, reassoc, b, depth - 1);
            let partner_hit = if direct_ult.is_some() {
                None
            } else {
                let mut hit: Option<(u16, u16, u16, bool, Option<u16>)> = None;
                // (hi, ult_hi_b, eq_step, is_forward, addr_xd_opt)
                let try_node = |ctx: &mut ProofCtx,
                                dag: &mut SymDag,
                                node: u16,
                                addr_xd_opt: Option<u16>|
                 -> Option<(u16, u16, u16, bool, Option<u16>)> {
                    let cands: Vec<(u16, u16, bool)> = ctx
                        .eq_adj
                        .get(&node)
                        .map(|v| {
                            v.iter()
                                .copied()
                                .filter(|&(peer, _, _)| peer != node && peer != xd)
                                .collect()
                        })
                        .unwrap_or_default();
                    for (hi, step, is_forward) in cands {
                        let hi_y = dag.alu_val(Width::W64, AluOp::Add, hi, y);
                        if let Some(ult_hi_b) = ctx.prove_ult_depth(dag, hi_y, b, depth - 1) {
                            return Some((hi, ult_hi_b, step, is_forward, addr_xd_opt));
                        }
                    }
                    None
                };
                if let Some(h) = try_node(self, dag, xd, None) {
                    hit = Some(h);
                } else if let Some(addr_xd) = dag.find(SymNode::AddrVal {
                    base: Some(x),
                    index: None,
                    scale: 1,
                    disp: d,
                    mask: u64::MAX,
                }) {
                    if self.eq_adj.contains_key(&addr_xd) {
                        hit = try_node(self, dag, addr_xd, Some(addr_xd));
                    }
                }
                hit
            };
            if direct_ult.is_none() && partner_hit.is_none() {
                return None;
            }

            let add_yd = dag.alu_val(Width::W64, AluOp::Add, y, d_n);
            let add_dy = dag.alu_val(Width::W64, AluOp::Add, d_n, y);
            let x_dy = dag.alu_val(Width::W64, AluOp::Add, x, add_dy);

            // 1) `AddrVal(y, +d) == Add(y, d) == Add(d, y)`
            let eq_yd_addr = self.prove_add_const_eq_addr_offset(dag, y, d, addr_yd)?;
            let eq_addr_yd = self.try_emit(
                dag,
                Constraint::Eq {
                    a: addr_yd,
                    b: add_yd,
                },
                ProofRule::EqSym { idx: eq_yd_addr },
            )?;
            let eq_yd_dy = self.try_emit(
                dag,
                Constraint::Eq {
                    a: add_yd,
                    b: add_dy,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let eq_addr_dy = self.try_emit(
                dag,
                Constraint::Eq {
                    a: addr_yd,
                    b: add_dy,
                },
                ProofRule::EqTrans {
                    idx1: eq_addr_yd,
                    idx2: eq_yd_dy,
                },
            )?;
            // 2) `a == Add(x, Add(d, y))`
            let refl_x = self.emit_eq_refl(dag, x);
            let eq_a_xdy = if addr_on_right {
                self.try_emit(
                    dag,
                    Constraint::Eq { a, b: x_dy },
                    ProofRule::Congruence {
                        eq1: Some(refl_x),
                        eq2: Some(eq_addr_dy),
                        eq3: None,
                        feq: None,
                    },
                )?
            } else {
                let x_addryd = dag.alu_val(Width::W64, AluOp::Add, x, addr_yd);
                let eq_comm = self.try_emit(
                    dag,
                    Constraint::Eq { a, b: x_addryd },
                    ProofRule::RingAddrId { aux_node: None },
                )?;
                let eq_cong = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: x_addryd,
                        b: x_dy,
                    },
                    ProofRule::Congruence {
                        eq1: Some(refl_x),
                        eq2: Some(eq_addr_dy),
                        eq3: None,
                        feq: None,
                    },
                )?;
                self.try_emit(
                    dag,
                    Constraint::Eq { a, b: x_dy },
                    ProofRule::EqTrans {
                        idx1: eq_comm,
                        idx2: eq_cong,
                    },
                )?
            };
            // 3) `Add(Add(x, d), y) == Add(x, Add(d, y))` (`AddAssoc`), hence `reassoc == a`
            let eq_re_xdy = self.try_emit(
                dag,
                Constraint::Eq {
                    a: reassoc,
                    b: x_dy,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let eq_xdy_a = self.try_emit(
                dag,
                Constraint::Eq { a: x_dy, b: a },
                ProofRule::EqSym { idx: eq_a_xdy },
            )?;
            let eq_re_a = self.try_emit(
                dag,
                Constraint::Eq { a: reassoc, b: a },
                ProofRule::EqTrans {
                    idx1: eq_re_xdy,
                    idx2: eq_xdy_a,
                },
            )?;
            if let Some(ult_re_b) = direct_ult {
                return self.try_emit(
                    dag,
                    Constraint::Ult { a, b },
                    ProofRule::SubstConstraint {
                        c_idx: ult_re_b,
                        eq_idx: eq_re_a,
                    },
                );
            }
            if let Some((hi, ult_hi_b, step, is_forward, addr_xd_opt)) = partner_hit {
                let node = addr_xd_opt.unwrap_or(xd);
                let eq_n_p = if !is_forward {
                    self.try_emit(
                        dag,
                        Constraint::Eq { a: node, b: hi },
                        ProofRule::EqSym { idx: step },
                    )?
                } else {
                    step
                };
                let eq_xd_hi = if let Some(addr_xd) = addr_xd_opt {
                    let eq_xd_addr = self.prove_add_const_eq_addr_offset(dag, x, d, addr_xd)?;
                    self.try_emit(
                        dag,
                        Constraint::Eq { a: xd, b: hi },
                        ProofRule::EqTrans {
                            idx1: eq_xd_addr,
                            idx2: eq_n_p,
                        },
                    )?
                } else {
                    eq_n_p
                };
                let refl_y = self.emit_eq_refl(dag, y);
                let hi_y = dag.alu_val(Width::W64, AluOp::Add, hi, y);
                let eq_hi_xd = self.try_emit(
                    dag,
                    Constraint::Eq { a: hi, b: xd },
                    ProofRule::EqSym { idx: eq_xd_hi },
                )?;
                let eq_hiy_re = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: hi_y,
                        b: reassoc,
                    },
                    ProofRule::Congruence {
                        eq1: Some(eq_hi_xd),
                        eq2: Some(refl_y),
                        eq3: None,
                        feq: None,
                    },
                )?;
                let eq_hiy_a = self.try_emit(
                    dag,
                    Constraint::Eq { a: hi_y, b: a },
                    ProofRule::EqTrans {
                        idx1: eq_hiy_re,
                        idx2: eq_re_a,
                    },
                )?;
                return self.try_emit(
                    dag,
                    Constraint::Ult { a, b },
                    ProofRule::SubstConstraint {
                        c_idx: ult_hi_b,
                        eq_idx: eq_hiy_a,
                    },
                );
            }
            None
        })();
        if res.is_none() {
            self.rollback_to(dag, s0, n0);
        }
        res
    }

    /// Find an already-derived `Ne(x, y)` or `Ne(y, x)` step (`OrderBasic` accepts either order).
    fn find_ne_either(&self, x: u16, y: u16) -> Option<u16> {
        self.find_step(&Constraint::Ne { a: x, b: y })
            .or_else(|| self.find_step(&Constraint::Ne { a: y, b: x }))
    }

    /// Prove `Eq(Add(x_base, Const(2)), r12)` where `x_base = AddrVal(s, r, 1, 0)` and
    /// `r12 = AddrVal(s, r, 1, 2)` via nested `AddrVal` + `RingAddrId`.
    fn prove_eq_add_x_2_r12(&mut self, dag: &mut SymDag, x_base: u16, r12: u16) -> Option<u16> {
        let c2 = dag.const_u64(2);
        let add_x_2 = dag.alu_val(Width::W64, AluOp::Add, x_base, c2);
        let addr_x_2 = dag.addr_val(Some(x_base), None, 1, 2, u64::MAX);
        let eq1 = self.prove_add_const_eq_addr_offset(dag, x_base, 2, addr_x_2)?;
        let eq2 = self.try_emit(
            dag,
            Constraint::Eq {
                a: addr_x_2,
                b: r12,
            },
            ProofRule::RingAddrId { aux_node: None },
        )?;
        self.try_emit(
            dag,
            Constraint::Eq { a: add_x_2, b: r12 },
            ProofRule::EqTrans {
                idx1: eq1,
                idx2: eq2,
            },
        )
    }

    /// Given `u_x_hi: Ult(x, hi)`, `eq_sub_lo: Eq(Sub(hi, 1), lo)`, and `Ne(x, lo)`,
    /// emit `Ult(x, lo)` via `SuccPredOrder` + `SubstConstraint` + `OrderBasic`.
    fn step_down_ult_via_sub1(
        &mut self,
        dag: &mut SymDag,
        x: u16,
        hi: u16,
        lo: u16,
        u_x_hi: u16,
        eq_sub_lo: u16,
    ) -> Option<u16> {
        if let Some(s) = self.find_step(&Constraint::Ult { a: x, b: lo }) {
            return Some(s);
        }
        let ne_x_lo = self.find_ne_either(x, lo)?;
        let c1 = dag.const_u64(1);
        let sub_hi_1 = dag.alu_val(Width::W64, AluOp::Sub, hi, c1);
        let ule_x_sub = self.try_emit(
            dag,
            Constraint::Ule { a: x, b: sub_hi_1 },
            ProofRule::SuccPredOrder {
                p_idx: u_x_hi,
                const_node: c1,
            },
        )?;
        let ule_x_lo = self.try_emit(
            dag,
            Constraint::Ule { a: x, b: lo },
            ProofRule::SubstConstraint {
                c_idx: ule_x_sub,
                eq_idx: eq_sub_lo,
            },
        )?;
        self.try_emit(
            dag,
            Constraint::Ult { a: x, b: lo },
            ProofRule::OrderBasic {
                p1: Some(ule_x_lo),
                p2: Some(ne_x_lo),
            },
        )
    }

    /// Prove `Ult` across a 4x-unrolled loop over `b = AddrVal(Some(s), Some(r), 1, 2, MAX)`
    /// (`build_p256_csr_der`'s DER signature copy loop) with mid-body exits against
    /// `Inc(X)`, `X`, `Dec(X)` where `X = AddrVal(Some(s), Some(r), 1, 0, MAX)`:
    /// - `Ult(base_i, Inc(X))`, `Ult(base_i, X)`, `Ult(base_i, Dec(X))` via `SuccPredOrder`
    /// - `Ult(base_i + 4, r12)` from `Ult(base_i, Dec(X))` and `Ne(base_i + 4, r12)`.
    pub(super) fn try_prove_unrolled_addr_step_ult(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        if depth == 0 {
            return None;
        }
        // Identify `(s, r, target_stage)` from `b`:
        //   stage 3 = AddrVal(s, r, 1, 2)  (goal `base_i + 4 < r12`)
        //   stage 2 = Inc(X)               (goal `base_i < Inc(X)`)
        //   stage 1 = X                    (goal `base_i < X`)
        //   stage 0 = Dec(X)               (goal `base_i < Dec(X)`)
        let (s_n, r_n, stage): (u16, u16, u8) = match dag.nodes.get(b as usize).copied()? {
            SymNode::AddrVal {
                base: Some(s),
                index: Some(r),
                scale: 1,
                disp: 2,
                mask: u64::MAX,
            } => (s, r, 3),
            SymNode::UnaryVal {
                un_op: UnaryOp::Inc,
                w: Width::W64,
                a: inner,
            } => match dag.nodes.get(inner as usize).copied()? {
                SymNode::AddrVal {
                    base: Some(s),
                    index: Some(r),
                    scale: 1,
                    disp: 0,
                    mask: u64::MAX,
                } => (s, r, 2),
                _ => return None,
            },
            SymNode::AddrVal {
                base: Some(s),
                index: Some(r),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            } => (s, r, 1),
            SymNode::UnaryVal {
                un_op: UnaryOp::Dec,
                w: Width::W64,
                a: inner,
            } => match dag.nodes.get(inner as usize).copied()? {
                SymNode::AddrVal {
                    base: Some(s),
                    index: Some(r),
                    scale: 1,
                    disp: 0,
                    mask: u64::MAX,
                } => (s, r, 0),
                _ => return None,
            },
            _ => return None,
        };

        // For stage 3, `a` must be `base_i + 4` (either `AluVal(Add, base_i, 4)` or `AddrVal(base_i, +4)`).
        let base_i: u16 = if stage == 3 {
            match dag.nodes.get(a as usize).copied()? {
                SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: x,
                    b: k,
                    cf_in: AbsFlagPub::Const(false),
                } if dag.const_of(k) == Some(4) => x,
                SymNode::AddrVal {
                    base: Some(x),
                    index: None,
                    disp: 4,
                    mask: u64::MAX,
                    ..
                } => x,
                _ => return None,
            }
        } else {
            a
        };

        let (s0, n0) = (self.steps.len(), dag.nodes.len());
        let res = (|| -> Option<u16> {
            let x_base = dag.intern(SymNode::AddrVal {
                base: Some(s_n),
                index: Some(r_n),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            });
            let r12 = dag.intern(SymNode::AddrVal {
                base: Some(s_n),
                index: Some(r_n),
                scale: 1,
                disp: 2,
                mask: u64::MAX,
            });
            let x_inc = dag.intern(SymNode::UnaryVal {
                un_op: UnaryOp::Inc,
                w: Width::W64,
                a: x_base,
            });
            let x_dec = dag.intern(SymNode::UnaryVal {
                un_op: UnaryOp::Dec,
                w: Width::W64,
                a: x_base,
            });
            let c1 = dag.const_u64(1);
            let c2 = dag.const_u64(2);
            let c3 = dag.const_u64(3);
            let c4 = dag.const_u64(4);

            // Need `Ult(base_i, r12)` already established (or provable at depth - 1).
            let u_r12 = self
                .find_step(&Constraint::Ult { a: base_i, b: r12 })
                .or_else(|| self.prove_ult_depth(dag, base_i, r12, depth - 1))?;

            // Build `Eq(Add(x_base, 2), r12)` and `Eq(Add(x_base, 1), x_inc)`.
            let eq_addx2_r12 = self.prove_eq_add_x_2_r12(dag, x_base, r12)?;
            let add_x_2 = dag.alu_val(Width::W64, AluOp::Add, x_base, c2);
            let eq_r12_addx2 = self.try_emit(
                dag,
                Constraint::Eq { a: r12, b: add_x_2 },
                ProofRule::EqSym { idx: eq_addx2_r12 },
            )?;
            let add_x_1 = dag.alu_val(Width::W64, AluOp::Add, x_base, c1);
            let eq_addx1_inc = self.try_emit(
                dag,
                Constraint::Eq {
                    a: add_x_1,
                    b: x_inc,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;

            // Step 1: `Sub(r12, 1) == Sub(Add(X, 2), 1) == Add(X, Sub(2, 1)) == Add(X, 1) == Inc(X)`
            let sub_r12_1 = dag.alu_val(Width::W64, AluOp::Sub, r12, c1);
            let sub_addx2_1 = dag.alu_val(Width::W64, AluOp::Sub, add_x_2, c1);
            let sub_2_1 = dag.alu_val(Width::W64, AluOp::Sub, c2, c1);
            let add_x_sub21 = dag.alu_val(Width::W64, AluOp::Add, x_base, sub_2_1);
            let refl_c1 = self.emit_eq_refl(dag, c1);
            let refl_x = self.emit_eq_refl(dag, x_base);
            let eq_s1_a = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_r12_1,
                    b: sub_addx2_1,
                },
                ProofRule::Congruence {
                    eq1: Some(eq_r12_addx2),
                    eq2: Some(refl_c1),
                    eq3: None,
                    feq: None,
                },
            )?;
            let eq_s1_b = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_addx2_1,
                    b: add_x_sub21,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let eq_sub21_1 = self.try_emit(
                dag,
                Constraint::Eq { a: sub_2_1, b: c1 },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            let eq_s1_c = self.try_emit(
                dag,
                Constraint::Eq {
                    a: add_x_sub21,
                    b: add_x_1,
                },
                ProofRule::Congruence {
                    eq1: Some(refl_x),
                    eq2: Some(eq_sub21_1),
                    eq3: None,
                    feq: None,
                },
            )?;
            let eq_s1_ab = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_r12_1,
                    b: add_x_sub21,
                },
                ProofRule::EqTrans {
                    idx1: eq_s1_a,
                    idx2: eq_s1_b,
                },
            )?;
            let eq_s1_abc = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_r12_1,
                    b: add_x_1,
                },
                ProofRule::EqTrans {
                    idx1: eq_s1_ab,
                    idx2: eq_s1_c,
                },
            )?;
            let eq_subr12_inc = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_r12_1,
                    b: x_inc,
                },
                ProofRule::EqTrans {
                    idx1: eq_s1_abc,
                    idx2: eq_addx1_inc,
                },
            )?;
            let u_inc =
                self.step_down_ult_via_sub1(dag, base_i, r12, x_inc, u_r12, eq_subr12_inc)?;
            if stage == 2 {
                return Some(u_inc);
            }

            // Step 2: `Sub(Inc(X), 1) == Sub(Add(X, 1), 1) == X`
            let sub_inc_1 = dag.alu_val(Width::W64, AluOp::Sub, x_inc, c1);
            let sub_addx1_1 = dag.alu_val(Width::W64, AluOp::Sub, add_x_1, c1);
            let eq_inc_addx1 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: x_inc,
                    b: add_x_1,
                },
                ProofRule::EqSym { idx: eq_addx1_inc },
            )?;
            let eq_s2_a = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_inc_1,
                    b: sub_addx1_1,
                },
                ProofRule::Congruence {
                    eq1: Some(eq_inc_addx1),
                    eq2: Some(refl_c1),
                    eq3: None,
                    feq: None,
                },
            )?;
            let eq_s2_b = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_addx1_1,
                    b: x_base,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let eq_subinc_x = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_inc_1,
                    b: x_base,
                },
                ProofRule::EqTrans {
                    idx1: eq_s2_a,
                    idx2: eq_s2_b,
                },
            )?;
            let u_x =
                self.step_down_ult_via_sub1(dag, base_i, x_inc, x_base, u_inc, eq_subinc_x)?;
            if stage == 1 {
                return Some(u_x);
            }

            // Step 3: `Sub(X, 1) == Dec(X)`
            let sub_x_1 = dag.alu_val(Width::W64, AluOp::Sub, x_base, c1);
            let eq_subx_dec = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sub_x_1,
                    b: x_dec,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let u_dec =
                self.step_down_ult_via_sub1(dag, base_i, x_base, x_dec, u_x, eq_subx_dec)?;
            if stage == 0 {
                return Some(u_dec);
            }

            // Stage 3: `base_i < Dec(X)` ==> `base_i + 1 <= Dec(X)` ==> `(base_i + 1) + 3 <= Dec(X) + 3 == r12`
            let ne_a_r12 = self.find_ne_either(a, r12)?;
            let bp1 = dag.alu_val(Width::W64, AluOp::Add, base_i, c1);
            let ule_bp1_dec = self.try_emit(
                dag,
                Constraint::Ule { a: bp1, b: x_dec },
                ProofRule::SuccPredOrder {
                    p_idx: u_dec,
                    const_node: c1,
                },
            )?;
            // Prove `NoOverflowAdd(Dec(X), 3)` via `Dec(X) == Sub(X, 1) <= X` and `NoOverflowAdd(X, 3)`:
            let u_c1_x = self.try_prove_const_le_addr_base_index_disp(dag, c1, 1, x_base, 2)?;
            let u_subx_x = self.try_emit(
                dag,
                Constraint::Ule {
                    a: sub_x_1,
                    b: x_base,
                },
                ProofRule::AddSubOrder {
                    p1: u_c1_x,
                    p2: None,
                    p3: None,
                },
            )?;
            let u_dec_x = self.try_emit(
                dag,
                Constraint::Ule {
                    a: x_dec,
                    b: x_base,
                },
                ProofRule::SubstConstraint {
                    c_idx: u_subx_x,
                    eq_idx: eq_subx_dec,
                },
            )?;
            let no_x_3 = self.prove_no_overflow_add_depth(dag, x_base, c3, 2)?;
            let u_c3 = self.prove_ule_depth(dag, c3, c3, 0)?;
            let no_dec_3 = self.try_emit(
                dag,
                Constraint::NoOverflowAdd { a: x_dec, b: c3 },
                ProofRule::OverflowAndRegion {
                    p1: no_x_3,
                    p2: Some(u_dec_x),
                    p3: Some(u_c3),
                    p4: None,
                },
            )?;
            let bp1_p3 = dag.alu_val(Width::W64, AluOp::Add, bp1, c3);
            let dec_p3 = dag.alu_val(Width::W64, AluOp::Add, x_dec, c3);
            let ule_sum = self.try_emit(
                dag,
                Constraint::Ule {
                    a: bp1_p3,
                    b: dec_p3,
                },
                ProofRule::AddSubOrder {
                    p1: ule_bp1_dec,
                    p2: Some(u_c3),
                    p3: Some(no_dec_3),
                },
            )?;

            // Prove `Eq(Add(Add(base_i, 1), 3), a)`:
            let add_1_3 = dag.alu_val(Width::W64, AluOp::Add, c1, c3);
            let b_add13 = dag.alu_val(Width::W64, AluOp::Add, base_i, add_1_3);
            let add_b_4 = dag.alu_val(Width::W64, AluOp::Add, base_i, c4);
            let eq_l1 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: bp1_p3,
                    b: b_add13,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let eq_13_4 = self.try_emit(
                dag,
                Constraint::Eq { a: add_1_3, b: c4 },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            let refl_b = self.emit_eq_refl(dag, base_i);
            let eq_l2 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: b_add13,
                    b: add_b_4,
                },
                ProofRule::Congruence {
                    eq1: Some(refl_b),
                    eq2: Some(eq_13_4),
                    eq3: None,
                    feq: None,
                },
            )?;
            let eq_bp1p3_b4 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: bp1_p3,
                    b: add_b_4,
                },
                ProofRule::EqTrans {
                    idx1: eq_l1,
                    idx2: eq_l2,
                },
            )?;
            let eq_lhs = if add_b_4 == a {
                eq_bp1p3_b4
            } else {
                let eq_b4_a = self.prove_add_const_eq_addr_offset(dag, base_i, 4, a)?;
                self.try_emit(
                    dag,
                    Constraint::Eq { a: bp1_p3, b: a },
                    ProofRule::EqTrans {
                        idx1: eq_bp1p3_b4,
                        idx2: eq_b4_a,
                    },
                )?
            };

            // Prove `Eq(Add(Dec(X), 3), r12)`:
            // `Add(Dec(X), 1) == Add(Sub(X, 1), 1) == X`,
            // `Add(Dec(X), 3) == Add(Dec(X), Add(1, 2)) == Add(Add(Dec(X), 1), 2) == Add(X, 2) == r12`.
            let add_dec_1 = dag.alu_val(Width::W64, AluOp::Add, x_dec, c1);
            let add_subx1_1 = dag.alu_val(Width::W64, AluOp::Add, sub_x_1, c1);
            let eq_dec_subx = self.try_emit(
                dag,
                Constraint::Eq {
                    a: x_dec,
                    b: sub_x_1,
                },
                ProofRule::EqSym { idx: eq_subx_dec },
            )?;
            let eq_d1_a = self.try_emit(
                dag,
                Constraint::Eq {
                    a: add_dec_1,
                    b: add_subx1_1,
                },
                ProofRule::Congruence {
                    eq1: Some(eq_dec_subx),
                    eq2: Some(refl_c1),
                    eq3: None,
                    feq: None,
                },
            )?;
            let eq_d1_b = self.try_emit(
                dag,
                Constraint::Eq {
                    a: add_subx1_1,
                    b: x_base,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let eq_dec1_x = self.try_emit(
                dag,
                Constraint::Eq {
                    a: add_dec_1,
                    b: x_base,
                },
                ProofRule::EqTrans {
                    idx1: eq_d1_a,
                    idx2: eq_d1_b,
                },
            )?;
            let add_1_2 = dag.alu_val(Width::W64, AluOp::Add, c1, c2);
            let eq_12_3 = self.try_emit(
                dag,
                Constraint::Eq { a: add_1_2, b: c3 },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            let eq_3_12 = self.try_emit(
                dag,
                Constraint::Eq { a: c3, b: add_1_2 },
                ProofRule::EqSym { idx: eq_12_3 },
            )?;
            let dec_add12 = dag.alu_val(Width::W64, AluOp::Add, x_dec, add_1_2);
            let dec1_p2 = dag.alu_val(Width::W64, AluOp::Add, add_dec_1, c2);
            let refl_dec = self.emit_eq_refl(dag, x_dec);
            let refl_c2 = self.emit_eq_refl(dag, c2);
            let eq_r1 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: dec_p3,
                    b: dec_add12,
                },
                ProofRule::Congruence {
                    eq1: Some(refl_dec),
                    eq2: Some(eq_3_12),
                    eq3: None,
                    feq: None,
                },
            )?;
            let eq_r2_rev = self.try_emit(
                dag,
                Constraint::Eq {
                    a: dec1_p2,
                    b: dec_add12,
                },
                ProofRule::RingAddrId { aux_node: None },
            )?;
            let eq_r2 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: dec_add12,
                    b: dec1_p2,
                },
                ProofRule::EqSym { idx: eq_r2_rev },
            )?;
            let eq_r3 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: dec1_p2,
                    b: add_x_2,
                },
                ProofRule::Congruence {
                    eq1: Some(eq_dec1_x),
                    eq2: Some(refl_c2),
                    eq3: None,
                    feq: None,
                },
            )?;
            let eq_r12 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: dec_p3,
                    b: dec1_p2,
                },
                ProofRule::EqTrans {
                    idx1: eq_r1,
                    idx2: eq_r2,
                },
            )?;
            let eq_r123 = self.try_emit(
                dag,
                Constraint::Eq {
                    a: dec_p3,
                    b: add_x_2,
                },
                ProofRule::EqTrans {
                    idx1: eq_r12,
                    idx2: eq_r3,
                },
            )?;
            let eq_rhs = self.try_emit(
                dag,
                Constraint::Eq { a: dec_p3, b: r12 },
                ProofRule::EqTrans {
                    idx1: eq_r123,
                    idx2: eq_addx2_r12,
                },
            )?;

            let ule_a_decp3 = self.try_emit(
                dag,
                Constraint::Ule { a, b: dec_p3 },
                ProofRule::SubstConstraint {
                    c_idx: ule_sum,
                    eq_idx: eq_lhs,
                },
            )?;
            let ule_a_r12 = self.try_emit(
                dag,
                Constraint::Ule { a, b: r12 },
                ProofRule::SubstConstraint {
                    c_idx: ule_a_decp3,
                    eq_idx: eq_rhs,
                },
            )?;
            self.try_emit(
                dag,
                Constraint::Ult { a, b: r12 },
                ProofRule::OrderBasic {
                    p1: Some(ule_a_r12),
                    p2: Some(ne_a_r12),
                },
            )
        })();
        if res.is_none() {
            self.rollback_to(dag, s0, n0);
        }
        res
    }
}
