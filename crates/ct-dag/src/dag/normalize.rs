//! Canonical DAG node normalization with proof-step justification.

use super::{ProofCtx, SymDag, prof, width_mask};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{AbsBytePub, AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    pub fn normalize_node(&mut self, dag: &mut SymDag, node: u16) -> (u16, Option<u16>) {
        if matches!(dag.nodes.get(node as usize), Some(SymNode::Const(_))) {
            return (node, None);
        }
        let _g = prof::Guard::new(&prof::NORM_NS, &prof::NORM_CNT);
        let idx = node as usize;
        if let Some(&(g, canon, eq_opt)) = self.norm_cache.get(idx) {
            if g == self.norm_cache_gen {
                return (canon, eq_opt);
            }
        }
        if idx >= self.norm_cache.len() {
            self.norm_cache.resize(idx + 1, (0, 0, None));
        }
        // Insert identity sentinel first so any self-referential rewrite terminates cleanly.
        self.norm_cache[idx] = (self.norm_cache_gen, node, None);
        let res = self.normalize_node_uncached(dag, node);
        if idx < self.norm_cache.len() {
            self.norm_cache[idx] = (self.norm_cache_gen, res.0, res.1);
        }
        res
    }
    fn normalize_node_uncached(&mut self, dag: &mut SymDag, node: u16) -> (u16, Option<u16>) {
        if let Some(cv) = dag.eval_ground_u64(node) {
            let cn = dag.const_u64(cv);
            if cn == node {
                return (node, None);
            }
            if let Some(s) = self
                .try_emit_ring_or_const_eq(dag, node, cn)
                .or_else(|| self.prove_const_under_eq(dag, node, 4).map(|(_, s)| s))
            {
                return (cn, Some(s));
            }
        }

        let Some(def) = dag.nodes.get(node as usize).copied() else {
            return (node, None);
        };

        if matches!(def, SymNode::Var(_) | SymNode::ShiftVal { .. }) {
            if let Some(nbrs) = self.eq_adj.get(&node).cloned() {
                for (m, step, fwd) in nbrs {
                    if dag.const_of(m).is_some() {
                        if let Some(s) = if fwd {
                            Some(step)
                        } else {
                            self.emit_eq_sym(dag, step)
                        } {
                            return (m, Some(s));
                        }
                    }
                }
            }
        }

        let is_mul_or_mul_av = match def {
            SymNode::MulLo { .. } => true,
            SymNode::AddrVal {
                base: Some(bm),
                index: None,
                mask: u64::MAX,
                ..
            } => matches!(dag.nodes.get(bm as usize), Some(SymNode::MulLo { .. })),
            _ => false,
        };
        if is_mul_or_mul_av {
            if let Some(nbrs) = self.eq_adj.get(&node).cloned() {
                for (m, step, fwd) in nbrs {
                    if let Some(SymNode::AluVal {
                        bin_op: AluOp::And,
                        w: Width::W64,
                        b: mask_n,
                        cf_in: AbsFlagPub::Const(false),
                        ..
                    }) = dag.nodes.get(m as usize).copied()
                    {
                        if dag.const_of(mask_n).is_some() {
                            if let Some(s) = if fwd {
                                Some(step)
                            } else {
                                self.emit_eq_sym(dag, step)
                            } {
                                let (fin, eq_fin) = self.normalize_node(dag, m);
                                return (fin, self.chain_eq(dag, Some(s), eq_fin));
                            }
                        }
                    }
                }
            }
        }

        match def {
            SymNode::Const(_) => (node, None),
            SymNode::Var(_) => (node, None),

            SymNode::PackBytes {
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
            } => {
                let bytes = [b0, b1, b2, b3, b4, b5, b6, b7];
                if let AbsBytePub::SymByte {
                    node: src,
                    byte_idx: 0,
                } = bytes[0]
                {
                    for &(wb, mask) in &[(1usize, 0xffu64), (2, 0xffff), (4, 0xffff_ffff)] {
                        let mut matches_low = true;
                        for (i, item) in bytes.iter().enumerate().take(wb) {
                            if *item
                                != (AbsBytePub::SymByte {
                                    node: src,
                                    byte_idx: i as u8,
                                })
                            {
                                matches_low = false;
                                break;
                            }
                        }
                        for item in bytes.iter().skip(wb) {
                            if *item != AbsBytePub::Const(0) {
                                matches_low = false;
                                break;
                            }
                        }
                        if matches_low {
                            let mask_n = dag.const_u64(mask);
                            let and_n = dag.alu_val(Width::W64, AluOp::And, src, mask_n);
                            if let Some(s1) = self.try_emit(
                                dag,
                                Constraint::Eq { a: node, b: and_n },
                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                            ) {
                                let (canon, s2) = self.normalize_node(dag, and_n);
                                return (canon, self.chain_eq(dag, Some(s1), s2));
                            }
                        }
                    }
                }
                (node, None)
            }

            SymNode::AddrVal {
                base,
                index,
                scale,
                disp,
                mask,
            } => {
                let mut cur_node = node;
                let mut cur_eq: Option<u16> = None;

                let (nb, eq_b) = match base {
                    Some(b) => {
                        let (cb, eb) = self.normalize_node(dag, b);
                        (Some(cb), eb)
                    }
                    None => (None, None),
                };
                let (nix, eq_ix) = match index {
                    Some(ix) => {
                        let (cix, eix) = self.normalize_node(dag, ix);
                        (Some(cix), eix)
                    }
                    None => (None, None),
                };
                if eq_b.is_some() || eq_ix.is_some() {
                    let rebuilt = dag.addr_val(nb, nix, scale, disp, mask);
                    if rebuilt != cur_node {
                        let e1 = match (base, eq_b) {
                            (Some(b), None) => Some(self.emit_eq_refl(dag, b)),
                            (_, some_e) => some_e,
                        };
                        let e2 = match (index, eq_ix) {
                            (Some(ix), None) => Some(self.emit_eq_refl(dag, ix)),
                            (_, some_e) => some_e,
                        };
                        if let Some(step_cong) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: rebuilt,
                            },
                            ProofRule::Congruence {
                                eq1: e1,
                                eq2: e2,
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            cur_eq = self.chain_eq(dag, cur_eq, Some(step_cong));
                            cur_node = rebuilt;
                        }
                    }
                }

                if mask == u64::MAX {
                    if let Some(cv) = dag.eval_ground_u64(cur_node) {
                        let cn = dag.const_u64(cv);
                        if let Some(st) = self.try_emit_ring_or_const_eq(dag, cur_node, cn) {
                            return (cn, self.chain_eq(dag, cur_eq, Some(st)));
                        }
                    }

                    if let Some(SymNode::AddrVal {
                        base: cb,
                        index: cix,
                        scale: csc,
                        disp: cd,
                        mask: u64::MAX,
                    }) = dag.nodes.get(cur_node as usize).copied()
                    {
                        if let Some(ix_n) = cix {
                            if let Some(c_ix) = dag.const_of(ix_n) {
                                let flat = dag.addr_val(
                                    cb,
                                    None,
                                    1,
                                    cd.wrapping_add(c_ix.wrapping_mul(csc as u64)),
                                    u64::MAX,
                                );
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: flat,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    let chained = self.chain_eq(dag, cur_eq, Some(st));
                                    let (fin, eq_fin) = self.normalize_node(dag, flat);
                                    return (fin, self.chain_eq(dag, chained, eq_fin));
                                }
                            }
                            // Nested scale: `AddrVal(None, Some(AddrVal(None, Some(x), s2, 0, MAX)), s1, d, MAX) == AddrVal(None, Some(x), s1*s2, d, MAX)`.
                            if cb.is_none() {
                                if let Some(SymNode::AddrVal {
                                    base: None,
                                    index: Some(x_inner),
                                    scale: s2,
                                    disp: 0,
                                    mask: u64::MAX,
                                }) = dag.nodes.get(ix_n as usize).copied()
                                {
                                    let prod_sc = (csc as u16) * (s2 as u16);
                                    if matches!(prod_sc, 2 | 4 | 8) {
                                        let flat = dag.addr_val(
                                            None,
                                            Some(x_inner),
                                            prod_sc as u8,
                                            cd,
                                            u64::MAX,
                                        );
                                        if let Some(st) = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: cur_node,
                                                b: flat,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        ) {
                                            let chained = self.chain_eq(dag, cur_eq, Some(st));
                                            let (fin, eq_fin) = self.normalize_node(dag, flat);
                                            return (fin, self.chain_eq(dag, chained, eq_fin));
                                        }
                                    }
                                }
                                // Scale over `Add`: `AddrVal(None, Some(Add(a, b)), s, d, MAX) == Add(AddrVal(None, Some(a), s, 0, MAX), AddrVal(None, Some(b), s, d, MAX))`.
                                if csc > 1 {
                                    if let Some(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        a: xa,
                                        b: xb,
                                        cf_in: AbsFlagPub::Const(false),
                                    }) = dag.nodes.get(ix_n as usize).copied()
                                    {
                                        let pa = dag.addr_val(None, Some(xa), csc, 0, u64::MAX);
                                        let pb = dag.addr_val(None, Some(xb), csc, cd, u64::MAX);
                                        let sum = dag.alu_val(Width::W64, AluOp::Add, pa, pb);
                                        if let Some(st) = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: cur_node,
                                                b: sum,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        ) {
                                            let chained = self.chain_eq(dag, cur_eq, Some(st));
                                            let (fin, eq_fin) = self.normalize_node(dag, sum);
                                            return (fin, self.chain_eq(dag, chained, eq_fin));
                                        }
                                    }
                                }
                                // `(x >> k) * (1 << k) + cd == (x & !((1 << k) - 1)) + cd` when `csc == 1 << k`.
                                if matches!(csc, 2 | 4 | 8) {
                                    if let Some(SymNode::ShiftVal {
                                        sh_op: ShiftOp::Shr,
                                        w: Width::W64,
                                        a: x_shr,
                                        cnt,
                                    }) = dag.nodes.get(ix_n as usize).copied()
                                    {
                                        if let Some(ck) = dag.const_of(cnt) {
                                            if ck >= 1 && ck <= 3 && (csc as u64) == (1u64 << ck) {
                                                let sc_n = dag.const_u64(csc as u64);
                                                let base0 = if cd == 0 {
                                                    cur_node
                                                } else {
                                                    dag.addr_val(None, Some(ix_n), csc, 0, u64::MAX)
                                                };
                                                let mul_n =
                                                    dag.mul_lo(Width::W64, false, ix_n, sc_n);
                                                let mask_n =
                                                    dag.const_u64(!((1u64 << ck).wrapping_sub(1)));
                                                let and_n = dag.alu_val(
                                                    Width::W64,
                                                    AluOp::And,
                                                    x_shr,
                                                    mask_n,
                                                );
                                                if let Some(s1) = self.try_emit(
                                                    dag,
                                                    Constraint::Eq { a: base0, b: mul_n },
                                                    ProofRule::RingAddrId { aux_node: None },
                                                ) {
                                                    if let Some(s2) = self.try_emit(
                                                        dag,
                                                        Constraint::Eq { a: mul_n, b: and_n },
                                                        ProofRule::BitwiseShiftMul {
                                                            p1: None,
                                                            p2: None,
                                                        },
                                                    ) {
                                                        let eq_b0_and =
                                                            self.chain_eq(dag, Some(s1), Some(s2));
                                                        if cd == 0 {
                                                            let chained = self
                                                                .chain_eq(dag, cur_eq, eq_b0_and);
                                                            let (fin, eq_fin) =
                                                                self.normalize_node(dag, and_n);
                                                            return (
                                                                fin,
                                                                self.chain_eq(dag, chained, eq_fin),
                                                            );
                                                        } else if let Some(eq_b0_and) = eq_b0_and {
                                                            let wrap0 = dag.addr_offset(base0, cd);
                                                            let wrap_and =
                                                                dag.addr_offset(and_n, cd);
                                                            if let Some(s_wrap) = self.try_emit(
                                                                dag,
                                                                Constraint::Eq {
                                                                    a: wrap0,
                                                                    b: cur_node,
                                                                },
                                                                ProofRule::RingAddrId {
                                                                    aux_node: None,
                                                                },
                                                            ) {
                                                                if let Some(s_cur_wrap) =
                                                                    self.emit_eq_sym(dag, s_wrap)
                                                                {
                                                                    if let Some(s_cong) = self
                                                                        .try_emit(
                                                                            dag,
                                                                            Constraint::Eq {
                                                                                a: wrap0,
                                                                                b: wrap_and,
                                                                            },
                                                                            ProofRule::Congruence {
                                                                                eq1: Some(
                                                                                    eq_b0_and,
                                                                                ),
                                                                                eq2: None,
                                                                                eq3: None,
                                                                                feq: None,
                                                                            },
                                                                        )
                                                                    {
                                                                        let eq_cur_wa = self
                                                                            .chain_eq(
                                                                                dag,
                                                                                Some(s_cur_wrap),
                                                                                Some(s_cong),
                                                                            );
                                                                        let chained = self
                                                                            .chain_eq(
                                                                                dag, cur_eq,
                                                                                eq_cur_wa,
                                                                            );
                                                                        let (fin, eq_fin) = self
                                                                            .normalize_node(
                                                                                dag, wrap_and,
                                                                            );
                                                                        return (
                                                                            fin,
                                                                            self.chain_eq(
                                                                                dag, chained,
                                                                                eq_fin,
                                                                            ),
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

                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: Some(ix_n),
                            scale: 1,
                            disp: 0,
                            mask: u64::MAX,
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            let const_pair = if let Some(c_ix) = dag.const_of(ix_n) {
                                Some((b_n, ix_n, c_ix))
                            } else if let Some(c_b) = dag.const_of(b_n) {
                                Some((ix_n, b_n, c_b))
                            } else {
                                None
                            };
                            if let Some((var_part, const_part, c_val)) = const_pair {
                                let alu_add =
                                    dag.alu_val(Width::W64, AluOp::Add, var_part, const_part);
                                let disp_addr = dag.addr_offset(var_part, c_val);
                                if let Some(s_alu_cur) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: alu_add,
                                        b: cur_node,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    if let Some(s_cur_alu) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: cur_node,
                                            b: alu_add,
                                        },
                                        ProofRule::EqSym { idx: s_alu_cur },
                                    ) {
                                        if c_val == 0 {
                                            if let Some(s_alu_var) = self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: alu_add,
                                                    b: var_part,
                                                },
                                                ProofRule::RingAddrId { aux_node: None },
                                            ) {
                                                let s12 = self.chain_eq(
                                                    dag,
                                                    Some(s_cur_alu),
                                                    Some(s_alu_var),
                                                );
                                                cur_eq = self.chain_eq(dag, cur_eq, s12);
                                                cur_node = var_part;
                                            }
                                        } else if let Some(s_alu_disp) = self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: alu_add,
                                                b: disp_addr,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        ) {
                                            let s12 = self.chain_eq(
                                                dag,
                                                Some(s_cur_alu),
                                                Some(s_alu_disp),
                                            );
                                            cur_eq = self.chain_eq(dag, cur_eq, s12);
                                            cur_node = disp_addr;
                                        }
                                    }
                                }
                            }
                        }

                        if let Some(ix_n) = cix {
                            if let Some(SymNode::AddrVal {
                                base: Some(ix1),
                                index: None,
                                disp: c_ix,
                                mask: u64::MAX,
                                ..
                            }) = dag.nodes.get(ix_n as usize).copied()
                            {
                                let flat_ix = dag.addr_val(
                                    cb,
                                    Some(ix1),
                                    csc,
                                    cd.wrapping_add(c_ix.wrapping_mul(csc as u64)),
                                    u64::MAX,
                                );
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: flat_ix,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                                    cur_node = flat_ix;
                                }
                            }
                        }

                        // Flatten nested base inside `AddrVal(Some(AddrVal(Some(b0), None, _, d1)), Some(ix1), 1, cd)`
                        // into `AddrVal(Some(b0), Some(ix1), 1, cd + d1)` via swap + scaled-index flattening!
                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: Some(ix1),
                            scale: 1,
                            disp: cd2,
                            mask: u64::MAX,
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            if let Some(SymNode::AddrVal {
                                base: Some(b0),
                                index: None,
                                disp: d1,
                                mask: u64::MAX,
                                ..
                            }) = dag.nodes.get(b_n as usize).copied()
                            {
                                let swapped_src =
                                    dag.addr_val(Some(ix1), Some(b_n), 1, cd2, u64::MAX);
                                let flat_swapped = dag.addr_val(
                                    Some(ix1),
                                    Some(b0),
                                    1,
                                    cd2.wrapping_add(d1),
                                    u64::MAX,
                                );
                                let flat_dst = dag.addr_val(
                                    Some(b0),
                                    Some(ix1),
                                    1,
                                    cd2.wrapping_add(d1),
                                    u64::MAX,
                                );
                                if let Some(s1) =
                                    self.prove_addr_swap_base_index(dag, b_n, ix1, cd2)
                                {
                                    if let Some(s2) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: swapped_src,
                                            b: flat_swapped,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        if let Some(s3) = self.prove_addr_swap_base_index(
                                            dag,
                                            ix1,
                                            b0,
                                            cd2.wrapping_add(d1),
                                        ) {
                                            let s12 = self.chain_eq(dag, Some(s1), Some(s2));
                                            let s123 = self.chain_eq(dag, s12, Some(s3));
                                            cur_eq = self.chain_eq(dag, cur_eq, s123);
                                            cur_node = flat_dst;
                                        }
                                    }
                                }
                            } else if let Some(cb_val) = dag.const_of(b_n) {
                                let swapped_src =
                                    dag.addr_val(Some(ix1), Some(b_n), 1, cd2, u64::MAX);
                                let folded = dag.addr_val(
                                    Some(ix1),
                                    None,
                                    1,
                                    cd2.wrapping_add(cb_val),
                                    u64::MAX,
                                );
                                if let Some(s1) =
                                    self.prove_addr_swap_base_index(dag, b_n, ix1, cd2)
                                {
                                    if let Some(s2) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: swapped_src,
                                            b: folded,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        let s12 = self.chain_eq(dag, Some(s1), Some(s2));
                                        let chained = self.chain_eq(dag, cur_eq, s12);
                                        let (fin, eq_fin) = self.normalize_node(dag, folded);
                                        return (fin, self.chain_eq(dag, chained, eq_fin));
                                    }
                                }
                            }
                        }

                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: None,
                            disp: cd2,
                            mask: u64::MAX,
                            ..
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            if let Some(SymNode::AddrVal {
                                base: b0,
                                index: ix0,
                                scale: sc0,
                                disp: d1,
                                mask: u64::MAX,
                            }) = dag.nodes.get(b_n as usize).copied()
                            {
                                let flat_b =
                                    dag.addr_val(b0, ix0, sc0, d1.wrapping_add(cd2), u64::MAX);
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: flat_b,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                                    cur_node = flat_b;
                                }
                            }
                        }

                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: Some(ix_n),
                            scale: csc,
                            disp: cd2,
                            mask: u64::MAX,
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            if let Some((flat_b, st)) = self.try_flatten_base_disp_with_index(
                                dag, cur_node, b_n, ix_n, csc, cd2,
                            ) {
                                cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                                cur_node = flat_b;
                            }
                        }

                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: Some(ix_n),
                            scale: csc,
                            disp: cd2,
                            mask: u64::MAX,
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            if let Some(SymNode::AddrVal {
                                base: Some(ix1),
                                index: None,
                                disp: c_ix,
                                mask: u64::MAX,
                                ..
                            }) = dag.nodes.get(ix_n as usize).copied()
                            {
                                let new_disp = cd2.wrapping_add(c_ix.wrapping_mul(csc as u64));
                                let flat_ix =
                                    dag.addr_val(Some(b_n), Some(ix1), csc, new_disp, u64::MAX);
                                if flat_ix != cur_node {
                                    if let Some(st) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: cur_node,
                                            b: flat_ix,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                                        cur_node = flat_ix;
                                    }
                                }
                            }
                        }

                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: Some(ix_n),
                            scale: csc,
                            disp: 0,
                            mask: u64::MAX,
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            if b_n == ix_n {
                                let k1_n = dag.const_u64((csc as u64).wrapping_add(1));
                                let mul_n = dag.mul_lo(Width::W64, false, b_n, k1_n);
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: mul_n,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    let chained = self.chain_eq(dag, cur_eq, Some(st));
                                    let (fin, eq_fin) = self.normalize_node(dag, mul_n);
                                    return (fin, self.chain_eq(dag, chained, eq_fin));
                                }
                            }
                        }

                        if let Some((next_n, step)) = self.try_rewrite_mullo_addr_eq(dag, cur_node)
                        {
                            let chained = self.chain_eq(dag, cur_eq, Some(step));
                            let (fin, eq_fin) = self.normalize_node(dag, next_n);
                            return (fin, self.chain_eq(dag, chained, eq_fin));
                        }

                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: Some(ix_n),
                            scale: csc,
                            disp: cd2,
                            mask: u64::MAX,
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            let is_sub_cancel_pair = cd2 == 0
                                && csc == 1
                                && matches!(
                                    (
                                        dag.nodes.get(b_n as usize).copied(),
                                        dag.nodes.get(ix_n as usize).copied(),
                                    ),
                                    (
                                        Some(SymNode::AluVal {
                                            bin_op: AluOp::Sub,
                                            w: Width::W64,
                                            a: x1,
                                            b: y1,
                                            cf_in: AbsFlagPub::Const(false),
                                        }),
                                        Some(SymNode::AluVal {
                                            bin_op: AluOp::Sub,
                                            w: Width::W64,
                                            a: x2,
                                            b: y2,
                                            cf_in: AbsFlagPub::Const(false),
                                        }),
                                    ) if x1 == y2 || y1 == x2
                                );
                            if csc == 1
                                && (is_sub_cancel_pair
                                    || matches!(
                                        dag.nodes.get(b_n as usize).copied(),
                                        Some(SymNode::AluVal {
                                            bin_op: AluOp::Add,
                                            w: Width::W64,
                                            cf_in: AbsFlagPub::Const(false),
                                            ..
                                        }) | Some(SymNode::AddrVal {
                                            base: Some(_),
                                            index: Some(_),
                                            scale: 1,
                                            disp: 0,
                                            mask: u64::MAX,
                                        })
                                    ))
                            {
                                if cd2 == 0 {
                                    let alu_add = dag.alu_val(Width::W64, AluOp::Add, b_n, ix_n);
                                    if let Some(s_alu_cur) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: alu_add,
                                            b: cur_node,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        if let Some(s_cur_alu) = self.emit_eq_sym(dag, s_alu_cur) {
                                            let chained =
                                                self.chain_eq(dag, cur_eq, Some(s_cur_alu));
                                            let (fin, eq_fin) = self.normalize_node(dag, alu_add);
                                            return (fin, self.chain_eq(dag, chained, eq_fin));
                                        }
                                    }
                                } else {
                                    let av0 = dag.addr_val(Some(b_n), Some(ix_n), 1, 0, u64::MAX);
                                    let av_disp = dag.addr_offset(av0, cd2);
                                    let alu_add = dag.alu_val(Width::W64, AluOp::Add, b_n, ix_n);
                                    let alu_disp = dag.addr_offset(alu_add, cd2);
                                    if let (Some(s_flat), Some(s_alu_av0)) = (
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: av_disp,
                                                b: cur_node,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        ),
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq { a: alu_add, b: av0 },
                                            ProofRule::RingAddrId { aux_node: None },
                                        ),
                                    ) {
                                        if let (Some(s_cur_avd), Some(s_av0_alu)) = (
                                            self.emit_eq_sym(dag, s_flat),
                                            self.emit_eq_sym(dag, s_alu_av0),
                                        ) {
                                            if let Some(s_cong) = self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: av_disp,
                                                    b: alu_disp,
                                                },
                                                ProofRule::Congruence {
                                                    eq1: Some(s_av0_alu),
                                                    eq2: None,
                                                    eq3: None,
                                                    feq: None,
                                                },
                                            ) {
                                                let s_step = self.chain_eq(
                                                    dag,
                                                    Some(s_cur_avd),
                                                    Some(s_cong),
                                                );
                                                let chained = self.chain_eq(dag, cur_eq, s_step);
                                                let (fin, eq_fin) =
                                                    self.normalize_node(dag, alu_disp);
                                                return (fin, self.chain_eq(dag, chained, eq_fin));
                                            }
                                        }
                                    }
                                }
                            }
                        }

                        // `AddrVal(Some(b_n), Some(Neg(y)), 1, disp)` (`0 < disp < 2^48`):
                        // fold `disp` onto `Neg(y)` via `AddrVal(b_n, AddrVal(Neg(y), disp), 1, 0)`
                        // so `AddrVal(Neg(y), disp)` normalizes to `Sub(Const(disp), y)`
                        // (e.g. `decode_der_integer_32 @ 0x1400458b9`: `0x48(%rsp, -val_len, 1)`).
                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: Some(ix_n),
                            scale: 1,
                            disp: cd_neg,
                            mask: u64::MAX,
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            if cd_neg > 0 && cd_neg < (1u64 << 48) {
                                let pair_opt = match (
                                    dag.nodes.get(b_n as usize).copied(),
                                    dag.nodes.get(ix_n as usize).copied(),
                                ) {
                                    (
                                        _,
                                        Some(SymNode::UnaryVal {
                                            un_op: UnaryOp::Neg,
                                            w: Width::W64,
                                            ..
                                        }),
                                    ) => Some((b_n, ix_n, false)),
                                    (
                                        Some(SymNode::UnaryVal {
                                            un_op: UnaryOp::Neg,
                                            w: Width::W64,
                                            ..
                                        }),
                                        _,
                                    ) => Some((ix_n, b_n, true)),
                                    _ => None,
                                };
                                if let Some((keep_b, neg_n, swap)) = pair_opt {
                                    let neg_d = dag.addr_offset(neg_n, cd_neg);
                                    let mid =
                                        dag.addr_val(Some(keep_b), Some(neg_d), 1, 0, u64::MAX);
                                    let eq_mid_cur = if !swap {
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq {
                                                a: mid,
                                                b: cur_node,
                                            },
                                            ProofRule::RingAddrId { aux_node: None },
                                        )
                                    } else {
                                        let swapped = dag.addr_val(
                                            Some(keep_b),
                                            Some(neg_n),
                                            1,
                                            cd_neg,
                                            u64::MAX,
                                        );
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq { a: mid, b: swapped },
                                            ProofRule::RingAddrId { aux_node: None },
                                        )
                                        .and_then(|s1| {
                                            let s2 = self.try_emit(
                                                dag,
                                                Constraint::Eq {
                                                    a: swapped,
                                                    b: cur_node,
                                                },
                                                ProofRule::RingAddrId { aux_node: None },
                                            )?;
                                            self.chain_eq(dag, Some(s1), Some(s2))
                                        })
                                    };
                                    if let Some(s_mid_cur) = eq_mid_cur {
                                        if let Some(s_cur_mid) = self.emit_eq_sym(dag, s_mid_cur) {
                                            let chained =
                                                self.chain_eq(dag, cur_eq, Some(s_cur_mid));
                                            let (fin, eq_fin) = self.normalize_node(dag, mid);
                                            return (fin, self.chain_eq(dag, chained, eq_fin));
                                        }
                                    }
                                }
                            }
                        }

                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: None,
                            disp: cd_add,
                            mask: u64::MAX,
                            ..
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            if cd_add != 0 {
                                let fold_to_add = matches!(
                                    dag.nodes.get(b_n as usize).copied(),
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        cf_in: AbsFlagPub::Const(false),
                                        ..
                                    }) | Some(SymNode::UnaryVal {
                                        un_op: UnaryOp::Neg,
                                        w: Width::W64,
                                        ..
                                    })
                                );
                                if fold_to_add {
                                    let cd_n = dag.const_u64(cd_add);
                                    let alu_add = dag.alu_val(Width::W64, AluOp::Add, b_n, cd_n);
                                    if let Some(s_alu_cur) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: alu_add,
                                            b: cur_node,
                                        },
                                        ProofRule::RingAddrId { aux_node: None },
                                    ) {
                                        if let Some(s_cur_alu) = self.emit_eq_sym(dag, s_alu_cur) {
                                            let chained =
                                                self.chain_eq(dag, cur_eq, Some(s_cur_alu));
                                            let (fin, eq_fin) = self.normalize_node(dag, alu_add);
                                            return (fin, self.chain_eq(dag, chained, eq_fin));
                                        }
                                    }
                                }
                            }
                        }

                        if let Some(SymNode::AddrVal {
                            base: Some(b_n),
                            index: None,
                            disp: 0,
                            mask: u64::MAX,
                            ..
                        }) = dag.nodes.get(cur_node as usize).copied()
                        {
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: cur_node,
                                    b: b_n,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                                cur_node = b_n;
                            }
                        }
                    }
                }
                (cur_node, cur_eq)
            }

            SymNode::AluVal {
                bin_op,
                w,
                a,
                b,
                cf_in,
            } => self.normalize_alu_val(dag, node, bin_op, w, a, b, cf_in),

            SymNode::UnaryVal { un_op, w, a } => {
                let mut cur_node = node;
                let mut cur_eq: Option<u16> = None;
                let (ca, eq_a) = self.normalize_node(dag, a);
                if let Some(e1) = eq_a {
                    let rebuilt = dag.unary_val(w, un_op, ca);
                    if rebuilt != cur_node {
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: rebuilt,
                            },
                            ProofRule::Congruence {
                                eq1: Some(e1),
                                eq2: None,
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                            cur_node = rebuilt;
                        }
                    }
                }
                if let Some(cv) = dag.eval_ground_u64(cur_node) {
                    let cn = dag.const_u64(cv);
                    if let Some(st) = self.try_emit(
                        dag,
                        Constraint::Eq { a: cur_node, b: cn },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) {
                        return (cn, self.chain_eq(dag, cur_eq, Some(st)));
                    }
                }
                if w == Width::W64 {
                    match un_op {
                        UnaryOp::Inc => {
                            let const_1 = dag.const_u64(1);
                            let add_1 = dag.alu_val(Width::W64, AluOp::Add, ca, const_1);
                            if let Some(s_rev) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: add_1,
                                    b: cur_node,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                if let Some(st) = self.emit_eq_sym(dag, s_rev) {
                                    let chained = self.chain_eq(dag, cur_eq, Some(st));
                                    let (fin, eq_fin) = self.normalize_node(dag, add_1);
                                    return (fin, self.chain_eq(dag, chained, eq_fin));
                                }
                            }
                        }
                        UnaryOp::Dec => {
                            if let Some(SymNode::UnaryVal {
                                un_op: UnaryOp::Neg,
                                w: Width::W64,
                                a: k,
                            }) = dag.nodes.get(ca as usize).copied()
                            {
                                let const_1 = dag.const_u64(1);
                                let k_plus_1 = dag.addr_offset(k, 1);
                                let neg_kp1 = dag.unary_val(Width::W64, UnaryOp::Neg, k_plus_1);
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: cur_node,
                                        b: neg_kp1,
                                    },
                                    ProofRule::RingAddrId {
                                        aux_node: Some(const_1),
                                    },
                                ) {
                                    let chained = self.chain_eq(dag, cur_eq, Some(st));
                                    let (fin, eq_fin) = self.normalize_node(dag, neg_kp1);
                                    return (fin, self.chain_eq(dag, chained, eq_fin));
                                }
                            }
                            let const_1 = dag.const_u64(1);
                            let sub_1 = dag.alu_val(Width::W64, AluOp::Sub, ca, const_1);
                            if let Some(s_rev) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: sub_1,
                                    b: cur_node,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                if let Some(st) = self.emit_eq_sym(dag, s_rev) {
                                    let chained = self.chain_eq(dag, cur_eq, Some(st));
                                    let (fin, eq_fin) = self.normalize_node(dag, sub_1);
                                    return (fin, self.chain_eq(dag, chained, eq_fin));
                                }
                            }
                        }
                        UnaryOp::Not => {
                            let neg_ca = dag.unary_val(Width::W64, UnaryOp::Neg, ca);
                            let neg_m1 = dag.addr_offset(neg_ca, u64::MAX);
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: cur_node,
                                    b: neg_m1,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            ) {
                                let chained = self.chain_eq(dag, cur_eq, Some(st));
                                let (fin, eq_fin) = self.normalize_node(dag, neg_m1);
                                return (fin, self.chain_eq(dag, chained, eq_fin));
                            }
                        }
                        UnaryOp::Neg => {
                            if dag.const_of(ca) == Some(0) {
                                let c0 = dag.const_u64(0);
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: cur_node, b: c0 },
                                    ProofRule::RingAddrId { aux_node: None },
                                ) {
                                    return (c0, self.chain_eq(dag, cur_eq, Some(st)));
                                }
                            }
                        }
                    }
                }
                (cur_node, cur_eq)
            }

            SymNode::ShiftVal { sh_op, w, a, cnt } => {
                let mut cur_node = node;
                let mut cur_eq: Option<u16> = None;
                let (ca, eq_a) = self.normalize_node(dag, a);
                let (cc, eq_c) = self.normalize_node(dag, cnt);
                if eq_a.is_some() || eq_c.is_some() {
                    let rebuilt = dag.shift_val(w, sh_op, ca, cc);
                    if rebuilt != cur_node {
                        let e1 = eq_a.unwrap_or_else(|| self.emit_eq_refl(dag, a));
                        let e2 = eq_c.unwrap_or_else(|| self.emit_eq_refl(dag, cnt));
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: rebuilt,
                            },
                            ProofRule::Congruence {
                                eq1: Some(e1),
                                eq2: Some(e2),
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                            cur_node = rebuilt;
                        }
                    }
                }
                if let Some(cv) = dag.eval_ground_u64(cur_node) {
                    let cn = dag.const_u64(cv);
                    if let Some(st) = self.try_emit(
                        dag,
                        Constraint::Eq { a: cur_node, b: cn },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) {
                        return (cn, self.chain_eq(dag, cur_eq, Some(st)));
                    }
                }
                if w == Width::W64 && sh_op == ShiftOp::Shl {
                    if let Some(k) = dag.const_of(cc) {
                        if k > 0 && k < 64 {
                            if let Some(SymNode::ShiftVal {
                                sh_op: ShiftOp::Shr,
                                w: Width::W64,
                                a: x,
                                cnt: c_inner,
                            }) = dag.nodes.get(ca as usize).copied()
                            {
                                if dag.const_of(c_inner) == Some(k) {
                                    let align_mask = dag.const_u64(!((1u64 << k) - 1));
                                    let and_n = dag.alu_val(Width::W64, AluOp::And, x, align_mask);
                                    if let Some(st) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: cur_node,
                                            b: and_n,
                                        },
                                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                    ) {
                                        let chained = self.chain_eq(dag, cur_eq, Some(st));
                                        let (fin, eq_fin) = self.normalize_node(dag, and_n);
                                        return (fin, self.chain_eq(dag, chained, eq_fin));
                                    }
                                }
                            }
                        }
                    }
                }
                if w == Width::W64 && sh_op == ShiftOp::Shr {
                    if dag.const_of(cc) == Some(1) {
                        if let Some(SymNode::MulHi {
                            signed: false,
                            w: Width::W64,
                            a: ma,
                            b: mb,
                        }) = dag.nodes.get(ca as usize).copied()
                        {
                            let m64 = 0xaaaa_aaaa_aaaa_aaabu64;
                            let x_opt = if dag.const_of(mb) == Some(m64) {
                                Some(ma)
                            } else if dag.const_of(ma) == Some(m64) {
                                Some(mb)
                            } else {
                                None
                            };
                            if let Some(x) = x_opt {
                                let z_n = dag.const_u64(0);
                                let d3_n = dag.const_u64(3);
                                let dq = dag.div_quot(false, Width::W64, x, z_n, d3_n);
                                if let Some(st) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: cur_node, b: dq },
                                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                ) {
                                    return (dq, self.chain_eq(dag, cur_eq, Some(st)));
                                }
                            }
                        }
                    } else if dag.const_of(cc) == Some(33) {
                        if let Some(SymNode::MulLo {
                            w: Width::W64,
                            a: ma,
                            b: mb,
                            ..
                        }) = dag.nodes.get(ca as usize).copied()
                        {
                            let m32 = 0xaaaa_aaabu64;
                            let x_opt = if dag.const_of(mb) == Some(m32) {
                                Some(ma)
                            } else if dag.const_of(ma) == Some(m32) {
                                Some(mb)
                            } else {
                                None
                            };
                            if let Some(x) = x_opt {
                                let u32_max = dag.const_u64(0xffff_ffffu64);
                                if let Some(u_step) = self.prove_ule_depth(dag, x, u32_max, 2) {
                                    let z_n = dag.const_u64(0);
                                    let d3_n = dag.const_u64(3);
                                    let dq = dag.div_quot(false, Width::W64, x, z_n, d3_n);
                                    if let Some(st) = self.try_emit(
                                        dag,
                                        Constraint::Eq { a: cur_node, b: dq },
                                        ProofRule::BitwiseShiftMul {
                                            p1: Some(u_step),
                                            p2: None,
                                        },
                                    ) {
                                        return (dq, self.chain_eq(dag, cur_eq, Some(st)));
                                    }
                                }
                            }
                        }
                    }
                }
                (cur_node, cur_eq)
            }

            SymNode::MulHi {
                signed,
                w: Width::W64,
                a,
                b,
            } => {
                let mut cur_node = node;
                let mut cur_eq: Option<u16> = None;
                let (ca, eq_a) = self.normalize_node(dag, a);
                let (cb, eq_b) = self.normalize_node(dag, b);
                if eq_a.is_some() || eq_b.is_some() {
                    let rebuilt = dag.mul_hi(Width::W64, signed, ca, cb);
                    if rebuilt != cur_node {
                        let e1 = eq_a.unwrap_or_else(|| self.emit_eq_refl(dag, a));
                        let e2 = eq_b.unwrap_or_else(|| self.emit_eq_refl(dag, b));
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: rebuilt,
                            },
                            ProofRule::Congruence {
                                eq1: Some(e1),
                                eq2: Some(e2),
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                            cur_node = rebuilt;
                        }
                    }
                }
                (cur_node, cur_eq)
            }

            SymNode::MulLo {
                signed,
                w: Width::W64,
                a,
                b,
            } => {
                let mut cur_node = node;
                let mut cur_eq: Option<u16> = None;
                let (ca, eq_a) = self.normalize_node(dag, a);
                let (cb, eq_b) = self.normalize_node(dag, b);
                if eq_a.is_some() || eq_b.is_some() {
                    let rebuilt = dag.mul_lo(Width::W64, signed, ca, cb);
                    if rebuilt != cur_node {
                        let e1 = eq_a.unwrap_or_else(|| self.emit_eq_refl(dag, a));
                        let e2 = eq_b.unwrap_or_else(|| self.emit_eq_refl(dag, b));
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: rebuilt,
                            },
                            ProofRule::Congruence {
                                eq1: Some(e1),
                                eq2: Some(e2),
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                            cur_node = rebuilt;
                        }
                    }
                }
                if let (Some(va), Some(vb)) = (dag.const_of(ca), dag.const_of(cb)) {
                    let cn = dag.const_u64(va.wrapping_mul(vb));
                    if let Some(st) = self.try_emit(
                        dag,
                        Constraint::Eq { a: cur_node, b: cn },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) {
                        return (cn, self.chain_eq(dag, cur_eq, Some(st)));
                    }
                }
                // `(x >> sh) * (1 << sh) == x & !((1 << sh) - 1)` (`BitwiseShiftMul`).
                if let (
                    Some(SymNode::ShiftVal {
                        sh_op: ShiftOp::Shr,
                        w: Width::W64,
                        a: sx,
                        cnt: scnt,
                    }),
                    Some(k),
                ) = (dag.nodes.get(ca as usize).copied(), dag.const_of(cb))
                {
                    if k > 1
                        && k.is_power_of_two()
                        && dag.const_of(scnt) == Some(k.trailing_zeros() as u64)
                    {
                        let align_mask = dag.const_u64(!(k - 1));
                        let and_n = dag.alu_val(Width::W64, AluOp::And, sx, align_mask);
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: and_n,
                            },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        ) {
                            let chained = self.chain_eq(dag, cur_eq, Some(st));
                            let (fin, eq_fin) = self.normalize_node(dag, and_n);
                            return (fin, self.chain_eq(dag, chained, eq_fin));
                        }
                    }
                }
                // `MulDistribConst`: `(x + dq) * k == x * k + dq * k` (also `(x - c) * k`).
                if let Some(k) = dag.const_of(cb) {
                    let inner = match dag.nodes.get(ca as usize).copied() {
                        Some(SymNode::AddrVal {
                            base: Some(x),
                            index: None,
                            disp: dq,
                            mask: u64::MAX,
                            ..
                        }) if dq != 0 => Some((x, dq)),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            w: Width::W64,
                            a: x,
                            b: cn,
                            cf_in: AbsFlagPub::Const(false),
                        }) => dag
                            .const_of(cn)
                            .filter(|&c| c != 0)
                            .map(|c| (x, 0u64.wrapping_sub(c))),
                        _ => None,
                    };
                    if let Some((x, dq)) = inner {
                        let mx = dag.mul_lo(Width::W64, signed, x, cb);
                        let dist = dag.addr_offset(mx, dq.wrapping_mul(k));
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: dist,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        ) {
                            let chained = self.chain_eq(dag, cur_eq, Some(st));
                            let (fin, eq_fin) = self.normalize_node(dag, dist);
                            return (fin, self.chain_eq(dag, chained, eq_fin));
                        }
                    }
                }
                if !signed {
                    if let Some(mul_c) = dag.const_of(cb) {
                        if mul_c.is_power_of_two() && mul_c > 1 {
                            let k = mul_c.trailing_zeros() as u64;
                            if let Some(SymNode::ShiftVal {
                                sh_op: ShiftOp::Shr,
                                w: Width::W64,
                                a: x,
                                cnt: c_inner,
                            }) = dag.nodes.get(ca as usize).copied()
                            {
                                if dag.const_of(c_inner) == Some(k) {
                                    let align_mask = dag.const_u64(!(mul_c - 1));
                                    let and_n = dag.alu_val(Width::W64, AluOp::And, x, align_mask);
                                    if let Some(st) = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: cur_node,
                                            b: and_n,
                                        },
                                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                    ) {
                                        let chained = self.chain_eq(dag, cur_eq, Some(st));
                                        let (fin, eq_fin) = self.normalize_node(dag, and_n);
                                        return (fin, self.chain_eq(dag, chained, eq_fin));
                                    }
                                }
                            }
                        }
                    }
                }
                (cur_node, cur_eq)
            }

            SymNode::SignExt { src_w, dst_w, a } => {
                let mut cur_node = node;
                let mut cur_eq: Option<u16> = None;
                let (ca, eq_a) = self.normalize_node(dag, a);
                if let Some(e1) = eq_a {
                    let rebuilt = dag.sign_ext(src_w, dst_w, ca);
                    if rebuilt != cur_node {
                        if let Some(st) = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: cur_node,
                                b: rebuilt,
                            },
                            ProofRule::Congruence {
                                eq1: Some(e1),
                                eq2: None,
                                eq3: None,
                                feq: None,
                            },
                        ) {
                            cur_eq = self.chain_eq(dag, cur_eq, Some(st));
                            cur_node = rebuilt;
                        }
                    }
                }
                if let Some(cv) = dag.eval_ground_u64(cur_node) {
                    let cn = dag.const_u64(cv);
                    if let Some(st) = self.try_emit(
                        dag,
                        Constraint::Eq { a: cur_node, b: cn },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) {
                        return (cn, self.chain_eq(dag, cur_eq, Some(st)));
                    }
                }
                (cur_node, cur_eq)
            }

            SymNode::Ite { cond, t_val, f_val } => {
                if let AbsFlagPub::Sym(fn_id) = cond {
                    for b in [true, false] {
                        if let Some(feq) = self.find_step(&Constraint::FlagEq {
                            flag_node: fn_id,
                            val: b,
                        }) {
                            let arm = if b { t_val } else { f_val };
                            if let Some(st) = self.try_emit(
                                dag,
                                Constraint::Eq { a: node, b: arm },
                                ProofRule::BitwiseShiftMul {
                                    p1: Some(feq),
                                    p2: None,
                                },
                            ) {
                                let (fin, eq_fin) = self.normalize_node(dag, arm);
                                return (fin, self.chain_eq(dag, Some(st), eq_fin));
                            }
                        }
                    }
                }
                (node, None)
            }

            _ => (node, None),
        }
    }
    pub(super) fn prove_ule_for_norm(
        &mut self,
        dag: &mut SymDag,
        x: u16,
        mask_n: u16,
    ) -> Option<u16> {
        let target = Constraint::Ule { a: x, b: mask_n };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        let mask_val = dag.const_of(mask_n)?;
        let narrow_mask_ok = match dag.nodes.get(x as usize).copied() {
            Some(
                SymNode::AluVal { w, .. }
                | SymNode::UnaryVal { w, .. }
                | SymNode::ShiftVal { w, .. }
                | SymNode::SignExt { dst_w: w, .. }
                | SymNode::BitSetVal { w, .. }
                | SymNode::LoadPub { w, .. },
            ) => w != Width::W64 && width_mask(w) <= mask_val,
            Some(SymNode::SetccVal { .. }) => 1 <= mask_val,
            _ => false,
        };
        if narrow_mask_ok {
            if let Some(s) = self.try_emit(
                dag,
                target,
                ProofRule::BitwiseShiftMul { p1: None, p2: None },
            ) {
                return Some(s);
            }
        }
        if let Some(SymNode::AluVal {
            bin_op: AluOp::And,
            w: w_and,
            a: xa,
            b: xb,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(x as usize).copied()
        {
            if w_and == Width::W64 && dag.const_of(xb) == Some(0xffff_ffffu64) {
                if let Some(SymNode::Ite { t_val, f_val, .. }) = dag.nodes.get(xa as usize).copied()
                {
                    for cand in [t_val, f_val] {
                        if dag.const_of(cand).is_some_and(|c| c <= mask_val) {
                            if let Some(s1) = self.try_emit(
                                dag,
                                Constraint::Ule { a: x, b: cand },
                                ProofRule::BitwiseShiftMul { p1: None, p2: None },
                            ) {
                                if cand == mask_n {
                                    return Some(s1);
                                }
                                if let Some(s2) = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: cand, b: mask_n },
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
                                            p1: Some(s1),
                                            p2: Some(s2),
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
            for cand_m in [xb, xa] {
                if let Some(cm) = dag.const_of(cand_m) {
                    if cm <= mask_val {
                        if let Some(s1) = self.try_emit(
                            dag,
                            Constraint::Ule { a: x, b: cand_m },
                            ProofRule::BitwiseShiftMul { p1: None, p2: None },
                        ) {
                            if cand_m == mask_n {
                                return Some(s1);
                            }
                            if let Some(s2) = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: cand_m,
                                    b: mask_n,
                                },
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
                                        p1: Some(s1),
                                        p2: Some(s2),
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
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: xa,
            b: xb,
            cf_in: AbsFlagPub::Const(false),
        }) = dag.nodes.get(x as usize).copied()
        {
            if let Some(u_xb_xa) = self.find_step(&Constraint::Ule { a: xb, b: xa }) {
                if let Some(u_x_xa) = self.try_emit(
                    dag,
                    Constraint::Ule { a: x, b: xa },
                    ProofRule::AddSubOrder {
                        p1: u_xb_xa,
                        p2: None,
                        p3: None,
                    },
                ) {
                    if let Some(u_xa_m) = self.prove_ule_for_norm(dag, xa, mask_n) {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u_x_xa),
                                p2: Some(u_xa_m),
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
        }
        let ule_x_cands: Vec<u16> = self.ule_by_lhs.get(&x).cloned().unwrap_or_default();
        for idx in ule_x_cands {
            if let Constraint::Ule { a, b: mid } = self.steps[idx as usize].out {
                if a == x {
                    if let Some(cmid) = dag.const_of(mid) {
                        if cmid <= mask_val {
                            let s_mid_mask = self.try_emit(
                                dag,
                                Constraint::Ule { a: mid, b: mask_n },
                                ProofRule::EvalConst {
                                    eq1: None,
                                    eq2: None,
                                    eq3: None,
                                },
                            )?;
                            return self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(idx),
                                    p2: Some(s_mid_mask),
                                },
                            );
                        }
                    }
                }
            }
        }
        let ult_x_cands: Vec<u16> = self.ult_by_lhs.get(&x).cloned().unwrap_or_default();
        for idx in ult_x_cands {
            if let Constraint::Ult { a, b: uy } = self.steps[idx as usize].out {
                if a == x {
                    let const_1 = dag.const_u64(1);
                    if let Some(cuy) = dag.const_of(uy) {
                        if cuy >= 1 && cuy - 1 <= mask_val {
                            let sub_pred = dag.alu_val(Width::W64, AluOp::Sub, uy, const_1);
                            let s_sub = self.try_emit(
                                dag,
                                Constraint::Ule { a: x, b: sub_pred },
                                ProofRule::SuccPredOrder {
                                    p_idx: idx,
                                    const_node: const_1,
                                },
                            )?;
                            let pred_n = dag.const_u64(cuy - 1);
                            let eq_sub = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: sub_pred,
                                    b: pred_n,
                                },
                                ProofRule::EvalConst {
                                    eq1: None,
                                    eq2: None,
                                    eq3: None,
                                },
                            )?;
                            let s_pred = self.try_emit(
                                dag,
                                Constraint::Ule { a: x, b: pred_n },
                                ProofRule::SubstConstraint {
                                    c_idx: s_sub,
                                    eq_idx: eq_sub,
                                },
                            )?;
                            if pred_n == mask_n {
                                return Some(s_pred);
                            }
                            let s_le = self.try_emit(
                                dag,
                                Constraint::Ule {
                                    a: pred_n,
                                    b: mask_n,
                                },
                                ProofRule::EvalConst {
                                    eq1: None,
                                    eq2: None,
                                    eq3: None,
                                },
                            )?;
                            return self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(s_pred),
                                    p2: Some(s_le),
                                },
                            );
                        }
                    } else if let Some(SymNode::AluVal {
                        bin_op: AluOp::And,
                        a: uya,
                        b: uyb,
                        cf_in: AbsFlagPub::Const(false),
                        ..
                    }) = dag.nodes.get(uy as usize).copied()
                    {
                        for cand_m in [uyb, uya] {
                            if let Some(cm) = dag.const_of(cand_m) {
                                if cm >= 1 && cm - 1 <= mask_val {
                                    let s_uy_max = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: uy, b: cand_m },
                                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                    )?;
                                    let s_ult_max = self.try_emit(
                                        dag,
                                        Constraint::Ult { a: x, b: cand_m },
                                        ProofRule::OrderBasic {
                                            p1: Some(idx),
                                            p2: Some(s_uy_max),
                                        },
                                    )?;
                                    let sub_pred =
                                        dag.alu_val(Width::W64, AluOp::Sub, cand_m, const_1);
                                    let s_sub = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: x, b: sub_pred },
                                        ProofRule::SuccPredOrder {
                                            p_idx: s_ult_max,
                                            const_node: const_1,
                                        },
                                    )?;
                                    let pred_n = dag.const_u64(cm - 1);
                                    let eq_sub = self.try_emit(
                                        dag,
                                        Constraint::Eq {
                                            a: sub_pred,
                                            b: pred_n,
                                        },
                                        ProofRule::EvalConst {
                                            eq1: None,
                                            eq2: None,
                                            eq3: None,
                                        },
                                    )?;
                                    let s_pred = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: x, b: pred_n },
                                        ProofRule::SubstConstraint {
                                            c_idx: s_sub,
                                            eq_idx: eq_sub,
                                        },
                                    )?;
                                    if pred_n == mask_n {
                                        return Some(s_pred);
                                    }
                                    let s_le = self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: pred_n,
                                            b: mask_n,
                                        },
                                        ProofRule::EvalConst {
                                            eq1: None,
                                            eq2: None,
                                            eq3: None,
                                        },
                                    )?;
                                    return self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::OrderBasic {
                                            p1: Some(s_pred),
                                            p2: Some(s_le),
                                        },
                                    );
                                }
                            }
                        }
                    } else if let Some(SymNode::ShiftVal {
                        sh_op: ShiftOp::Shr,
                        w: Width::W64,
                        cnt,
                        ..
                    }) = dag.nodes.get(uy as usize).copied()
                    {
                        if let Some(ck) = dag.const_of(cnt) {
                            if ck > 0
                                && ck < 64
                                && (u64::MAX >> ck) >= 1
                                && (u64::MAX >> ck) - 1 <= mask_val
                            {
                                let max_uy = dag.const_u64(u64::MAX >> ck);
                                let s_uy_max = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: uy, b: max_uy },
                                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                                )?;
                                let s_ult_max = self.try_emit(
                                    dag,
                                    Constraint::Ult { a: x, b: max_uy },
                                    ProofRule::OrderBasic {
                                        p1: Some(idx),
                                        p2: Some(s_uy_max),
                                    },
                                )?;
                                let sub_pred = dag.alu_val(Width::W64, AluOp::Sub, max_uy, const_1);
                                let s_sub = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: x, b: sub_pred },
                                    ProofRule::SuccPredOrder {
                                        p_idx: s_ult_max,
                                        const_node: const_1,
                                    },
                                )?;
                                let pred_n = dag.const_u64((u64::MAX >> ck) - 1);
                                let eq_sub = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sub_pred,
                                        b: pred_n,
                                    },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                )?;
                                let s_pred = self.try_emit(
                                    dag,
                                    Constraint::Ule { a: x, b: pred_n },
                                    ProofRule::SubstConstraint {
                                        c_idx: s_sub,
                                        eq_idx: eq_sub,
                                    },
                                )?;
                                if pred_n == mask_n {
                                    return Some(s_pred);
                                }
                                let s_le = self.try_emit(
                                    dag,
                                    Constraint::Ule {
                                        a: pred_n,
                                        b: mask_n,
                                    },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                )?;
                                return self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::OrderBasic {
                                        p1: Some(s_pred),
                                        p2: Some(s_le),
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }

        None
    }
}
