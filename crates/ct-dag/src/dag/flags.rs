//! Public word, condition code, and flag-decision proof tactics.

use super::{ProofCtx, SymDag, width_mask};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlag, AbsFlagPub, AbsWord, Constraint, FlagId, ProofRule, SymFlags,
    SymNode,
};
use uws_x86_ct::symbolic::step::{PubOpHint, check_word_pub_masked, eval_sym_cond_pub};

impl ProofCtx {
    /// Build a validated `PubOpHint` for `aw` at width `w` (returns `None` if `aw` contains `Secret`/`Param`).
    pub fn prove_word_pub_masked(
        &mut self,
        dag: &mut SymDag,
        aw: &AbsWord,
        w: Width,
    ) -> Option<PubOpHint> {
        let wb = w.byte_len();
        let mut pub_bytes = [AbsBytePub::Const(0); 8];
        let mut all_const = true;
        let mut const_val = 0u64;
        let mut single_src: Option<u16> = None;
        let mut sequential_src = true;

        for i in 0..wb {
            match aw.bytes[i] {
                AbsByte::Const(b) => {
                    pub_bytes[i] = AbsBytePub::Const(b);
                    const_val |= (b as u64) << (i * 8);
                    sequential_src = false;
                }
                AbsByte::PubExpr { node, byte_idx } => {
                    all_const = false;
                    pub_bytes[i] = AbsBytePub::SymByte { node, byte_idx };
                    match single_src {
                        None if byte_idx == 0 && i == 0 => single_src = Some(node),
                        Some(s) if s == node && byte_idx == i as u8 => {}
                        _ => sequential_src = false,
                    }
                }
                AbsByte::Secret | AbsByte::Param(_) | AbsByte::CallerXmm(_) => return None,
            }
        }

        if all_const {
            let cn = dag.const_u64(const_val);
            let h = PubOpHint {
                node: cn,
                eq_step: None,
            };
            if check_word_pub_masked(&dag.nodes, dag.num_vars, &self.steps, *aw, w, h) {
                return Some(h);
            }
        }

        if sequential_src {
            if let Some(src) = single_src {
                if dag.const_of(src).is_none() {
                    if let Some(cv) = dag.eval_ground_u64(src) {
                        let cn = dag.const_u64(cv & width_mask(w));
                        let pack_n = dag.pack_bytes(pub_bytes);
                        if let Some(eq_s) = self.prove_eq(dag, pack_n, cn) {
                            let h_const = PubOpHint {
                                node: cn,
                                eq_step: Some(eq_s),
                            };
                            if check_word_pub_masked(
                                &dag.nodes,
                                dag.num_vars,
                                &self.steps,
                                *aw,
                                w,
                                h_const,
                            ) {
                                return Some(h_const);
                            }
                        }
                    }
                }
                // When reading a narrow sub-register (`W8`/`W16`/`W32`) of an unbounded `Var`
                // (e.g. `SingleTracePromote::Reg { width: W8 }`), prefer `And(src, width_mask(w))`
                // so narrow `cmp`/`test` shares the exact same bounded node as `W64` zero-extended reads!
                let prefer_masked = w != Width::W64
                    && matches!(dag.nodes.get(src as usize), Some(SymNode::Var(_)))
                    && self
                        .tight_const_max_of(dag, src)
                        .is_none_or(|m| m > width_mask(w));
                if !prefer_masked {
                    let h_direct = PubOpHint {
                        node: src,
                        eq_step: None,
                    };
                    if check_word_pub_masked(
                        &dag.nodes,
                        dag.num_vars,
                        &self.steps,
                        *aw,
                        w,
                        h_direct,
                    ) {
                        return Some(h_direct);
                    }
                }
                let mask_n = dag.const_u64(width_mask(w));
                let and_n = dag.alu_val(Width::W64, AluOp::And, src, mask_n);
                let pack_n = dag.pack_bytes(pub_bytes);
                if let Some(eq_s) = self.prove_eq(dag, pack_n, and_n) {
                    if !prefer_masked {
                        if let Some(eq_src) = self.prove_eq(dag, pack_n, src) {
                            let h_src = PubOpHint {
                                node: src,
                                eq_step: Some(eq_src),
                            };
                            if check_word_pub_masked(
                                &dag.nodes,
                                dag.num_vars,
                                &self.steps,
                                *aw,
                                w,
                                h_src,
                            ) {
                                return Some(h_src);
                            }
                        }
                    }
                    let h_and = PubOpHint {
                        node: and_n,
                        eq_step: Some(eq_s),
                    };
                    if check_word_pub_masked(&dag.nodes, dag.num_vars, &self.steps, *aw, w, h_and) {
                        return Some(h_and);
                    }
                }
                if prefer_masked {
                    let h_direct = PubOpHint {
                        node: src,
                        eq_step: None,
                    };
                    if check_word_pub_masked(
                        &dag.nodes,
                        dag.num_vars,
                        &self.steps,
                        *aw,
                        w,
                        h_direct,
                    ) {
                        return Some(h_direct);
                    }
                }
            }
        }

        let pack_n = dag.pack_bytes(pub_bytes);
        let (canon, eq_opt) = self.normalize_node(dag, pack_n);
        if let Some(eq_s) = eq_opt {
            let h_canon = PubOpHint {
                node: canon,
                eq_step: Some(eq_s),
            };
            if check_word_pub_masked(&dag.nodes, dag.num_vars, &self.steps, *aw, w, h_canon) {
                return Some(h_canon);
            }
        }
        let h_pack = PubOpHint {
            node: pack_n,
            eq_step: None,
        };
        if check_word_pub_masked(&dag.nodes, dag.num_vars, &self.steps, *aw, w, h_pack) {
            return Some(h_pack);
        }
        None
    }
    /// Evaluate a public condition code `cc` (`0..16`), returning `(AbsFlagPub, cond_node_opt, flag_eq_step)`
    /// validated by `eval_sym_cond_pub`.
    pub fn prove_cond_pub(
        &mut self,
        dag: &mut SymDag,
        sf: SymFlags,
        cc: u8,
    ) -> Option<(AbsFlagPub, Option<u16>, Option<u16>)> {
        // 1. Concrete constant condition evaluation (no cond_node needed)
        if let Some(fp) =
            eval_sym_cond_pub(&dag.nodes, dag.num_vars, &self.steps, sf, cc, None, None)
        {
            return Some((fp, None, None));
        }

        // 2. Build `SymNode::CondCode { cc, cf: sf.cf, pf: sf.pf, zf: sf.zf, sf: sf.sf, of: sf.of }`
        if !uws_x86_ct::symbolic::domain::check_cond_flags_non_secret(
            cc, sf.cf, sf.pf, sf.zf, sf.sf, sf.of,
        ) {
            return None;
        }
        let cc_node = dag.cond_code(cc, sf);
        for b in [true, false] {
            if let Some(feq) = self.try_decide_flag(dag, cc_node, b) {
                if let Some(fp_const) = eval_sym_cond_pub(
                    &dag.nodes,
                    dag.num_vars,
                    &self.steps,
                    sf,
                    cc,
                    Some(cc_node),
                    Some(feq),
                ) {
                    return Some((fp_const, Some(cc_node), Some(feq)));
                }
            }
        }
        let fp = eval_sym_cond_pub(
            &dag.nodes,
            dag.num_vars,
            &self.steps,
            sf,
            cc,
            Some(cc_node),
            None,
        )?;
        Some((fp, Some(cc_node), None))
    }
    /// Attempt to decide `Constraint::FlagEq { flag_node, val }` from ground constants or known arithmetic facts.
    pub fn try_decide_flag(&mut self, dag: &mut SymDag, flag_node: u16, val: bool) -> Option<u16> {
        let target = Constraint::FlagEq { flag_node, val };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        if let Some(s) = self.try_emit(
            dag,
            target,
            ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        ) {
            return Some(s);
        }

        let node_def = dag.nodes.get(flag_node as usize).copied()?;
        match node_def {
            SymNode::AluFlag {
                bin_op,
                w,
                a,
                b,
                cf_in,
                which,
            } => {
                if matches!(cf_in, AbsFlagPub::Const(_)) {
                    if let (Some(vx), Some(vy)) = (dag.eval_ground_u64(a), dag.eval_ground_u64(b)) {
                        let ca = dag.const_u64(vx);
                        let cb = dag.const_u64(vy);
                        let eq1 = if a == ca {
                            None
                        } else {
                            self.prove_eq(dag, a, ca)
                        };
                        let eq2 = if b == cb {
                            None
                        } else {
                            self.prove_eq(dag, b, cb)
                        };
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::EvalConst {
                                eq1,
                                eq2,
                                eq3: None,
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
                if matches!(bin_op, AluOp::Cmp | AluOp::Sub) && w == Width::W64 {
                    let cand_step = match (which, val) {
                        (FlagId::Cf, true) => self.prove_ult(dag, a, b),
                        (FlagId::Cf, false) => self.prove_ule(dag, b, a),
                        (FlagId::Zf, true) => self.prove_eq(dag, a, b),
                        (FlagId::Zf, false) => self.prove_ne(dag, a, b),
                        _ => None,
                    }?;
                    return self.try_emit(
                        dag,
                        target,
                        ProofRule::FlagBridge {
                            p_idx: Some(cand_step),
                            ule_a: None,
                            ule_b: None,
                        },
                    );
                }
                if bin_op == AluOp::Add
                    && w == Width::W64
                    && cf_in == AbsFlagPub::Const(false)
                    && which == FlagId::Zf
                {
                    let const_0 = dag.const_u64(0);
                    let expr = dag.alu_val(Width::W64, AluOp::Add, a, b);
                    let cand_step = if val {
                        self.prove_eq(dag, expr, const_0)
                    } else {
                        self.prove_ne(dag, expr, const_0)
                    }?;
                    return self.try_emit(
                        dag,
                        target,
                        ProofRule::FlagBridge {
                            p_idx: Some(cand_step),
                            ule_a: None,
                            ule_b: None,
                        },
                    );
                }
                if matches!(bin_op, AluOp::Test | AluOp::And)
                    && w == Width::W64
                    && which == FlagId::Zf
                {
                    let const_0 = dag.const_u64(0);
                    let expr = if a == b {
                        a
                    } else {
                        dag.alu_val(Width::W64, AluOp::And, a, b)
                    };
                    let cand_step = if val {
                        self.prove_eq(dag, expr, const_0)
                    } else {
                        self.prove_ne(dag, expr, const_0)
                    }?;
                    return self.try_emit(
                        dag,
                        target,
                        ProofRule::FlagBridge {
                            p_idx: Some(cand_step),
                            ule_a: None,
                            ule_b: None,
                        },
                    );
                }
            }
            SymNode::ShiftFlag {
                sh_op: ShiftOp::Shr,
                w: Width::W64,
                a,
                cnt,
                which: FlagId::Zf,
            } if !val => {
                if let Some(k) = dag.const_of(cnt) {
                    if k >= 1 && k < 64 {
                        let min_a = dag.const_u64(1u64 << k);
                        if let Some(u_min) = self.prove_ule_depth(dag, min_a, a, 2) {
                            let shr_c = dag.shift_val(Width::W64, ShiftOp::Shr, min_a, cnt);
                            let shr_a = dag.shift_val(Width::W64, ShiftOp::Shr, a, cnt);
                            if let Some(u_shr) = self.try_emit(
                                dag,
                                Constraint::Ule { a: shr_c, b: shr_a },
                                ProofRule::BitwiseShiftMul {
                                    p1: Some(u_min),
                                    p2: None,
                                },
                            ) {
                                let c1 = dag.const_u64(1);
                                let c0 = dag.const_u64(0);
                                if let Some(eq_c1) = self.try_emit(
                                    dag,
                                    Constraint::Eq { a: shr_c, b: c1 },
                                    ProofRule::EvalConst {
                                        eq1: None,
                                        eq2: None,
                                        eq3: None,
                                    },
                                ) {
                                    if let Some(u_1_shr) = self.try_emit(
                                        dag,
                                        Constraint::Ule { a: c1, b: shr_a },
                                        ProofRule::SubstConstraint {
                                            c_idx: u_shr,
                                            eq_idx: eq_c1,
                                        },
                                    ) {
                                        if let Some(ult_01) = self.try_emit(
                                            dag,
                                            Constraint::Ult { a: c0, b: c1 },
                                            ProofRule::EvalConst {
                                                eq1: None,
                                                eq2: None,
                                                eq3: None,
                                            },
                                        ) {
                                            if let Some(ult_0_shr) = self.try_emit(
                                                dag,
                                                Constraint::Ult { a: c0, b: shr_a },
                                                ProofRule::OrderBasic {
                                                    p1: Some(ult_01),
                                                    p2: Some(u_1_shr),
                                                },
                                            ) {
                                                if let Some(ne_0_shr) = self.try_emit(
                                                    dag,
                                                    Constraint::Ne { a: c0, b: shr_a },
                                                    ProofRule::OrderBasic {
                                                        p1: Some(ult_0_shr),
                                                        p2: None,
                                                    },
                                                ) {
                                                    if let Some(ne_shr_0) = self.try_emit(
                                                        dag,
                                                        Constraint::Ne { a: shr_a, b: c0 },
                                                        ProofRule::OrderBasic {
                                                            p1: Some(ne_0_shr),
                                                            p2: None,
                                                        },
                                                    ) {
                                                        if let Some(res) = self.try_emit(
                                                            dag,
                                                            target,
                                                            ProofRule::FlagBridge {
                                                                p_idx: Some(ne_shr_0),
                                                                ule_a: None,
                                                                ule_b: None,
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
            SymNode::CondCode { cc, cf, zf, .. } => {
                let low = cc & 0xf;
                let primary_opt = match low {
                    0x2 | 0x3 | 0x6 | 0x7 => match cf {
                        AbsFlag::Sym(n) => Some(n),
                        _ => None,
                    },
                    0x4 | 0x5 => match zf {
                        AbsFlag::Sym(n) => Some(n),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(fn_id) = primary_opt {
                    for b_sub in [true, false] {
                        if let Some(feq1) = self.try_decide_flag(dag, fn_id, b_sub) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::EvalConst {
                                    eq1: Some(feq1),
                                    eq2: None,
                                    eq3: None,
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                    // Determine effective cc (`eff_cc` in `0x2..=0x7`) matching `unpack_cond_flag_exec`
                    let eff_cc = if low % 2 == 0 {
                        if val { low } else { low + 1 }
                    } else if val {
                        low
                    } else {
                        low - 1
                    };
                    if let Some(SymNode::AluFlag {
                        bin_op, w, a, b, ..
                    }) = dag.nodes.get(fn_id as usize).copied()
                    {
                        let (ule_a, ule_b) = if w != Width::W64 {
                            let mask_n = dag.const_u64(width_mask(w));
                            (
                                self.prove_ule_shallow(dag, a, mask_n),
                                self.prove_ule_shallow(dag, b, mask_n),
                            )
                        } else {
                            (None, None)
                        };
                        if matches!(bin_op, AluOp::Cmp | AluOp::Sub) {
                            let cand = match eff_cc {
                                0x2 => self.prove_ult(dag, a, b),
                                0x3 => self.prove_ule(dag, b, a),
                                0x4 => self.prove_eq(dag, a, b),
                                0x5 => self.prove_ne(dag, a, b),
                                0x6 => self.prove_ule(dag, a, b),
                                0x7 => self.prove_ult(dag, b, a),
                                _ => None,
                            }?;
                            return self.try_emit(
                                dag,
                                target,
                                ProofRule::FlagBridge {
                                    p_idx: Some(cand),
                                    ule_a,
                                    ule_b,
                                },
                            );
                        } else if matches!(bin_op, AluOp::Test | AluOp::And)
                            && matches!(eff_cc, 0x4 | 0x5)
                        {
                            let const_0 = dag.const_u64(0);
                            let expr = if a == b {
                                a
                            } else {
                                dag.alu_val(w, AluOp::And, a, b)
                            };
                            let cand = if eff_cc == 0x4 {
                                self.prove_eq(dag, expr, const_0)
                            } else {
                                self.prove_ne(dag, expr, const_0)
                            }?;
                            return self.try_emit(
                                dag,
                                target,
                                ProofRule::FlagBridge {
                                    p_idx: Some(cand),
                                    ule_a,
                                    ule_b,
                                },
                            );
                        } else if bin_op == AluOp::Add
                            && w == Width::W64
                            && matches!(eff_cc, 0x4 | 0x5)
                        {
                            let const_0 = dag.const_u64(0);
                            let sum = dag.alu_val(Width::W64, AluOp::Add, a, b);
                            let cand = if eff_cc == 0x4 {
                                self.prove_eq(dag, sum, const_0)
                            } else {
                                self.prove_ne(dag, sum, const_0)
                            }?;
                            return self.try_emit(
                                dag,
                                target,
                                ProofRule::FlagBridge {
                                    p_idx: Some(cand),
                                    ule_a: None,
                                    ule_b: None,
                                },
                            );
                        }
                    } else if let Some(SymNode::UnaryFlag {
                        un_op: UnaryOp::Dec,
                        w: Width::W64,
                        a,
                        ..
                    }) = dag.nodes.get(fn_id as usize).copied()
                    {
                        if matches!(eff_cc, 0x4 | 0x5) {
                            let const_1 = dag.const_u64(1);
                            let cand = if eff_cc == 0x4 {
                                self.prove_eq(dag, a, const_1)
                            } else {
                                self.prove_ne(dag, a, const_1)
                            }?;
                            return self.try_emit(
                                dag,
                                target,
                                ProofRule::FlagBridge {
                                    p_idx: Some(cand),
                                    ule_a: None,
                                    ule_b: None,
                                },
                            );
                        }
                    } else if let Some(SymNode::ShiftFlag {
                        sh_op: ShiftOp::Shr,
                        w: Width::W64,
                        a,
                        cnt,
                        which: FlagId::Zf,
                    }) = dag.nodes.get(fn_id as usize).copied()
                    {
                        if eff_cc == 0x5 {
                            if let Some(k) = dag.const_of(cnt) {
                                if (1..64).contains(&k) {
                                    let min_a = dag.const_u64(1u64 << k);
                                    if let Some(u_min) = self.prove_ule_depth(dag, min_a, a, 2) {
                                        let shr_c =
                                            dag.shift_val(Width::W64, ShiftOp::Shr, min_a, cnt);
                                        let shr_a = dag.shift_val(Width::W64, ShiftOp::Shr, a, cnt);
                                        let c1 = dag.const_u64(1);
                                        let c0 = dag.const_u64(0);
                                        if let (Some(u_shr), Some(eq_c1), Some(ult_01)) = (
                                            self.try_emit(
                                                dag,
                                                Constraint::Ule { a: shr_c, b: shr_a },
                                                ProofRule::BitwiseShiftMul {
                                                    p1: Some(u_min),
                                                    p2: None,
                                                },
                                            ),
                                            self.try_emit(
                                                dag,
                                                Constraint::Eq { a: shr_c, b: c1 },
                                                ProofRule::EvalConst {
                                                    eq1: None,
                                                    eq2: None,
                                                    eq3: None,
                                                },
                                            ),
                                            self.try_emit(
                                                dag,
                                                Constraint::Ult { a: c0, b: c1 },
                                                ProofRule::EvalConst {
                                                    eq1: None,
                                                    eq2: None,
                                                    eq3: None,
                                                },
                                            ),
                                        ) {
                                            if let Some(u_1_shr) = self.try_emit(
                                                dag,
                                                Constraint::Ule { a: c1, b: shr_a },
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_shr,
                                                    eq_idx: eq_c1,
                                                },
                                            ) {
                                                if let Some(ult_0_shr) = self.try_emit(
                                                    dag,
                                                    Constraint::Ult { a: c0, b: shr_a },
                                                    ProofRule::OrderBasic {
                                                        p1: Some(ult_01),
                                                        p2: Some(u_1_shr),
                                                    },
                                                ) {
                                                    if let Some(ne_shr_0) = self.try_emit(
                                                        dag,
                                                        Constraint::Ne { a: shr_a, b: c0 },
                                                        ProofRule::OrderBasic {
                                                            p1: Some(ult_0_shr),
                                                            p2: None,
                                                        },
                                                    ) {
                                                        if let Some(res) = self.try_emit(
                                                            dag,
                                                            target,
                                                            ProofRule::FlagBridge {
                                                                p_idx: Some(ne_shr_0),
                                                                ule_a: None,
                                                                ule_b: None,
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
            _ => {}
        }
        None
    }
}
