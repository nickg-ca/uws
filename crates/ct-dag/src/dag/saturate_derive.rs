//! Saturation derivation helpers (flags, eq/ne, wrap-range bounds).

use super::{ProofCtx, SymDag, width_mask};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlag, AbsFlagPub, Constraint, FlagId, ProofRule, SymNode};

impl ProofCtx {
    /// For unrolled loops comparing `y != x - k` (`1 <= k <= 8`, e.g. `lea -1(%rsi), %r8; cmp %r9, %r8; jne`):
    /// if `Ule(y, x - k)` holds (e.g. from `y < x` or `y + k <= x`), derive `Ult(y, x - k)` and,
    /// when `k <= x`, lift to `Ule(y + k + 1, x)` and `Ule(AddrVal(y, k + 1), x)`.
    pub(super) fn derive_ne_sub_const_step(
        &mut self,
        dag: &mut SymDag,
        p_idx: u16,
        a: u16,
        b: u16,
    ) -> Option<()> {
        let extract_sub_k = |dag: &SymDag, n: u16| -> Option<(u16, u64)> {
            match dag.nodes.get(n as usize).copied() {
                Some(SymNode::AddrVal {
                    base: Some(x),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) => {
                    let k = 0u64.wrapping_sub(disp);
                    if (1..=8).contains(&k) {
                        Some((x, k))
                    } else {
                        None
                    }
                }
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: x,
                    b: bn,
                    cf_in: AbsFlagPub::Const(false),
                }) => dag
                    .const_of(bn)
                    .filter(|k| (1..=8).contains(k))
                    .map(|k| (x, k)),
                _ => None,
            }
        };
        let (y, sub_n, x, k, sub_is_lhs) = if let Some((x, k)) = extract_sub_k(dag, a) {
            (b, a, x, k, true)
        } else if let Some((x, k)) = extract_sub_k(dag, b) {
            (a, b, x, k, false)
        } else {
            return None;
        };
        let u_y_sub = self.prove_ule_depth(dag, y, sub_n, 2)?;
        let ne_y_sub = if sub_is_lhs {
            self.try_emit(
                dag,
                Constraint::Ne { a: y, b: sub_n },
                ProofRule::NeSym { idx: p_idx },
            )?
        } else {
            p_idx
        };
        let ult_y_sub = self.try_emit(
            dag,
            Constraint::Ult { a: y, b: sub_n },
            ProofRule::OrderBasic {
                p1: Some(u_y_sub),
                p2: Some(ne_y_sub),
            },
        )?;
        let ck_n = dag.const_u64(k);
        let u_k_x = self.prove_ule_depth(dag, ck_n, x, 2)?;
        let c1_n = dag.const_u64(1);
        let y_p1 = dag.alu_val(Width::W64, AluOp::Add, y, c1_n);
        let u_y1_sub = self.try_emit(
            dag,
            Constraint::Ule { a: y_p1, b: sub_n },
            ProofRule::SuccPredOrder {
                p_idx: ult_y_sub,
                const_node: c1_n,
            },
        )?;
        let sub_xk = dag.alu_val(Width::W64, AluOp::Sub, x, ck_n);
        let u_y1_subxk = if sub_n == sub_xk {
            u_y1_sub
        } else {
            let eq_sub = self.prove_eq(dag, sub_n, sub_xk)?;
            self.try_emit(
                dag,
                Constraint::Ule { a: y_p1, b: sub_xk },
                ProofRule::SubstConstraint {
                    c_idx: u_y1_sub,
                    eq_idx: eq_sub,
                },
            )?
        };
        let no_ovf_sub_k = self.try_emit(
            dag,
            Constraint::NoOverflowAdd { a: sub_xk, b: ck_n },
            ProofRule::AddSubOrder {
                p1: u_k_x,
                p2: None,
                p3: None,
            },
        )?;
        let u_kk = self.prove_ule_depth(dag, ck_n, ck_n, 0)?;
        let lhs_sum = dag.alu_val(Width::W64, AluOp::Add, y_p1, ck_n);
        let rhs_sum = dag.alu_val(Width::W64, AluOp::Add, sub_xk, ck_n);
        let u_sum = self.try_emit(
            dag,
            Constraint::Ule {
                a: lhs_sum,
                b: rhs_sum,
            },
            ProofRule::AddSubOrder {
                p1: u_y1_subxk,
                p2: Some(u_kk),
                p3: Some(no_ovf_sub_k),
            },
        )?;
        let eq_rhs = self.prove_eq(dag, rhs_sum, x)?;
        let av_kp1 = dag.addr_offset(y, k + 1);
        if let Some(eq_lhs_av) = self.prove_eq(dag, lhs_sum, av_kp1) {
            let _ = self.transport_binary_constraint(
                dag,
                u_sum,
                lhs_sum,
                av_kp1,
                Some(eq_lhs_av),
                rhs_sum,
                x,
                Some(eq_rhs),
                |p, q| Constraint::Ule { a: p, b: q },
            );
        }
        let ckp1_n = dag.const_u64(k + 1);
        let add_kp1 = dag.alu_val(Width::W64, AluOp::Add, y, ckp1_n);
        if let Some(eq_lhs_add) = self.prove_eq(dag, lhs_sum, add_kp1) {
            let _ = self.transport_binary_constraint(
                dag,
                u_sum,
                lhs_sum,
                add_kp1,
                Some(eq_lhs_add),
                rhs_sum,
                x,
                Some(eq_rhs),
                |p, q| Constraint::Ule { a: p, b: q },
            );
        }
        // Also prove `NoOverflowAdd(y, k + 1)` so `AddLeToLeSub` for `k + 1` succeeds immediately!
        let _ = self.prove_no_overflow_add_depth(dag, y, ckp1_n, 2);
        Some(())
    }
    pub(super) fn derive_from_flag_eq(
        &mut self,
        dag: &mut SymDag,
        p_idx: u16,
        flag_node: u16,
        val: bool,
        const_0: u16,
    ) {
        let Some(node_def) = dag.nodes.get(flag_node as usize).copied() else {
            return;
        };
        let rule = ProofRule::FlagBridge {
            p_idx: Some(p_idx),
            ule_a: None,
            ule_b: None,
        };
        match node_def {
            SymNode::AluFlag {
                bin_op,
                w,
                a,
                b,
                which,
                ..
            } => {
                if matches!(bin_op, AluOp::Cmp | AluOp::Sub) {
                    let (ule_a, ule_b) = if w != Width::W64 {
                        let mask_n = dag.const_u64(width_mask(w));
                        (
                            self.prove_ule_shallow(dag, a, mask_n),
                            self.prove_ule_shallow(dag, b, mask_n),
                        )
                    } else {
                        (None, None)
                    };
                    let r_cmp = ProofRule::FlagBridge {
                        p_idx: Some(p_idx),
                        ule_a,
                        ule_b,
                    };
                    for c in [
                        Constraint::Ult { a, b },
                        Constraint::Ule { a: b, b: a },
                        Constraint::Eq { a, b },
                        Constraint::Ne { a, b },
                        Constraint::Ule { a, b },
                        Constraint::Ult { a: b, b: a },
                    ] {
                        let _ = self.try_emit(dag, c, r_cmp);
                    }
                } else if matches!(bin_op, AluOp::Test | AluOp::And) && which == FlagId::Zf {
                    if a == b && w == Width::W64 {
                        let c = if val {
                            Constraint::Eq { a, b: const_0 }
                        } else {
                            Constraint::Ne { a, b: const_0 }
                        };
                        let _ = self.try_emit(dag, c, rule);
                    }
                    let and_n = dag.alu_val(w, AluOp::And, a, b);
                    let c2 = if val {
                        Constraint::Eq {
                            a: and_n,
                            b: const_0,
                        }
                    } else {
                        Constraint::Ne {
                            a: and_n,
                            b: const_0,
                        }
                    };
                    let _ = self.try_emit(dag, c2, rule);
                    if w != Width::W64 && a == b {
                        let mask_n = dag.const_u64(width_mask(w));
                        if let Some(ua) = self.prove_ule_shallow(dag, a, mask_n) {
                            let r_bounded = ProofRule::FlagBridge {
                                p_idx: Some(p_idx),
                                ule_a: Some(ua),
                                ule_b: Some(ua),
                            };
                            let c = if val {
                                Constraint::Eq { a, b: const_0 }
                            } else {
                                Constraint::Ne { a, b: const_0 }
                            };
                            let _ = self.try_emit(dag, c, r_bounded);
                        }
                    }
                } else if bin_op == AluOp::Or && which == FlagId::Zf && val {
                    let (ule_a, ule_b) = if w != Width::W64 {
                        let mask_n = dag.const_u64(width_mask(w));
                        (
                            self.prove_ule_shallow(dag, a, mask_n),
                            self.prove_ule_shallow(dag, b, mask_n),
                        )
                    } else {
                        (None, None)
                    };
                    let r_or = ProofRule::FlagBridge {
                        p_idx: Some(p_idx),
                        ule_a,
                        ule_b,
                    };
                    let _ = self.try_emit(dag, Constraint::Eq { a, b: const_0 }, r_or);
                    let _ = self.try_emit(dag, Constraint::Eq { a: b, b: const_0 }, r_or);
                } else if bin_op == AluOp::Add && w == Width::W64 {
                    let const_1 = dag.const_u64(1);
                    let add_ab = dag.alu_val(Width::W64, AluOp::Add, a, b);
                    let neg_b = dag.unary_val(Width::W64, UnaryOp::Neg, b);
                    let neg_a = dag.unary_val(Width::W64, UnaryOp::Neg, a);
                    for c in [
                        Constraint::Eq {
                            a: add_ab,
                            b: const_0,
                        },
                        Constraint::Ne {
                            a: add_ab,
                            b: const_0,
                        },
                        Constraint::Eq { a, b: const_0 },
                        Constraint::Ne { a, b: const_0 },
                        Constraint::Ult { a: const_0, b: a },
                        Constraint::Eq { a, b: const_1 },
                        Constraint::Ne { a, b: const_1 },
                        Constraint::Eq { a, b: neg_b },
                        Constraint::Ne { a, b: neg_b },
                        Constraint::Eq { a: b, b: neg_a },
                        Constraint::Ne { a: b, b: neg_a },
                    ] {
                        let _ = self.try_emit(dag, c, rule);
                    }
                }
            }
            SymNode::UnaryFlag {
                un_op: UnaryOp::Dec,
                w: Width::W64,
                which: FlagId::Zf,
                a,
            } => {
                let const_1 = dag.const_u64(1);
                let c = if val {
                    Constraint::Eq { a, b: const_1 }
                } else {
                    Constraint::Ne { a, b: const_1 }
                };
                let _ = self.try_emit(dag, c, rule);
            }
            SymNode::CondCode { cc, cf, zf, .. } => {
                let flag_src = match cc & 0xfe {
                    0x2 | 0x6 => match cf {
                        AbsFlag::Sym(n) => Some(n),
                        _ => None,
                    },
                    0x4 => match zf {
                        AbsFlag::Sym(n) => Some(n),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(fn_id) = flag_src {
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
                        let r_cc = ProofRule::FlagBridge {
                            p_idx: Some(p_idx),
                            ule_a,
                            ule_b,
                        };
                        if matches!(bin_op, AluOp::Cmp | AluOp::Sub) {
                            if (cc & 0xfe) == 0x4 {
                                let want_eq = (cc == 0x4) == val;
                                if want_eq {
                                    for c in [
                                        Constraint::Eq { a, b },
                                        Constraint::Ule { a, b },
                                        Constraint::Ule { a: b, b: a },
                                    ] {
                                        let _ = self.try_emit(dag, c, r_cc);
                                    }
                                } else {
                                    let _ = self.try_emit(dag, Constraint::Ne { a, b }, r_cc);
                                }
                            } else {
                                for c in [
                                    Constraint::Ult { a, b },
                                    Constraint::Ule { a: b, b: a },
                                    Constraint::Eq { a, b },
                                    Constraint::Ne { a, b },
                                    Constraint::Ule { a, b },
                                    Constraint::Ult { a: b, b: a },
                                ] {
                                    let _ = self.try_emit(dag, c, r_cc);
                                }
                            }
                        } else if matches!(bin_op, AluOp::Test | AluOp::And) {
                            let and_n = dag.alu_val(w, AluOp::And, a, b);
                            for c in [
                                Constraint::Eq { a, b: const_0 },
                                Constraint::Ne { a, b: const_0 },
                                Constraint::Eq {
                                    a: and_n,
                                    b: const_0,
                                },
                                Constraint::Ne {
                                    a: and_n,
                                    b: const_0,
                                },
                            ] {
                                let _ = self.try_emit(dag, c, r_cc);
                            }
                        } else if bin_op == AluOp::Or {
                            let _ = self.try_emit(dag, Constraint::Eq { a, b: const_0 }, r_cc);
                            let _ = self.try_emit(dag, Constraint::Eq { a: b, b: const_0 }, r_cc);
                        } else if bin_op == AluOp::Add && w == Width::W64 {
                            let const_1 = dag.const_u64(1);
                            let add_ab = dag.alu_val(Width::W64, AluOp::Add, a, b);
                            let neg_b = dag.unary_val(Width::W64, UnaryOp::Neg, b);
                            let neg_a = dag.unary_val(Width::W64, UnaryOp::Neg, a);
                            for c in [
                                Constraint::Eq {
                                    a: add_ab,
                                    b: const_0,
                                },
                                Constraint::Ne {
                                    a: add_ab,
                                    b: const_0,
                                },
                                Constraint::Eq { a, b: const_0 },
                                Constraint::Ne { a, b: const_0 },
                                Constraint::Ult { a: const_0, b: a },
                                Constraint::Eq { a, b: const_1 },
                                Constraint::Ne { a, b: const_1 },
                                Constraint::Eq { a, b: neg_b },
                                Constraint::Ne { a, b: neg_b },
                                Constraint::Eq { a: b, b: neg_a },
                                Constraint::Ne { a: b, b: neg_a },
                            ] {
                                let _ = self.try_emit(dag, c, r_cc);
                            }
                        }
                    } else if let Some(SymNode::UnaryFlag {
                        un_op: UnaryOp::Dec,
                        w: Width::W64,
                        a,
                        ..
                    }) = dag.nodes.get(fn_id as usize).copied()
                    {
                        let const_1 = dag.const_u64(1);
                        for c in [
                            Constraint::Eq { a, b: const_1 },
                            Constraint::Ne { a, b: const_1 },
                        ] {
                            let _ = self.try_emit(dag, c, rule);
                        }
                    } else if let Some(SymNode::ShiftFlag {
                        sh_op,
                        w,
                        a,
                        cnt,
                        which: FlagId::Zf,
                    }) = dag.nodes.get(fn_id as usize).copied()
                    {
                        if matches!(sh_op, ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar) {
                            if let Some(ck) = dag.const_of(cnt) {
                                let sm: u8 = if w == Width::W64 { 63 } else { 31 };
                                if ((ck & 0xff) as u8 & sm) != 0 {
                                    let sv_n = dag.shift_val(w, sh_op, a, cnt);
                                    let c = if val {
                                        Constraint::Eq {
                                            a: sv_n,
                                            b: const_0,
                                        }
                                    } else {
                                        Constraint::Ne {
                                            a: sv_n,
                                            b: const_0,
                                        }
                                    };
                                    let _ = self.try_emit(dag, c, rule);
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    pub(super) fn derive_wrap_range_bounds(
        &mut self,
        dag: &mut SymDag,
        p_idx: u16,
        c1: Constraint,
    ) {
        let mut p_idx = p_idx;
        let mut c1 = c1;
        let (mode, c_val, s_node) = match c1 {
            Constraint::Ult { a, b } => {
                if let Some(v) = dag.const_of(a) {
                    (0u8, v, b)
                } else if let Some(v) = dag.const_of(b) {
                    (3u8, v, a)
                } else {
                    return;
                }
            }
            Constraint::Ule { a, b } => {
                if let Some(v) = dag.const_of(a) {
                    (1u8, v, b)
                } else if let Some(v) = dag.const_of(b) {
                    (2u8, v, a)
                } else {
                    // Symbolic upper bound `Ule(a, b)` where `a` has a small negative wrap disp
                    // (e.g. `ev_rel = Sub(ev_ptr, sb) - sd <= data_len` with `data_len <= 2034`):
                    // bridge to `Ule(a, Const(ub))` so wrap-range bounds on `x` are still derived.
                    let has_neg_disp = match dag.nodes.get(a as usize).copied() {
                        Some(SymNode::AddrVal {
                            base: Some(_),
                            disp,
                            mask: u64::MAX,
                            ..
                        }) => {
                            let l = 0u64.wrapping_sub(disp);
                            l > 0 && l <= (1u64 << 24)
                        }
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: ax,
                            b: ay,
                            cf_in: AbsFlagPub::Const(false),
                        }) => [ax, ay].into_iter().any(|child| {
                            matches!(
                                dag.nodes.get(child as usize).copied(),
                                Some(SymNode::AddrVal {
                                    base: Some(_),
                                    index: None,
                                    disp,
                                    mask: u64::MAX,
                                    ..
                                }) if {
                                    let l = 0u64.wrapping_sub(disp);
                                    l > 0 && l <= (1u64 << 24)
                                }
                            )
                        }),
                        _ => false,
                    };
                    if !has_neg_disp {
                        return;
                    }
                    let Some(ub) = self
                        .tight_const_max_of(dag, b)
                        .filter(|&v| v < (1u64 << 48))
                    else {
                        return;
                    };
                    let ub_n = dag.const_u64(ub);
                    let Some(u_b_ub) = self.prove_ule_depth(dag, b, ub_n, 2) else {
                        return;
                    };
                    let Some(u_a_ub) = self.try_emit(
                        dag,
                        Constraint::Ule { a, b: ub_n },
                        ProofRule::OrderBasic {
                            p1: Some(p_idx),
                            p2: Some(u_b_ub),
                        },
                    ) else {
                        return;
                    };
                    p_idx = u_a_ub;
                    c1 = Constraint::Ule { a, b: ub_n };
                    (2u8, ub, a)
                }
            }
            _ => return,
        };
        // Rewrite `UnaryVal(Dec, W64, bx)` to `AluVal(Add, W64, bx, u64::MAX)` so `AddSubOrder`
        // (`check_wrap_range_check_exec`) derives both `1 <= bx` and `bx <= c_val` from
        // `dec %rax; cmp $0x800, %rax; setb %al` (e.g. `fetch_metadata_oauth_token`).
        let mut s_node = s_node;
        if let Some(SymNode::UnaryVal {
            un_op: UnaryOp::Dec,
            w: Width::W64,
            a: bx,
        }) = dag.nodes.get(s_node as usize).copied()
        {
            let cm1 = dag.const_u64(u64::MAX);
            let add_m1 = dag.alu_val(Width::W64, AluOp::Add, bx, cm1);
            let eq_dec = self
                .try_emit(
                    dag,
                    Constraint::Eq {
                        a: s_node,
                        b: add_m1,
                    },
                    ProofRule::RingAddrId { aux_node: None },
                )
                .or_else(|| {
                    let r = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: add_m1,
                            b: s_node,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    )?;
                    self.emit_eq_sym(dag, r)
                });
            if let Some(eq_s) = eq_dec {
                let new_c1 = match c1 {
                    Constraint::Ult { a, b } => Constraint::Ult {
                        a: if a == s_node { add_m1 } else { a },
                        b: if b == s_node { add_m1 } else { b },
                    },
                    Constraint::Ule { a, b } => Constraint::Ule {
                        a: if a == s_node { add_m1 } else { a },
                        b: if b == s_node { add_m1 } else { b },
                    },
                    other => other,
                };
                if let Some(np) = self.try_emit(
                    dag,
                    new_c1,
                    ProofRule::SubstConstraint {
                        c_idx: p_idx,
                        eq_idx: eq_s,
                    },
                ) {
                    p_idx = np;
                    c1 = new_c1;
                    s_node = add_m1;
                }
            }
        }
        // (x, disp, base_pair_opt: Option<(ix, Option<addr_child_node, need_comm>)>)
        let (x, disp, base_pair_opt) = match dag.nodes.get(s_node as usize).copied() {
            Some(SymNode::AddrVal {
                base: Some(bx),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) => (bx, disp, None),
            Some(SymNode::AddrVal {
                base: Some(bx),
                index: Some(ix),
                scale: 1,
                disp,
                mask: u64::MAX,
            }) => (bx, disp, Some((ix, None))),
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: bx,
                b: bc,
                cf_in: AbsFlagPub::Const(false),
            }) => {
                if let Some(d) = dag.const_of(bc) {
                    (bx, d, None)
                } else if let Some(SymNode::AddrVal {
                    base: Some(by),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) = dag.nodes.get(bc as usize).copied()
                {
                    (bx, disp, Some((by, Some((bc, false)))))
                } else if let Some(SymNode::AddrVal {
                    base: Some(by),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) = dag.nodes.get(bx as usize).copied()
                {
                    (bc, disp, Some((by, Some((bx, true)))))
                } else {
                    return;
                }
            }
            Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: bx,
                b: bc,
                cf_in: AbsFlagPub::Const(false),
            }) => match dag.const_of(bc) {
                Some(k) => (bx, 0u64.wrapping_sub(k), None),
                None => return,
            },
            _ => return,
        };
        if disp == 0 {
            return;
        }
        let (lo, hi_m1) = match mode {
            0 if c_val >= disp && c_val < u64::MAX => ((c_val - disp) + 1, u64::MAX - disp),
            1 if c_val >= disp => (c_val - disp, u64::MAX - disp),
            2 if c_val < disp => {
                let l = 0u64.wrapping_sub(disp);
                (l, l.wrapping_add(c_val))
            }
            3 if c_val > 0 && c_val <= disp => {
                let l = 0u64.wrapping_sub(disp);
                (l, l.wrapping_add(c_val - 1))
            }
            _ => return,
        };
        let (x, eff_p_idx) = if let Some((ix, add_bridge)) = base_pair_opt {
            let av_pair = dag.addr_val(Some(x), Some(ix), 1, disp, u64::MAX);
            let s_to_avpair = if let Some((addr_child, need_comm)) = add_bridge {
                let ord_add = dag.alu_val(Width::W64, AluOp::Add, x, addr_child);
                let s_comm = if need_comm {
                    let Some(sc) = self.try_emit(
                        dag,
                        Constraint::Eq {
                            a: s_node,
                            b: ord_add,
                        },
                        ProofRule::RingAddrId { aux_node: None },
                    ) else {
                        return;
                    };
                    Some(sc)
                } else {
                    None
                };
                let mid = dag.addr_val(Some(x), Some(addr_child), 1, 0, u64::MAX);
                let Some(s1) = self.try_emit(
                    dag,
                    Constraint::Eq { a: ord_add, b: mid },
                    ProofRule::RingAddrId { aux_node: None },
                ) else {
                    return;
                };
                let Some(s2) = self.try_emit(
                    dag,
                    Constraint::Eq { a: mid, b: av_pair },
                    ProofRule::RingAddrId { aux_node: None },
                ) else {
                    return;
                };
                let s12 = self.chain_eq(dag, Some(s1), Some(s2));
                self.chain_eq(dag, s_comm, s12)
            } else {
                None
            };
            let add_n = dag.alu_val(Width::W64, AluOp::Add, x, ix);
            let av0 = dag.addr_val(Some(x), Some(ix), 1, 0, u64::MAX);
            let w_av0 = dag.addr_offset(av0, disp);
            let w_add = dag.addr_offset(add_n, disp);
            let Some(s_add_av0) = self.try_emit(
                dag,
                Constraint::Eq { a: add_n, b: av0 },
                ProofRule::RingAddrId { aux_node: None },
            ) else {
                return;
            };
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
                return;
            };
            let Some(s_w_avpair) = self.try_emit(
                dag,
                Constraint::Eq {
                    a: w_av0,
                    b: av_pair,
                },
                ProofRule::RingAddrId { aux_node: None },
            ) else {
                return;
            };
            let Some(eq_avpair_wadd) = self
                .chain_eq(dag, Some(s_w_cong), Some(s_w_avpair))
                .and_then(|s| self.emit_eq_sym(dag, s))
            else {
                return;
            };
            let Some(eq_snode_wadd) = self.chain_eq(dag, s_to_avpair, Some(eq_avpair_wadd)) else {
                return;
            };
            let c_w = match c1 {
                Constraint::Ult { a, b } => {
                    if a == s_node {
                        Constraint::Ult { a: w_add, b }
                    } else {
                        Constraint::Ult { a, b: w_add }
                    }
                }
                Constraint::Ule { a, b } => {
                    if a == s_node {
                        Constraint::Ule { a: w_add, b }
                    } else {
                        Constraint::Ule { a, b: w_add }
                    }
                }
                _ => return,
            };
            let Some(p_w) = self.try_emit(
                dag,
                c_w,
                ProofRule::SubstConstraint {
                    c_idx: p_idx,
                    eq_idx: eq_snode_wadd,
                },
            ) else {
                return;
            };
            (add_n, p_w)
        } else {
            (x, p_idx)
        };
        if lo > 0 {
            let lo_n = dag.const_u64(lo);
            let _ = self.try_emit(
                dag,
                Constraint::Ule { a: lo_n, b: x },
                ProofRule::AddSubOrder {
                    p1: eff_p_idx,
                    p2: None,
                    p3: None,
                },
            );
        }
        if hi_m1 < u64::MAX {
            let hi_n = dag.const_u64(hi_m1);
            let _ = self.try_emit(
                dag,
                Constraint::Ule { a: x, b: hi_n },
                ProofRule::AddSubOrder {
                    p1: eff_p_idx,
                    p2: None,
                    p3: None,
                },
            );
        }
    }
    pub(super) fn derive_from_eq_or_ne(
        &mut self,
        dag: &mut SymDag,
        p_idx: u16,
        is_eq: bool,
        a: u16,
        b: u16,
    ) {
        if a == b {
            return;
        }
        let rule = ProofRule::SubEqAddIff { p_idx };
        let na = dag.nodes.get(a as usize).copied();
        let nb = dag.nodes.get(b as usize).copied();
        // `SetccVal(Sym(cn)) == 0/1` or `!= 0/1` -> `FlagEq(cn, ...)`
        if let (
            Some(SymNode::SetccVal {
                cond: AbsFlagPub::Sym(cn),
            }),
            Some(SymNode::Const(cv)),
        ) = (na, nb)
        {
            if cv == 0 || cv == 1 {
                let target_val = if is_eq { cv == 1 } else { cv == 0 };
                let _ = self.try_emit(
                    dag,
                    Constraint::FlagEq {
                        flag_node: cn,
                        val: target_val,
                    },
                    ProofRule::FlagBridge {
                        p_idx: Some(p_idx),
                        ule_a: None,
                        ule_b: None,
                    },
                );
            }
        }
        // `Eq(v, Const(k))` (`k >= 1`): substitute `v -> Const(k)` into any existing
        // `Ule(Add(x, v), ub)` + `NoOverflowAdd(x, v)` to emit `Ule(Add(x, k), ub)`,
        // `NoOverflowAdd(x, k)`, and `Ult(x, ub)`.
        if is_eq {
            let vc_opt = match (na, nb) {
                (Some(SymNode::Var(_)), Some(SymNode::Const(k))) if k >= 1 => {
                    Some((a, b, k, p_idx))
                }
                (Some(SymNode::Const(k)), Some(SymNode::Var(_))) if k >= 1 => {
                    self.emit_eq_sym(dag, p_idx).map(|s| (b, a, k, s))
                }
                _ => None,
            };
            if let Some((v_n, ck_n, _k, eq_v_ck)) = vc_opt {
                let const_0 = dag.const_u64(0);
                let hits: Vec<(u16, u16, u16, u16, bool)> = self
                    .steps
                    .iter()
                    .enumerate()
                    .filter_map(|(si, st)| {
                        if let Constraint::Ule { a: lhs, b: ub } = st.out {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Add,
                                w: Width::W64,
                                a: ax,
                                b: ay,
                                cf_in: AbsFlagPub::Const(false),
                            }) = dag.nodes.get(lhs as usize).copied()
                            {
                                if ay == v_n {
                                    return Some((si as u16, lhs, ax, ub, false));
                                } else if ax == v_n {
                                    return Some((si as u16, lhs, ay, ub, true));
                                }
                            }
                        }
                        None
                    })
                    .collect();
                for (ule_si, lhs, x_n, ub, v_first) in hits {
                    let sum_xk = if v_first {
                        dag.alu_val(Width::W64, AluOp::Add, ck_n, x_n)
                    } else {
                        dag.alu_val(Width::W64, AluOp::Add, x_n, ck_n)
                    };
                    let rx = self.emit_eq_refl(dag, x_n);
                    let (eq1, eq2) = if v_first {
                        (Some(eq_v_ck), Some(rx))
                    } else {
                        (Some(rx), Some(eq_v_ck))
                    };
                    if let Some(eq_sum) = self.try_emit(
                        dag,
                        Constraint::Eq { a: lhs, b: sum_xk },
                        ProofRule::Congruence {
                            eq1,
                            eq2,
                            eq3: None,
                            feq: None,
                        },
                    ) {
                        if let Some(u_xk_ub) = self.try_emit(
                            dag,
                            Constraint::Ule { a: sum_xk, b: ub },
                            ProofRule::SubstConstraint {
                                c_idx: ule_si,
                                eq_idx: eq_sum,
                            },
                        ) {
                            let no_ovf_xv = self
                                .find_step(&Constraint::NoOverflowAdd { a: x_n, b: v_n })
                                .or_else(|| {
                                    self.find_step(&Constraint::NoOverflowAdd { a: v_n, b: x_n })
                                        .and_then(|s| {
                                            self.try_emit(
                                                dag,
                                                Constraint::NoOverflowAdd { a: x_n, b: v_n },
                                                ProofRule::OverflowAndRegion {
                                                    p1: s,
                                                    p2: None,
                                                    p3: None,
                                                    p4: None,
                                                },
                                            )
                                        })
                                });
                            if let Some(no_ovf_xv) = no_ovf_xv {
                                if let Some(no_ovf_xk) = self.try_emit(
                                    dag,
                                    Constraint::NoOverflowAdd { a: x_n, b: ck_n },
                                    ProofRule::SubstConstraint {
                                        c_idx: no_ovf_xv,
                                        eq_idx: eq_v_ck,
                                    },
                                ) {
                                    let sum_x_ck = dag.alu_val(Width::W64, AluOp::Add, x_n, ck_n);
                                    let u_xck_ub = if sum_x_ck == sum_xk {
                                        Some(u_xk_ub)
                                    } else {
                                        self.prove_eq(dag, sum_xk, sum_x_ck).and_then(|eq_c| {
                                            self.try_emit(
                                                dag,
                                                Constraint::Ule { a: sum_x_ck, b: ub },
                                                ProofRule::SubstConstraint {
                                                    c_idx: u_xk_ub,
                                                    eq_idx: eq_c,
                                                },
                                            )
                                        })
                                    };
                                    if let Some(u_xck_ub) = u_xck_ub {
                                        if let Some(ult_0_k) = self.try_emit(
                                            dag,
                                            Constraint::Ult {
                                                a: const_0,
                                                b: ck_n,
                                            },
                                            ProofRule::EvalConst {
                                                eq1: None,
                                                eq2: None,
                                                eq3: None,
                                            },
                                        ) {
                                            if let Some(ult_x_sum) = self.try_emit(
                                                dag,
                                                Constraint::Ult {
                                                    a: x_n,
                                                    b: sum_x_ck,
                                                },
                                                ProofRule::AddSubOrder {
                                                    p1: no_ovf_xk,
                                                    p2: Some(ult_0_k),
                                                    p3: None,
                                                },
                                            ) {
                                                let _ = self.try_emit(
                                                    dag,
                                                    Constraint::Ult { a: x_n, b: ub },
                                                    ProofRule::OrderBasic {
                                                        p1: Some(ult_x_sum),
                                                        p2: Some(u_xck_ub),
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
        // Neg(x) == Neg(y) -> x == y
        if let (
            Some(SymNode::UnaryVal {
                un_op: UnaryOp::Neg,
                w: Width::W64,
                a: x,
            }),
            Some(SymNode::UnaryVal {
                un_op: UnaryOp::Neg,
                w: Width::W64,
                a: y,
            }),
        ) = (na, nb)
        {
            let c = if is_eq {
                Constraint::Eq { a: x, b: y }
            } else {
                Constraint::Ne { a: x, b: y }
            };
            let _ = self.try_emit(dag, c, rule);
        }
        // (x - y) == k -> x == y + k
        if let Some(SymNode::AluVal {
            bin_op: AluOp::Sub,
            w: Width::W64,
            a: x,
            b: y,
            cf_in: AbsFlagPub::Const(false),
        }) = na
        {
            let rhs = dag.alu_val(Width::W64, AluOp::Add, y, b);
            let c = if is_eq {
                Constraint::Eq { a: x, b: rhs }
            } else {
                Constraint::Ne { a: x, b: rhs }
            };
            if let Some(s_eq) = self.try_emit(dag, c, rule) {
                if is_eq {
                    let _ = self.emit_eq_sym(dag, s_eq);
                    if self
                        .find_step(&Constraint::NoOverflowAdd { a: y, b })
                        .is_none()
                    {
                        let ule_yx_opt = self
                            .find_step(&Constraint::Ule { a: y, b: x })
                            .or_else(|| self.prove_ule_depth(dag, y, x, 1));
                        if let Some(ule_yx) = ule_yx_opt {
                            if let Some(no_ovf_sub) = self.try_emit(
                                dag,
                                Constraint::NoOverflowAdd { a: y, b: a },
                                ProofRule::AddSubOrder {
                                    p1: ule_yx,
                                    p2: None,
                                    p3: None,
                                },
                            ) {
                                let _ = self.try_emit(
                                    dag,
                                    Constraint::NoOverflowAdd { a: y, b },
                                    ProofRule::SubstConstraint {
                                        c_idx: no_ovf_sub,
                                        eq_idx: p_idx,
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
        // (-y) + x == k or x + (-y) == k -> x == y + k (via AluVal or AddrVal)
        let add_pair = match na {
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: lhs_a,
                b: lhs_b,
                cf_in: AbsFlagPub::Const(false),
            }) => Some((lhs_a, lhs_b, 0u64)),
            Some(SymNode::AddrVal {
                base: Some(lhs_a),
                index: Some(lhs_b),
                scale: 1,
                disp,
                mask: u64::MAX,
            }) => Some((lhs_a, lhs_b, disp)),
            _ => None,
        };
        if let Some((lhs_a, lhs_b, disp)) = add_pair {
            for (neg_cand, other_x) in [(lhs_a, lhs_b), (lhs_b, lhs_a)] {
                if let Some(SymNode::UnaryVal {
                    un_op: UnaryOp::Neg,
                    w: Width::W64,
                    a: y,
                }) = dag.nodes.get(neg_cand as usize).copied()
                {
                    if disp == 0 {
                        let rhs = dag.alu_val(Width::W64, AluOp::Add, y, b);
                        let c = if is_eq {
                            Constraint::Eq { a: other_x, b: rhs }
                        } else {
                            Constraint::Ne { a: other_x, b: rhs }
                        };
                        let _ = self.try_emit(dag, c, rule);
                    } else {
                        let n0 = dag.addr_val(Some(neg_cand), Some(other_x), 1, 0, u64::MAX);
                        let n1 = dag.addr_offset(n0, disp);
                        let n_sum = dag.alu_val(Width::W64, AluOp::Add, neg_cand, other_x);
                        let n_sum_av = dag.addr_offset(n_sum, disp);
                        let d_n = dag.const_u64(disp);
                        let n_add_d = dag.alu_val(Width::W64, AluOp::Add, n_sum, d_n);
                        let ox_add_d = dag.alu_val(Width::W64, AluOp::Add, other_x, d_n);
                        let add_neg = dag.alu_val(Width::W64, AluOp::Add, neg_cand, ox_add_d);
                        let eq1 = self
                            .try_emit(
                                dag,
                                Constraint::Eq { a: n1, b: a },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                            .and_then(|s| self.emit_eq_sym(dag, s));
                        let eq2 = self
                            .try_emit(
                                dag,
                                Constraint::Eq { a: n_sum, b: n0 },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                            .and_then(|s| self.emit_eq_sym(dag, s))
                            .and_then(|s_sum| {
                                self.try_emit(
                                    dag,
                                    Constraint::Eq { a: n1, b: n_sum_av },
                                    ProofRule::Congruence {
                                        eq1: Some(s_sum),
                                        eq2: None,
                                        eq3: None,
                                        feq: None,
                                    },
                                )
                            });
                        let eq3 = self
                            .try_emit(
                                dag,
                                Constraint::Eq {
                                    a: n_add_d,
                                    b: n_sum_av,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                            .and_then(|s| self.emit_eq_sym(dag, s));
                        let eq4 = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: n_add_d,
                                b: add_neg,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        );
                        let eq_12 = eq1
                            .zip(eq2)
                            .and_then(|(s1, s2)| self.chain_eq(dag, Some(s1), Some(s2)));
                        let eq_34 = eq3
                            .zip(eq4)
                            .and_then(|(s3, s4)| self.chain_eq(dag, Some(s3), Some(s4)));
                        if let Some(eq_a) = eq_12
                            .zip(eq_34)
                            .and_then(|(l, r)| self.chain_eq(dag, Some(l), Some(r)))
                        {
                            let c_add = if is_eq {
                                Constraint::Eq { a: add_neg, b }
                            } else {
                                Constraint::Ne { a: add_neg, b }
                            };
                            if let Some(s_add) = self.try_emit(
                                dag,
                                c_add,
                                ProofRule::SubstConstraint {
                                    c_idx: p_idx,
                                    eq_idx: eq_a,
                                },
                            ) {
                                let rhs = dag.alu_val(Width::W64, AluOp::Add, y, b);
                                let c = if is_eq {
                                    Constraint::Eq {
                                        a: ox_add_d,
                                        b: rhs,
                                    }
                                } else {
                                    Constraint::Ne {
                                        a: ox_add_d,
                                        b: rhs,
                                    }
                                };
                                let _ =
                                    self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: s_add });
                            }
                        }
                    }
                }
            }
        }

        // Also normalize both sides of Eq/Ne via SubstConstraint, and cancel shared AddrVal offsets.
        let (ca, eq_a) = self.normalize_node(dag, a);
        let (cb, eq_b) = self.normalize_node(dag, b);
        let norm_step = if ca != a || cb != b {
            self.transport_binary_constraint(dag, p_idx, a, ca, eq_a, b, cb, eq_b, |x, y| {
                if is_eq {
                    Constraint::Eq { a: x, b: y }
                } else {
                    Constraint::Ne { a: x, b: y }
                }
            })
        } else {
            Some(p_idx)
        };
        if let Some(ns) = norm_step {
            let ca_is_neg = matches!(
                dag.nodes.get(ca as usize).copied(),
                Some(SymNode::UnaryVal {
                    un_op: UnaryOp::Neg,
                    w: Width::W64,
                    ..
                })
            );
            let cb_is_neg = matches!(
                dag.nodes.get(cb as usize).copied(),
                Some(SymNode::UnaryVal {
                    un_op: UnaryOp::Neg,
                    w: Width::W64,
                    ..
                })
            );
            if ca_is_neg || cb_is_neg {
                if let (Some((ia, neg_ia, eq_ca_neg)), Some((ib, neg_ib, eq_cb_neg))) =
                    (self.as_neg64_arg(dag, ca), self.as_neg64_arg(dag, cb))
                {
                    if let Some(neg_step) = self.transport_binary_constraint(
                        dag,
                        ns,
                        ca,
                        neg_ia,
                        eq_ca_neg,
                        cb,
                        neg_ib,
                        eq_cb_neg,
                        |x, y| {
                            if is_eq {
                                Constraint::Eq { a: x, b: y }
                            } else {
                                Constraint::Ne { a: x, b: y }
                            }
                        },
                    ) {
                        let c_unneg = if is_eq {
                            Constraint::Eq { a: ia, b: ib }
                        } else {
                            Constraint::Ne { a: ia, b: ib }
                        };
                        let _ =
                            self.try_emit(dag, c_unneg, ProofRule::SubEqAddIff { p_idx: neg_step });
                    }
                }
            }
            if let (
                Some(SymNode::AddrVal {
                    base: Some(u1),
                    index: None,
                    disp: d1,
                    mask: u64::MAX,
                    ..
                }),
                Some(SymNode::AddrVal {
                    base: Some(u2),
                    index: None,
                    disp: d2,
                    mask: u64::MAX,
                    ..
                }),
            ) = (
                dag.nodes.get(ca as usize).copied(),
                dag.nodes.get(cb as usize).copied(),
            ) {
                if d1 == d2 {
                    let c = if is_eq {
                        Constraint::Eq { a: u1, b: u2 }
                    } else {
                        Constraint::Ne { a: u1, b: u2 }
                    };
                    let _ = self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: ns });
                } else {
                    let diff12 = d1.wrapping_sub(d2);
                    let diff21 = d2.wrapping_sub(d1);
                    if diff12 > 0 && diff12 < (1u64 << 62) {
                        let u1_rem = dag.addr_offset(u1, diff12);
                        let u1_split = dag.addr_offset(u1_rem, d2);
                        if let Some(eq_split) = self.prove_eq(dag, ca, u1_split) {
                            if let Some(ns2) = self.try_emit(
                                dag,
                                if is_eq {
                                    Constraint::Eq { a: u1_split, b: cb }
                                } else {
                                    Constraint::Ne { a: u1_split, b: cb }
                                },
                                ProofRule::SubstConstraint {
                                    c_idx: ns,
                                    eq_idx: eq_split,
                                },
                            ) {
                                let c = if is_eq {
                                    Constraint::Eq { a: u1_rem, b: u2 }
                                } else {
                                    Constraint::Ne { a: u1_rem, b: u2 }
                                };
                                let _ =
                                    self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: ns2 });
                            }
                        }
                    } else if diff21 > 0 && diff21 < (1u64 << 62) {
                        let u2_rem = dag.addr_offset(u2, diff21);
                        let u2_split = dag.addr_offset(u2_rem, d1);
                        if let Some(eq_split) = self.prove_eq(dag, cb, u2_split) {
                            if let Some(ns2) = self.try_emit(
                                dag,
                                if is_eq {
                                    Constraint::Eq { a: ca, b: u2_split }
                                } else {
                                    Constraint::Ne { a: ca, b: u2_split }
                                },
                                ProofRule::SubstConstraint {
                                    c_idx: ns,
                                    eq_idx: eq_split,
                                },
                            ) {
                                let c = if is_eq {
                                    Constraint::Eq { a: u1, b: u2_rem }
                                } else {
                                    Constraint::Ne { a: u1, b: u2_rem }
                                };
                                let _ =
                                    self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: ns2 });
                            }
                        }
                    }
                }
            } else if let (
                Some(SymNode::AddrVal {
                    base: Some(u1),
                    index: None,
                    disp: d1,
                    mask: u64::MAX,
                    ..
                }),
                Some(SymNode::Const(c2)),
            ) = (
                dag.nodes.get(ca as usize).copied(),
                dag.nodes.get(cb as usize).copied(),
            ) {
                if d1 != 0 {
                    let c_rem = c2.wrapping_sub(d1);
                    let c_rem_n = dag.const_u64(c_rem);
                    let c_split = dag.addr_offset(c_rem_n, d1);
                    if let Some(eq_split) = self.prove_eq(dag, cb, c_split) {
                        if let Some(ns2) = self.try_emit(
                            dag,
                            if is_eq {
                                Constraint::Eq { a: ca, b: c_split }
                            } else {
                                Constraint::Ne { a: ca, b: c_split }
                            },
                            ProofRule::SubstConstraint {
                                c_idx: ns,
                                eq_idx: eq_split,
                            },
                        ) {
                            let c = if is_eq {
                                Constraint::Eq { a: u1, b: c_rem_n }
                            } else {
                                Constraint::Ne { a: u1, b: c_rem_n }
                            };
                            if let Some(s_rem) =
                                self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: ns2 })
                            {
                                if matches!(
                                    dag.nodes.get(u1 as usize).copied(),
                                    Some(SymNode::UnaryVal {
                                        un_op: UnaryOp::Neg,
                                        w: Width::W64,
                                        ..
                                    })
                                ) {
                                    if let (Some((ia, neg_ia, eq_u1)), Some((ib, neg_ib, eq_cr))) = (
                                        self.as_neg64_arg(dag, u1),
                                        self.as_neg64_arg(dag, c_rem_n),
                                    ) {
                                        if let Some(neg_step) = self.transport_binary_constraint(
                                            dag,
                                            s_rem,
                                            u1,
                                            neg_ia,
                                            eq_u1,
                                            c_rem_n,
                                            neg_ib,
                                            eq_cr,
                                            |x, y| {
                                                if is_eq {
                                                    Constraint::Eq { a: x, b: y }
                                                } else {
                                                    Constraint::Ne { a: x, b: y }
                                                }
                                            },
                                        ) {
                                            let c_unneg = if is_eq {
                                                Constraint::Eq { a: ia, b: ib }
                                            } else {
                                                Constraint::Ne { a: ia, b: ib }
                                            };
                                            let _ = self.try_emit(
                                                dag,
                                                c_unneg,
                                                ProofRule::SubEqAddIff { p_idx: neg_step },
                                            );
                                        }
                                    }
                                } else if let Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: sub_a,
                                    b: sub_b,
                                    cf_in: AbsFlagPub::Const(false),
                                }) = dag.nodes.get(u1 as usize).copied()
                                {
                                    self.derive_sub_const_rem_eq_ne(
                                        dag, s_rem, sub_a, sub_b, c_rem_n, is_eq,
                                    );
                                }
                            }
                        }
                    }
                }
            } else if let (
                Some(SymNode::Const(c1)),
                Some(SymNode::AddrVal {
                    base: Some(u2),
                    index: None,
                    disp: d2,
                    mask: u64::MAX,
                    ..
                }),
            ) = (
                dag.nodes.get(ca as usize).copied(),
                dag.nodes.get(cb as usize).copied(),
            ) {
                if d2 != 0 {
                    let c_rem = c1.wrapping_sub(d2);
                    let c_rem_n = dag.const_u64(c_rem);
                    let c_split = dag.addr_offset(c_rem_n, d2);
                    if let Some(eq_split) = self.prove_eq(dag, ca, c_split) {
                        if let Some(ns2) = self.try_emit(
                            dag,
                            if is_eq {
                                Constraint::Eq { a: c_split, b: cb }
                            } else {
                                Constraint::Ne { a: c_split, b: cb }
                            },
                            ProofRule::SubstConstraint {
                                c_idx: ns,
                                eq_idx: eq_split,
                            },
                        ) {
                            let c = if is_eq {
                                Constraint::Eq { a: c_rem_n, b: u2 }
                            } else {
                                Constraint::Ne { a: c_rem_n, b: u2 }
                            };
                            if let Some(s_rem) =
                                self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: ns2 })
                            {
                                if matches!(
                                    dag.nodes.get(u2 as usize).copied(),
                                    Some(SymNode::UnaryVal {
                                        un_op: UnaryOp::Neg,
                                        w: Width::W64,
                                        ..
                                    })
                                ) {
                                    if let (Some((ia, neg_ia, eq_cr)), Some((ib, neg_ib, eq_u2))) = (
                                        self.as_neg64_arg(dag, c_rem_n),
                                        self.as_neg64_arg(dag, u2),
                                    ) {
                                        if let Some(neg_step) = self.transport_binary_constraint(
                                            dag,
                                            s_rem,
                                            c_rem_n,
                                            neg_ia,
                                            eq_cr,
                                            u2,
                                            neg_ib,
                                            eq_u2,
                                            |x, y| {
                                                if is_eq {
                                                    Constraint::Eq { a: x, b: y }
                                                } else {
                                                    Constraint::Ne { a: x, b: y }
                                                }
                                            },
                                        ) {
                                            let c_unneg = if is_eq {
                                                Constraint::Eq { a: ia, b: ib }
                                            } else {
                                                Constraint::Ne { a: ia, b: ib }
                                            };
                                            let _ = self.try_emit(
                                                dag,
                                                c_unneg,
                                                ProofRule::SubEqAddIff { p_idx: neg_step },
                                            );
                                        }
                                    }
                                } else if let Some(SymNode::AluVal {
                                    bin_op: AluOp::Sub,
                                    w: Width::W64,
                                    a: sub_a,
                                    b: sub_b,
                                    cf_in: AbsFlagPub::Const(false),
                                }) = dag.nodes.get(u2 as usize).copied()
                                {
                                    if !is_eq && dag.const_of(sub_a).is_some() {
                                        if let Some(s_rem_flip) = self.try_emit(
                                            dag,
                                            Constraint::Ne { a: u2, b: c_rem_n },
                                            ProofRule::NeSym { idx: s_rem },
                                        ) {
                                            self.derive_sub_const_rem_eq_ne(
                                                dag, s_rem_flip, sub_a, sub_b, c_rem_n, is_eq,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Some((lhs_a, lhs_b, disp)) = match dag.nodes.get(ca as usize).copied() {
                Some(SymNode::AddrVal {
                    base: Some(lhs_a),
                    index: Some(lhs_b),
                    scale: 1,
                    disp,
                    mask: u64::MAX,
                }) => Some((lhs_a, lhs_b, disp)),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: lhs_a,
                    b: lhs_b,
                    cf_in: AbsFlagPub::Const(false),
                }) if !is_eq && dag.const_of(cb).is_some() => Some((lhs_a, lhs_b, 0u64)),
                _ => None,
            } {
                self.derive_addr_add_neg_sub_eq_ne(dag, ca, cb, lhs_a, lhs_b, disp, ns, is_eq);
            }
            if let (Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: a1,
                b: a2,
                cf_in: AbsFlagPub::Const(false),
            }),) = (dag.nodes.get(ca as usize).copied(),)
            {
                let b_add = match dag.nodes.get(cb as usize).copied() {
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: b1,
                        b: b2,
                        cf_in: AbsFlagPub::Const(false),
                    }) => Some((cb, b1, b2, ns)),
                    Some(SymNode::AddrVal {
                        base: Some(b1),
                        index: None,
                        disp: d2,
                        mask: u64::MAX,
                        ..
                    }) => {
                        let d2_n = dag.const_u64(d2);
                        let cb_add = dag.alu_val(Width::W64, AluOp::Add, b1, d2_n);
                        self.prove_eq(dag, cb, cb_add).and_then(|eq_b| {
                            let c_sub = if is_eq {
                                Constraint::Eq { a: ca, b: cb_add }
                            } else {
                                Constraint::Ne { a: ca, b: cb_add }
                            };
                            self.try_emit(
                                dag,
                                c_sub,
                                ProofRule::SubstConstraint {
                                    c_idx: ns,
                                    eq_idx: eq_b,
                                },
                            )
                            .map(|ns2| (cb_add, b1, d2_n, ns2))
                        })
                    }
                    _ => None,
                };
                if let Some((_cb_add, b1, b2, ns_use)) = b_add {
                    let pair = if a1 == b1 {
                        Some((a2, b2))
                    } else if a1 == b2 {
                        Some((a2, b1))
                    } else if a2 == b1 {
                        Some((a1, b2))
                    } else if a2 == b2 {
                        Some((a1, b1))
                    } else {
                        None
                    };
                    if let Some((oa, ob)) = pair {
                        let c = if is_eq {
                            Constraint::Eq { a: oa, b: ob }
                        } else {
                            Constraint::Ne { a: oa, b: ob }
                        };
                        let _ = self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: ns_use });
                    }
                }
            }
            if !is_eq {
                let peel_mul_k = |dag: &mut SymDag, n: u16| -> Option<(u16, u16, u64)> {
                    match dag.nodes.get(n as usize).copied()? {
                        SymNode::MulLo {
                            w: Width::W64,
                            a: x,
                            b: kn,
                            ..
                        } => {
                            let k = dag.const_of(kn)?;
                            if k >= 2 { Some((x, kn, k)) } else { None }
                        }
                        SymNode::AddrVal {
                            base: None,
                            index: Some(x),
                            scale,
                            disp: 0,
                            mask: u64::MAX,
                        } if scale >= 2 => {
                            let k = scale as u64;
                            let kn = dag.const_u64(k);
                            Some((x, kn, k))
                        }
                        SymNode::AddrVal {
                            base: Some(m),
                            index: None,
                            disp,
                            mask: u64::MAX,
                            ..
                        } if disp >= 2 => {
                            if let Some(SymNode::MulLo {
                                w: Width::W64,
                                a: x,
                                b: kn,
                                ..
                            }) = dag.nodes.get(m as usize).copied()
                            {
                                if dag.const_of(kn) == Some(disp) {
                                    let xp1 = dag.addr_offset(x, 1);
                                    return Some((xp1, kn, disp));
                                }
                            }
                            None
                        }
                        SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: p,
                            b: q,
                            cf_in: AbsFlagPub::Const(false),
                        } => {
                            let (m, d) = match (dag.const_of(p), dag.const_of(q)) {
                                (None, Some(c)) if c >= 2 => (p, c),
                                (Some(c), None) if c >= 2 => (q, c),
                                _ => return None,
                            };
                            if let Some(SymNode::MulLo {
                                w: Width::W64,
                                a: x,
                                b: kn,
                                ..
                            }) = dag.nodes.get(m as usize).copied()
                            {
                                if dag.const_of(kn) == Some(d) {
                                    let xp1 = dag.addr_offset(x, 1);
                                    return Some((xp1, kn, d));
                                }
                            }
                            None
                        }
                        SymNode::AluVal {
                            bin_op: AluOp::And,
                            w: Width::W64 | Width::W32,
                            a: p,
                            b: q,
                            cf_in: AbsFlagPub::Const(false),
                        } => {
                            let (x, m) = match (dag.const_of(p), dag.const_of(q)) {
                                (None, Some(c)) => (p, c),
                                (Some(c), None) => (q, c),
                                _ => return None,
                            };
                            let inv = if matches!(
                                dag.nodes[n as usize],
                                SymNode::AluVal { w: Width::W32, .. }
                            ) || m <= 0xffff_ffffu64
                            {
                                (!m) & 0xffff_ffffu64
                            } else {
                                !m
                            };
                            if inv >= 1 && inv <= 7 && (inv + 1).is_power_of_two() {
                                let k = inv + 1;
                                let sh = k.trailing_zeros() as u64;
                                let sh_n = dag.const_u64(sh);
                                let shr_n = dag.shift_val(Width::W64, ShiftOp::Shr, x, sh_n);
                                let kn = dag.const_u64(k);
                                return Some((shr_n, kn, k));
                            }
                            None
                        }
                        _ => None,
                    }
                };
                let p1 = peel_mul_k(dag, ca);
                let p2 = peel_mul_k(dag, cb);
                let mul_pair = match (p1, p2) {
                    (Some((x1, kn1, k1)), Some((x2, _, k2))) if k1 == k2 => Some((x1, x2, kn1)),
                    (Some((x1, kn1, k1)), None) => dag.const_of(cb).and_then(|c| {
                        if c % k1 == 0 {
                            Some((x1, dag.const_u64(c / k1), kn1))
                        } else {
                            None
                        }
                    }),
                    (None, Some((x2, kn2, k2))) => dag.const_of(ca).and_then(|c| {
                        if c % k2 == 0 {
                            Some((dag.const_u64(c / k2), x2, kn2))
                        } else {
                            None
                        }
                    }),
                    _ => None,
                };
                if let Some((x1, x2, kn1)) = mul_pair {
                    if x1 != x2 {
                        let m1 = dag.mul_lo(Width::W64, false, x1, kn1);
                        let m2 = dag.mul_lo(Width::W64, false, x2, kn1);
                        let eq1 = if ca == m1 {
                            None
                        } else {
                            self.prove_eq(dag, ca, m1)
                        };
                        let eq2 = if cb == m2 {
                            None
                        } else {
                            self.prove_eq(dag, cb, m2)
                        };
                        if (ca == m1 || eq1.is_some()) && (cb == m2 || eq2.is_some()) {
                            if let Some(ne_m) = self.transport_binary_constraint(
                                dag,
                                ns,
                                ca,
                                m1,
                                eq1,
                                cb,
                                m2,
                                eq2,
                                |u, v| Constraint::Ne { a: u, b: v },
                            ) {
                                let _ = self.try_emit(
                                    dag,
                                    Constraint::Ne { a: x1, b: x2 },
                                    ProofRule::BitwiseShiftMul {
                                        p1: Some(ne_m),
                                        p2: None,
                                    },
                                );
                                let _ = self.try_emit(
                                    dag,
                                    Constraint::Ne { a: x2, b: x1 },
                                    ProofRule::BitwiseShiftMul {
                                        p1: Some(ne_m),
                                        p2: None,
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    #[inline(never)]
    fn derive_sub_const_rem_eq_ne(
        &mut self,
        dag: &mut SymDag,
        s_rem: u16,
        sub_a: u16,
        sub_b: u16,
        c_rem_n: u16,
        is_eq: bool,
    ) {
        if is_eq || dag.const_of(sub_a).is_none() {
            return;
        }
        let rhs_add = dag.alu_val(Width::W64, AluOp::Add, sub_b, c_rem_n);
        let c_sa = if is_eq {
            Constraint::Eq {
                a: sub_a,
                b: rhs_add,
            }
        } else {
            Constraint::Ne {
                a: sub_a,
                b: rhs_add,
            }
        };
        if let Some(s_sa) = self.try_emit(dag, c_sa, ProofRule::SubEqAddIff { p_idx: s_rem }) {
            let (c_rhs, eq_rhs) = self.normalize_node(dag, rhs_add);
            if let Some(s_sa_norm) = self.transport_binary_constraint(
                dag,
                s_sa,
                sub_a,
                sub_a,
                None,
                rhs_add,
                c_rhs,
                eq_rhs,
                |x, y| {
                    if is_eq {
                        Constraint::Eq { a: x, b: y }
                    } else {
                        Constraint::Ne { a: x, b: y }
                    }
                },
            ) {
                if let (
                    Some(ca_val),
                    Some(SymNode::AddrVal {
                        base: Some(ub),
                        index: None,
                        disp: dr,
                        mask: u64::MAX,
                        ..
                    }),
                ) = (dag.const_of(sub_a), dag.nodes.get(c_rhs as usize).copied())
                {
                    if dr != 0 {
                        let c_fin = ca_val.wrapping_sub(dr);
                        let c_fin_n = dag.const_u64(c_fin);
                        let c_split2 = dag.addr_offset(c_fin_n, dr);
                        if let Some(eq_sp2) = self.prove_eq(dag, sub_a, c_split2) {
                            let c_sp2 = if is_eq {
                                Constraint::Eq {
                                    a: c_split2,
                                    b: c_rhs,
                                }
                            } else {
                                Constraint::Ne {
                                    a: c_split2,
                                    b: c_rhs,
                                }
                            };
                            if let Some(s_sp2) = self.try_emit(
                                dag,
                                c_sp2,
                                ProofRule::SubstConstraint {
                                    c_idx: s_sa_norm,
                                    eq_idx: eq_sp2,
                                },
                            ) {
                                let c_fin_rel = if is_eq {
                                    Constraint::Eq { a: c_fin_n, b: ub }
                                } else {
                                    Constraint::Ne { a: c_fin_n, b: ub }
                                };
                                let _ = self.try_emit(
                                    dag,
                                    c_fin_rel,
                                    ProofRule::SubEqAddIff { p_idx: s_sp2 },
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn derive_addr_add_neg_sub_eq_ne(
        &mut self,
        dag: &mut SymDag,
        ca: u16,
        cb: u16,
        lhs_a: u16,
        lhs_b: u16,
        disp: u64,
        ns: u16,
        is_eq: bool,
    ) {
        // Normalized `AddrVal(Neg(y) | Sub(u, y), x, 1, disp) ==/!= cb` or
        // `Add(Neg(y) | Sub(u, y), x) ==/!= cb` (e.g. `(-len) + i + (-1479) != -1480`
        // or `(3 - limit) + (i + 1) != 4`): move `-y` to RHS -> `x + disp [ + u ] ==/!= y + cb`,
        // normalize, and cancel shared wrapping displacement.
        for (neg_cand, other_x) in [(lhs_a, lhs_b), (lhs_b, lhs_a)] {
            let moved_opt = match dag.nodes.get(neg_cand as usize).copied() {
                Some(SymNode::UnaryVal {
                    un_op: UnaryOp::Neg,
                    w: Width::W64,
                    a: y,
                }) => {
                    if disp == 0 {
                        let rhs = dag.alu_val(Width::W64, AluOp::Add, y, cb);
                        let c = if is_eq {
                            Constraint::Eq { a: other_x, b: rhs }
                        } else {
                            Constraint::Ne { a: other_x, b: rhs }
                        };
                        self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: ns })
                            .map(|s| (other_x, rhs, s))
                    } else {
                        let n0 = dag.addr_val(Some(neg_cand), Some(other_x), 1, 0, u64::MAX);
                        let n1 = dag.addr_offset(n0, disp);
                        let n_sum = dag.alu_val(Width::W64, AluOp::Add, neg_cand, other_x);
                        let n_sum_av = dag.addr_offset(n_sum, disp);
                        let d_n = dag.const_u64(disp);
                        let n_add_d = dag.alu_val(Width::W64, AluOp::Add, n_sum, d_n);
                        let ox_add_d = dag.alu_val(Width::W64, AluOp::Add, other_x, d_n);
                        let add_neg = dag.alu_val(Width::W64, AluOp::Add, neg_cand, ox_add_d);
                        let eq_a = self.prove_eq(dag, ca, add_neg).or_else(|| {
                            let eq1 = self
                                .try_emit(
                                    dag,
                                    Constraint::Eq { a: n1, b: ca },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|s| self.emit_eq_sym(dag, s));
                            let eq2 = self
                                .try_emit(
                                    dag,
                                    Constraint::Eq { a: n_sum, b: n0 },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|s| self.emit_eq_sym(dag, s))
                                .and_then(|s_sum| {
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq { a: n1, b: n_sum_av },
                                        ProofRule::Congruence {
                                            eq1: Some(s_sum),
                                            eq2: None,
                                            eq3: None,
                                            feq: None,
                                        },
                                    )
                                });
                            let eq3 = self
                                .try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: n_add_d,
                                        b: n_sum_av,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|s| self.emit_eq_sym(dag, s));
                            let eq4 = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: n_add_d,
                                    b: add_neg,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            );
                            let eq_12 = eq1
                                .zip(eq2)
                                .and_then(|(s1, s2)| self.chain_eq(dag, Some(s1), Some(s2)));
                            let eq_34 = eq3
                                .zip(eq4)
                                .and_then(|(s3, s4)| self.chain_eq(dag, Some(s3), Some(s4)));
                            eq_12
                                .zip(eq_34)
                                .and_then(|(l, r)| self.chain_eq(dag, Some(l), Some(r)))
                        });
                        eq_a.and_then(|eq_a| {
                            let c_add = if is_eq {
                                Constraint::Eq { a: add_neg, b: cb }
                            } else {
                                Constraint::Ne { a: add_neg, b: cb }
                            };
                            let s_add = self.try_emit(
                                dag,
                                c_add,
                                ProofRule::SubstConstraint {
                                    c_idx: ns,
                                    eq_idx: eq_a,
                                },
                            )?;
                            let rhs = dag.alu_val(Width::W64, AluOp::Add, y, cb);
                            let c = if is_eq {
                                Constraint::Eq {
                                    a: ox_add_d,
                                    b: rhs,
                                }
                            } else {
                                Constraint::Ne {
                                    a: ox_add_d,
                                    b: rhs,
                                }
                            };
                            self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: s_add })
                                .map(|s| (ox_add_d, rhs, s))
                        })
                    }
                }
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    a: sub_u,
                    b: sub_y,
                    cf_in: AbsFlagPub::Const(false),
                }) if !is_eq && dag.const_of(sub_u).is_some() && dag.const_of(cb).is_some() => {
                    let (other_d, eq_ca_add) = if disp == 0 {
                        let add_x_sub = dag.alu_val(Width::W64, AluOp::Add, other_x, neg_cand);
                        let sub_plus_x = dag.alu_val(Width::W64, AluOp::Add, neg_cand, other_x);
                        let eq = if ca == add_x_sub {
                            Some(self.emit_eq_refl(dag, ca))
                        } else if ca == sub_plus_x {
                            self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: ca,
                                    b: add_x_sub,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            )
                        } else {
                            self.prove_eq(dag, ca, add_x_sub).or_else(|| {
                                let e1 = self.prove_eq(dag, ca, sub_plus_x)?;
                                let e2 = self.try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: sub_plus_x,
                                        b: add_x_sub,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )?;
                                self.chain_eq(dag, Some(e1), Some(e2))
                            })
                        };
                        (other_x, eq)
                    } else {
                        let n0 = dag.addr_val(Some(neg_cand), Some(other_x), 1, 0, u64::MAX);
                        let n1 = dag.addr_offset(n0, disp);
                        let n_sum = dag.alu_val(Width::W64, AluOp::Add, neg_cand, other_x);
                        let n_sum_av = dag.addr_offset(n_sum, disp);
                        let d_n = dag.const_u64(disp);
                        let n_add_d = dag.alu_val(Width::W64, AluOp::Add, n_sum, d_n);
                        let ox_add_d = dag.alu_val(Width::W64, AluOp::Add, other_x, d_n);
                        let add_neg = dag.alu_val(Width::W64, AluOp::Add, neg_cand, ox_add_d);
                        let add_x_sub = dag.alu_val(Width::W64, AluOp::Add, ox_add_d, neg_cand);
                        let eq_a = self.prove_eq(dag, ca, add_neg).or_else(|| {
                            let eq1 = self
                                .try_emit(
                                    dag,
                                    Constraint::Eq { a: n1, b: ca },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|s| self.emit_eq_sym(dag, s));
                            let eq2 = self
                                .try_emit(
                                    dag,
                                    Constraint::Eq { a: n_sum, b: n0 },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|s| self.emit_eq_sym(dag, s))
                                .and_then(|s_sum| {
                                    self.try_emit(
                                        dag,
                                        Constraint::Eq { a: n1, b: n_sum_av },
                                        ProofRule::Congruence {
                                            eq1: Some(s_sum),
                                            eq2: None,
                                            eq3: None,
                                            feq: None,
                                        },
                                    )
                                });
                            let eq3 = self
                                .try_emit(
                                    dag,
                                    Constraint::Eq {
                                        a: n_add_d,
                                        b: n_sum_av,
                                    },
                                    ProofRule::RingAddrId { aux_node: None },
                                )
                                .and_then(|s| self.emit_eq_sym(dag, s));
                            let eq4 = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: n_add_d,
                                    b: add_neg,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            );
                            let eq_12 = eq1
                                .zip(eq2)
                                .and_then(|(s1, s2)| self.chain_eq(dag, Some(s1), Some(s2)));
                            let eq_34 = eq3
                                .zip(eq4)
                                .and_then(|(s3, s4)| self.chain_eq(dag, Some(s3), Some(s4)));
                            eq_12
                                .zip(eq_34)
                                .and_then(|(l, r)| self.chain_eq(dag, Some(l), Some(r)))
                        });
                        let eq_comm = self.try_emit(
                            dag,
                            Constraint::Eq {
                                a: add_neg,
                                b: add_x_sub,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        );
                        (ox_add_d, self.chain_eq(dag, eq_a, eq_comm))
                    };
                    let add_x_sub = dag.alu_val(Width::W64, AluOp::Add, other_d, neg_cand);
                    let add_x_u = dag.alu_val(Width::W64, AluOp::Add, other_d, sub_u);
                    let sub_form = dag.alu_val(Width::W64, AluOp::Sub, add_x_u, sub_y);
                    let eq_add_sub = self
                        .try_emit(
                            dag,
                            Constraint::Eq {
                                a: sub_form,
                                b: add_x_sub,
                            },
                            ProofRule::RingAddrId { aux_node: None },
                        )
                        .and_then(|s| self.emit_eq_sym(dag, s));
                    eq_ca_add
                        .zip(eq_add_sub)
                        .and_then(|(e1, e2)| self.chain_eq(dag, Some(e1), Some(e2)))
                        .and_then(|eq_ca_sub| {
                            let c_sub = if is_eq {
                                Constraint::Eq { a: sub_form, b: cb }
                            } else {
                                Constraint::Ne { a: sub_form, b: cb }
                            };
                            let s_sub = self.try_emit(
                                dag,
                                c_sub,
                                ProofRule::SubstConstraint {
                                    c_idx: ns,
                                    eq_idx: eq_ca_sub,
                                },
                            )?;
                            let rhs = dag.alu_val(Width::W64, AluOp::Add, sub_y, cb);
                            let c = if is_eq {
                                Constraint::Eq { a: add_x_u, b: rhs }
                            } else {
                                Constraint::Ne { a: add_x_u, b: rhs }
                            };
                            self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: s_sub })
                                .map(|s| (add_x_u, rhs, s))
                        })
                }
                _ => None,
            };
            if let Some((lhs_m, rhs_m, s_m)) = moved_opt {
                let (cm_a, eq_ma) = self.normalize_node(dag, lhs_m);
                let (cm_b, eq_mb) = self.normalize_node(dag, rhs_m);
                if let Some(s_mn) = self.transport_binary_constraint(
                    dag,
                    s_m,
                    lhs_m,
                    cm_a,
                    eq_ma,
                    rhs_m,
                    cm_b,
                    eq_mb,
                    |x, y| {
                        if is_eq {
                            Constraint::Eq { a: x, b: y }
                        } else {
                            Constraint::Ne { a: x, b: y }
                        }
                    },
                ) {
                    if let (
                        Some(SymNode::AddrVal {
                            base: Some(u1),
                            index: None,
                            disp: d1,
                            mask: u64::MAX,
                            ..
                        }),
                        Some(SymNode::AddrVal {
                            base: Some(u2),
                            index: None,
                            disp: d2,
                            mask: u64::MAX,
                            ..
                        }),
                    ) = (
                        dag.nodes.get(cm_a as usize).copied(),
                        dag.nodes.get(cm_b as usize).copied(),
                    ) {
                        if d1 == d2 {
                            let c = if is_eq {
                                Constraint::Eq { a: u1, b: u2 }
                            } else {
                                Constraint::Ne { a: u1, b: u2 }
                            };
                            let _ = self.try_emit(dag, c, ProofRule::SubEqAddIff { p_idx: s_mn });
                        } else {
                            let diff12 = d1.wrapping_sub(d2);
                            let diff21 = d2.wrapping_sub(d1);
                            if diff12 > 0 && diff12 < (1u64 << 62) {
                                let u1_rem = dag.addr_offset(u1, diff12);
                                let u1_split = dag.addr_offset(u1_rem, d2);
                                if let Some(eq_sp) = self.prove_eq(dag, cm_a, u1_split) {
                                    if let Some(s2) = self.try_emit(
                                        dag,
                                        if is_eq {
                                            Constraint::Eq {
                                                a: u1_split,
                                                b: cm_b,
                                            }
                                        } else {
                                            Constraint::Ne {
                                                a: u1_split,
                                                b: cm_b,
                                            }
                                        },
                                        ProofRule::SubstConstraint {
                                            c_idx: s_mn,
                                            eq_idx: eq_sp,
                                        },
                                    ) {
                                        let c = if is_eq {
                                            Constraint::Eq { a: u1_rem, b: u2 }
                                        } else {
                                            Constraint::Ne { a: u1_rem, b: u2 }
                                        };
                                        let _ = self.try_emit(
                                            dag,
                                            c,
                                            ProofRule::SubEqAddIff { p_idx: s2 },
                                        );
                                    }
                                }
                            } else if diff21 > 0 && diff21 < (1u64 << 62) {
                                let u2_rem = dag.addr_offset(u2, diff21);
                                let u2_split = dag.addr_offset(u2_rem, d1);
                                if let Some(eq_sp) = self.prove_eq(dag, cm_b, u2_split) {
                                    if let Some(s2) = self.try_emit(
                                        dag,
                                        if is_eq {
                                            Constraint::Eq {
                                                a: cm_a,
                                                b: u2_split,
                                            }
                                        } else {
                                            Constraint::Ne {
                                                a: cm_a,
                                                b: u2_split,
                                            }
                                        },
                                        ProofRule::SubstConstraint {
                                            c_idx: s_mn,
                                            eq_idx: eq_sp,
                                        },
                                    ) {
                                        let c = if is_eq {
                                            Constraint::Eq { a: u1, b: u2_rem }
                                        } else {
                                            Constraint::Ne { a: u1, b: u2_rem }
                                        };
                                        let _ = self.try_emit(
                                            dag,
                                            c,
                                            ProofRule::SubEqAddIff { p_idx: s2 },
                                        );
                                    }
                                }
                                // Also emit shifted `+1` form `Eq/Ne(u1 + 1, u2 + (diff21 + 1))`
                                // by cancelling `d1 - 1`, which pairs directly with `Ule(u1 + 1, u2 + c)`!
                                if !is_eq && diff21 < (1u64 << 32) {
                                    let k_c = d1.wrapping_sub(1);
                                    let u1_p1 = dag.addr_offset(u1, 1);
                                    let u2_p1 = dag.addr_offset(u2, diff21 + 1);
                                    let u1_sp = dag.addr_offset(u1_p1, k_c);
                                    let u2_sp = dag.addr_offset(u2_p1, k_c);
                                    if let (Some(eq1), Some(eq2)) = (
                                        self.prove_eq(dag, cm_a, u1_sp),
                                        self.prove_eq(dag, cm_b, u2_sp),
                                    ) {
                                        if let Some(s_sp) = self.transport_binary_constraint(
                                            dag,
                                            s_mn,
                                            cm_a,
                                            u1_sp,
                                            Some(eq1),
                                            cm_b,
                                            u2_sp,
                                            Some(eq2),
                                            |x, y| Constraint::Ne { a: x, b: y },
                                        ) {
                                            let _ = self.try_emit(
                                                dag,
                                                Constraint::Ne { a: u1_p1, b: u2_p1 },
                                                ProofRule::SubEqAddIff { p_idx: s_sp },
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
    pub(super) fn prove_ule_shallow(&mut self, dag: &mut SymDag, a: u16, b: u16) -> Option<u16> {
        let target = Constraint::Ule { a, b };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        if let Some(s) = self.try_emit(
            dag,
            target,
            ProofRule::BitwiseShiftMul { p1: None, p2: None },
        ) {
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
        if let Some(s) = self.prove_ule_for_norm(dag, a, b) {
            return Some(s);
        }
        if let Some(cb) = dag.const_of(b) {
            if self.tight_const_max_of(dag, a).is_some_and(|ma| ma <= cb) {
                let (s0, n0) = (self.steps.len(), dag.nodes.len());
                if let Some(s) = self.prove_ule_depth(dag, a, b, 1) {
                    return Some(s);
                }
                self.rollback_to(dag, s0, n0);
            }
        }
        None
    }
}
