//! Strict unsigned less-than (`Ult`) proof search.

use super::FxHashMap;
use super::{ProofCtx, SymDag, prof};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

/// Pure structural helper: if `lhs` and `rhs` are equal up to a nonnegative constant
/// displacement `d` (peeling up to `rem_depth` nested `W64 Add` / `AddrVal` layers),
/// returns `Some(d)` such that `lhs == rhs + d` (mod 2^64).
pub(super) fn const_add_diff_rec(dag: &SymDag, lhs: u16, rhs: u16, rem_depth: u8) -> Option<u64> {
    if lhs == rhs {
        return Some(0);
    }
    let (bl, dl) = dag.as_base_plus_disp(lhs);
    let (br, dr) = dag.as_base_plus_disp(rhs);
    if bl == br {
        return dl.checked_sub(dr);
    }
    if rem_depth == 0 {
        return None;
    }
    if bl != lhs || br != rhs {
        if let Some(inner) = const_add_diff_rec(dag, bl, br, rem_depth - 1) {
            return inner.checked_add(dl).and_then(|v| v.checked_sub(dr));
        }
        if dl > dr {
            if let Some(inner_neg) = const_add_diff_rec(dag, br, bl, rem_depth - 1) {
                return dl.checked_sub(dr)?.checked_sub(inner_neg);
            }
        }
        return None;
    }
    if let (
        Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: lx,
            b: ly,
            cf_in: AbsFlagPub::Const(false),
        }),
        Some(SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: rx,
            b: ry,
            cf_in: AbsFlagPub::Const(false),
        }),
    ) = (
        dag.nodes.get(lhs as usize).copied(),
        dag.nodes.get(rhs as usize).copied(),
    ) {
        for (la, lb, ra, rb) in [(lx, ly, rx, ry), (ly, lx, rx, ry)] {
            if la == ra {
                if let Some(d) = const_add_diff_rec(dag, lb, rb, rem_depth - 1) {
                    return Some(d);
                }
            } else if lb == rb {
                if let Some(d) = const_add_diff_rec(dag, la, ra, rem_depth - 1) {
                    return Some(d);
                }
            }
        }
    }
    None
}

impl ProofCtx {
    pub fn prove_ult(&mut self, dag: &mut SymDag, a: u16, b: u16) -> Option<u16> {
        let _g = prof::Guard::new(&prof::ULT_NS, &prof::ULT_CNT);
        self.prove_ult_depth(dag, a, b, 4)
    }
    pub fn prove_ult_depth(&mut self, dag: &mut SymDag, a: u16, b: u16, depth: u8) -> Option<u16> {
        if let Some(s) = self.find_step(&Constraint::Ult { a, b }) {
            return Some(s);
        }
        if self.steps.len() >= 15_500 {
            return None;
        }
        let key = (2u8, a, b);
        let d = depth;
        if let Some(&(ep, fd)) = self.fail_cache.get(&key) {
            if ep == self.fail_epoch() && d <= fd {
                return None;
            }
        }
        if self.active_goals.contains(&key) {
            return None;
        }
        self.active_goals.push(key);
        let n0 = dag.nodes.len();
        let s0 = self.steps.len();
        let res = self.prove_ult_depth_inner(dag, a, b, depth);
        self.active_goals.pop();
        if res.is_none() {
            if (self.active_goals.is_empty()
                || self.steps.len() > s0 + 64
                || dag.nodes.len() > n0 + 64)
                && (self.steps.len() > s0 || dag.nodes.len() > n0)
            {
                self.rollback_to(dag, s0, n0);
            }
            self.fail_cache.insert(key, (self.fail_epoch(), d));
        }
        res
    }
    fn try_prove_shr_scaled_ult(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        if depth == 0 {
            return None;
        }
        let target = Constraint::Ult { a, b };
        // Direct form 1: `AddrVal(None, Some(x), s, disp)` (`s in {2,4,8}`, `disp < s`) < `b`
        // from `x < (b >> k)`.
        match dag.nodes.get(a as usize).copied() {
            Some(SymNode::AddrVal {
                base: None,
                index: Some(x),
                scale,
                disp,
                mask: u64::MAX,
            }) if matches!(scale, 2 | 4 | 8) && disp < (scale as u64) => {
                let k = scale.trailing_zeros() as u64;
                let ck = dag.const_u64(k);
                let shr_n = dag.shift_val(Width::W64, ShiftOp::Shr, b, ck);
                if let Some(u_x) = self.prove_ult_depth(dag, x, shr_n, depth - 1) {
                    if let Some(res) = self.try_emit(
                        dag,
                        target,
                        ProofRule::BitwiseShiftMul {
                            p1: Some(u_x),
                            p2: None,
                        },
                    ) {
                        return Some(res);
                    }
                }
            }
            Some(SymNode::MulLo {
                w: Width::W64,
                a: x,
                b: k_n,
                ..
            }) => {
                if let Some(sc) = dag.const_of(k_n) {
                    if matches!(sc, 2 | 4 | 8) {
                        let k = sc.trailing_zeros() as u64;
                        if let Some(ck) = dag.find(SymNode::Const(k)) {
                            if let Some(shr_n) = dag.find(SymNode::ShiftVal {
                                sh_op: ShiftOp::Shr,
                                w: Width::W64,
                                a: b,
                                cnt: ck,
                            }) {
                                if let Some(u_x) = self.prove_ult_depth(dag, x, shr_n, depth - 1) {
                                    let av = dag.addr_val(None, Some(x), sc as u8, 0, u64::MAX);
                                    if let (Some(u_av), Some(eq_av)) = (
                                        self.try_emit(
                                            dag,
                                            Constraint::Ult { a: av, b },
                                            ProofRule::BitwiseShiftMul {
                                                p1: Some(u_x),
                                                p2: None,
                                            },
                                        ),
                                        self.try_emit(
                                            dag,
                                            Constraint::Eq { a: av, b: a },
                                            ProofRule::RingAddrId { aux_node: None },
                                        ),
                                    ) {
                                        if let Some(res) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::SubstConstraint {
                                                c_idx: u_av,
                                                eq_idx: eq_av,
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
            Some(SymNode::ShiftVal {
                sh_op: ShiftOp::Shl,
                w: Width::W64,
                a: x,
                cnt,
            }) => {
                if let Some(k) = dag.const_of(cnt) {
                    if (1..=3).contains(&k) {
                        let ck = dag.const_u64(k);
                        let shr_n = dag.shift_val(Width::W64, ShiftOp::Shr, b, ck);
                        if let Some(u_x) = self.prove_ult_depth(dag, x, shr_n, depth - 1) {
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::BitwiseShiftMul {
                                    p1: Some(u_x),
                                    p2: None,
                                },
                            ) {
                                return Some(res);
                            }
                        }
                    }
                }
            }
            Some(SymNode::Const(c)) if c < 65536 => {
                let shr_n_opt = dag
                    .find(SymNode::Const(1))
                    .and_then(|c1| {
                        dag.find(SymNode::ShiftVal {
                            sh_op: ShiftOp::Shr,
                            w: Width::W64,
                            a: b,
                            cnt: c1,
                        })
                    })
                    .or_else(|| {
                        if matches!(
                            dag.nodes.get(b as usize),
                            Some(
                                SymNode::ShiftVal {
                                    sh_op: ShiftOp::Shl,
                                    ..
                                } | SymNode::MulLo { .. }
                                    | SymNode::AddrVal {
                                        scale: 2 | 4 | 8,
                                        ..
                                    }
                            )
                        ) {
                            let c1 = dag.const_u64(1);
                            Some(dag.shift_val(Width::W64, ShiftOp::Shr, b, c1))
                        } else {
                            None
                        }
                    });
                if let Some(shr_n) = shr_n_opt {
                    let q = dag.const_u64(c >> 1);
                    let d = c & 1;
                    if let Some(u_q) = self.prove_ult_depth(dag, q, shr_n, depth - 1) {
                        let av = dag.addr_val(None, Some(q), 2, d, u64::MAX);
                        if let Some(u_av) = self.try_emit(
                            dag,
                            Constraint::Ult { a: av, b },
                            ProofRule::BitwiseShiftMul {
                                p1: Some(u_q),
                                p2: None,
                            },
                        ) {
                            if let Some(eq_av) = self.try_emit(
                                dag,
                                Constraint::Eq { a: av, b: a },
                                ProofRule::EvalConst {
                                    eq1: None,
                                    eq2: None,
                                    eq3: None,
                                },
                            ) {
                                if let Some(res) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::SubstConstraint {
                                        c_idx: u_av,
                                        eq_idx: eq_av,
                                    },
                                ) {
                                    return Some(res);
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        // Factored scale-2 form: `a == AddrVal(None, Some(q), 2, d)` (`d < 2`) with `q < (b >> 1)`.
        // Covers `(x << 3) + 2*v + d == 2*(4*x + v) + d < b` (and `x << 3 == 2*(4*x) < b`).
        let half_term = |dag: &mut SymDag, node: u16| -> Option<u16> {
            match dag.nodes.get(node as usize).copied() {
                Some(SymNode::AddrVal {
                    base: None,
                    index: Some(x),
                    scale: 2,
                    disp: 0,
                    mask: u64::MAX,
                }) => Some(x),
                Some(SymNode::AddrVal {
                    base: None,
                    index: Some(x),
                    scale: 4,
                    disp: 0,
                    mask: u64::MAX,
                }) => Some(dag.addr_val(None, Some(x), 2, 0, u64::MAX)),
                Some(SymNode::AddrVal {
                    base: None,
                    index: Some(x),
                    scale: 8,
                    disp: 0,
                    mask: u64::MAX,
                }) => Some(dag.addr_val(None, Some(x), 4, 0, u64::MAX)),
                Some(SymNode::ShiftVal {
                    sh_op: ShiftOp::Shl,
                    w: Width::W64,
                    a: x,
                    cnt,
                }) => match dag.const_of(cnt) {
                    Some(1) => Some(x),
                    Some(2) => Some(dag.addr_val(None, Some(x), 2, 0, u64::MAX)),
                    Some(3) => Some(dag.addr_val(None, Some(x), 4, 0, u64::MAX)),
                    _ => None,
                },
                Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64,
                    a: x,
                    b: m,
                    cf_in: AbsFlagPub::Const(false),
                }) => match dag.const_of(m) {
                    Some(0xffff_ffff_ffff_fffe) => {
                        let c1 = dag.const_u64(1);
                        Some(dag.shift_val(Width::W64, ShiftOp::Shr, x, c1))
                    }
                    Some(0xffff_ffff_ffff_fffc) => {
                        let c2 = dag.const_u64(2);
                        let s = dag.shift_val(Width::W64, ShiftOp::Shr, x, c2);
                        Some(dag.addr_val(None, Some(s), 2, 0, u64::MAX))
                    }
                    Some(0xffff_ffff_ffff_fff8) => {
                        let c3 = dag.const_u64(3);
                        let s = dag.shift_val(Width::W64, ShiftOp::Shr, x, c3);
                        Some(dag.addr_val(None, Some(s), 4, 0, u64::MAX))
                    }
                    _ => None,
                },
                Some(SymNode::MulLo {
                    w: Width::W64,
                    a: x,
                    b: k_n,
                    ..
                }) => match dag.const_of(k_n) {
                    Some(2) => Some(x),
                    Some(4) => Some(dag.addr_val(None, Some(x), 2, 0, u64::MAX)),
                    Some(8) => Some(dag.addr_val(None, Some(x), 4, 0, u64::MAX)),
                    _ => None,
                },
                _ => None,
            }
        };
        let (core_a, d_a) = match dag.nodes.get(a as usize).copied() {
            Some(SymNode::AddrVal {
                base: Some(inner),
                index: None,
                scale: 1,
                disp,
                mask: u64::MAX,
            }) if disp < 2 => (inner, disp),
            _ => (a, 0u64),
        };
        let (q_opt, d_eff, base0_a_opt) = match dag.nodes.get(core_a as usize).copied() {
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: p1,
                b: p2,
                cf_in: AbsFlagPub::Const(false),
            }) => {
                let (p1_in, d1) = match dag.nodes.get(p1 as usize).copied() {
                    Some(SymNode::AddrVal {
                        base: Some(inner),
                        index: None,
                        scale: 1,
                        disp,
                        mask: u64::MAX,
                    }) if d_a == 0 && disp < 2 => (inner, disp),
                    _ => (p1, 0u64),
                };
                let (p2_in, d2) = match dag.nodes.get(p2 as usize).copied() {
                    Some(SymNode::AddrVal {
                        base: Some(inner),
                        index: None,
                        scale: 1,
                        disp,
                        mask: u64::MAX,
                    }) if d_a == 0 && d1 == 0 && disp < 2 => (inner, disp),
                    _ => (p2, 0u64),
                };
                let d_tot = d_a + d1 + d2;
                if d_tot < 2 {
                    if let (Some(q1), Some(q2)) = (half_term(dag, p1_in), half_term(dag, p2_in)) {
                        let b0 = if d1 != 0 || d2 != 0 {
                            Some(dag.alu_val(Width::W64, AluOp::Add, p1_in, p2_in))
                        } else {
                            Some(core_a)
                        };
                        (Some(dag.alu_val(Width::W64, AluOp::Add, q1, q2)), d_tot, b0)
                    } else {
                        (None, d_a, None)
                    }
                } else {
                    (None, d_a, None)
                }
            }
            Some(SymNode::AddrVal {
                base: Some(p1),
                index: Some(ix),
                scale: 2,
                disp,
                mask: u64::MAX,
            }) if d_a == 0 && disp < 2 => (
                half_term(dag, p1).map(|q1| dag.alu_val(Width::W64, AluOp::Add, q1, ix)),
                disp,
                None,
            ),
            _ => (half_term(dag, core_a), d_a, Some(core_a)),
        };
        if let Some(q) = q_opt {
            let c1 = dag.const_u64(1);
            let shr1 = dag.shift_val(Width::W64, ShiftOp::Shr, b, c1);
            let q_d = if depth == 1 && self.active_goals.len() < 8 {
                1
            } else {
                depth - 1
            };
            if let Some(u_q) = self.prove_ult_depth(dag, q, shr1, q_d) {
                let scaled_q = dag.addr_val(None, Some(q), 2, d_eff, u64::MAX);
                if let Some(u_sc) = self.try_emit(
                    dag,
                    Constraint::Ult { a: scaled_q, b },
                    ProofRule::BitwiseShiftMul {
                        p1: Some(u_q),
                        p2: None,
                    },
                ) {
                    if scaled_q == a {
                        return Some(u_sc);
                    }
                    if let Some(eq_sq_a) = self.prove_eq(dag, scaled_q, a).or_else(|| {
                        if d_eff == 1 {
                            let b0_a = base0_a_opt?;
                            let scaled_0 = dag.addr_val(None, Some(q), 2, 0, u64::MAX);
                            let wrap_0 = dag.addr_offset(scaled_0, 1);
                            let s_wrap = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: wrap_0,
                                    b: scaled_q,
                                },
                                ProofRule::RingAddrId { aux_node: None },
                            )?;
                            let s_sq_w0 = self.emit_eq_sym(dag, s_wrap)?;
                            let eq_s0_ca = self.prove_eq(dag, scaled_0, b0_a)?;
                            let wrap_b0 = dag.addr_offset(b0_a, 1);
                            let s_cong = self.try_emit(
                                dag,
                                Constraint::Eq {
                                    a: wrap_0,
                                    b: wrap_b0,
                                },
                                ProofRule::Congruence {
                                    eq1: Some(eq_s0_ca),
                                    eq2: None,
                                    eq3: None,
                                    feq: None,
                                },
                            )?;
                            let eq_12 = self.chain_eq(dag, Some(s_sq_w0), Some(s_cong))?;
                            if wrap_b0 == a {
                                Some(eq_12)
                            } else {
                                let eq_wb_a = self.prove_eq(dag, wrap_b0, a)?;
                                self.chain_eq(dag, Some(eq_12), Some(eq_wb_a))
                            }
                        } else {
                            None
                        }
                    }) {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::SubstConstraint {
                                c_idx: u_sc,
                                eq_idx: eq_sq_a,
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
        }
        None
    }
    fn prove_ult_depth_inner(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        depth: u8,
    ) -> Option<u16> {
        let target = Constraint::Ult { a, b };
        if let Some(s) = self.find_step(&target) {
            return Some(s);
        }
        if a == b || dag.const_of(b) == Some(0) {
            return None;
        }
        if let (Some(ca), Some(cb)) = (dag.const_of(a), dag.const_of(b)) {
            if ca >= cb {
                return None;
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
        }
        if depth > 0 {
            if let Some((bx, eq_b_bx)) = self.try_prove_adc_zero_eq(dag, b) {
                if let Some(u_a_bx) = self.prove_ult_depth(dag, a, bx, depth - 1) {
                    if let Some(eq_bx_b) = self.emit_eq_sym(dag, eq_b_bx) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::SubstConstraint {
                                c_idx: u_a_bx,
                                eq_idx: eq_bx_b,
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }
        if let Some(eq_cands) = self.eq_adj.get(&a).cloned() {
            for (ea, eq_step, forward) in eq_cands {
                if let Some(u_ea_b) = self.find_step(&Constraint::Ult { a: ea, b }) {
                    let eq_ea_a = if forward {
                        self.emit_eq_sym(dag, eq_step)
                    } else {
                        Some(eq_step)
                    };
                    if let Some(eq_ea_a) = eq_ea_a {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::SubstConstraint {
                                c_idx: u_ea_b,
                                eq_idx: eq_ea_a,
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
        }
        if let Some(eq_cands) = self.eq_adj.get(&b).cloned() {
            for (eb, eq_step, forward) in eq_cands {
                if let Some(u_a_eb) = self.find_step(&Constraint::Ult { a, b: eb }) {
                    let eq_eb_b = if forward {
                        self.emit_eq_sym(dag, eq_step)
                    } else {
                        Some(eq_step)
                    };
                    if let Some(eq_eb_b) = eq_eb_b {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::SubstConstraint {
                                c_idx: u_a_eb,
                                eq_idx: eq_eb_b,
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
            }
        }
        if depth > 0 {
            if let Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: x,
                b: y,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(a as usize).copied()
            {
                for (p, q) in [(x, y), (y, x)] {
                    if let Some(av) = dag.find(SymNode::AddrVal {
                        base: Some(p),
                        index: Some(q),
                        scale: 1,
                        disp: 0,
                        mask: u64::MAX,
                    }) {
                        if self.ult_by_lhs.contains_key(&av) {
                            if let Some(u_av) = self.prove_ult_depth(dag, av, b, depth - 1) {
                                if let Some(eq_av_a) = self.prove_eq(dag, av, a) {
                                    if let Some(res) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::SubstConstraint {
                                            c_idx: u_av,
                                            eq_idx: eq_av_a,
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
            let sa = self.prove_and_w32_to_w64_eq(dag, a, depth - 1);
            let sb = self.prove_and_w32_to_w64_eq(dag, b, depth - 1);
            if sa.is_some() || sb.is_some() {
                let na = sa.map_or(a, |(n, _)| n);
                let nb = sb.map_or(b, |(n, _)| n);
                if let Some(s_new) = self.prove_ult_depth(dag, na, nb, depth - 1) {
                    let eq_na_a = sa.and_then(|(_, e)| self.emit_eq_sym(dag, e));
                    let eq_nb_b = sb.and_then(|(_, e)| self.emit_eq_sym(dag, e));
                    if let Some(res) = self.transport_binary_constraint(
                        dag,
                        s_new,
                        na,
                        a,
                        eq_na_a,
                        nb,
                        b,
                        eq_nb_b,
                        |x, y| Constraint::Ult { a: x, b: y },
                    ) {
                        return Some(res);
                    }
                }
            }
        }
        let const_0 = dag.const_u64(0);
        if a == const_0 {
            if let Some(ne_s) = self.find_step(&Constraint::Ne { a: b, b: const_0 }) {
                if let Some(s) = self.try_emit(
                    dag,
                    target,
                    ProofRule::OrderBasic {
                        p1: Some(ne_s),
                        p2: None,
                    },
                ) {
                    return Some(s);
                }
            }
            // `Ne(sx, sy)` ==> `Ne(Sub(sx, sy), 0)` ==> `Ult(0, Sub(sx, sy))` via `SubEqAddIff`
            // (e.g. `Sha256::update` checking `buf_len != 64` before `while i != 64 - buf_len`).
            if let Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: sx,
                b: sy,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(b as usize).copied()
            {
                let ne_sx_sy = self
                    .find_step(&Constraint::Ne { a: sx, b: sy })
                    .or_else(|| {
                        let rev = self.find_step(&Constraint::Ne { a: sy, b: sx })?;
                        self.try_emit(
                            dag,
                            Constraint::Ne { a: sx, b: sy },
                            ProofRule::NeSym { idx: rev },
                        )
                    });
                if let Some(ne_xy) = ne_sx_sy {
                    let add_y0 = dag.alu_val(Width::W64, AluOp::Add, sy, const_0);
                    if let Some(eq_add_y) = self.try_emit(
                        dag,
                        Constraint::Eq { a: add_y0, b: sy },
                        ProofRule::RingAddrId { aux_node: None },
                    ) {
                        if let Some(eq_y_add) = self.emit_eq_sym(dag, eq_add_y) {
                            if let Some(ne_x_add) = self.try_emit(
                                dag,
                                Constraint::Ne { a: sx, b: add_y0 },
                                ProofRule::SubstConstraint {
                                    c_idx: ne_xy,
                                    eq_idx: eq_y_add,
                                },
                            ) {
                                if let Some(ne_b_0) = self.try_emit(
                                    dag,
                                    Constraint::Ne { a: b, b: const_0 },
                                    ProofRule::SubEqAddIff { p_idx: ne_x_add },
                                ) {
                                    if let Some(s) = self.try_emit(
                                        dag,
                                        target,
                                        ProofRule::OrderBasic {
                                            p1: Some(ne_b_0),
                                            p2: None,
                                        },
                                    ) {
                                        return Some(s);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(ne_s) = self.find_step(&Constraint::Ne { a, b }).or_else(|| {
            let rev = self.find_step(&Constraint::Ne { a: b, b: a })?;
            self.try_emit(dag, Constraint::Ne { a, b }, ProofRule::NeSym { idx: rev })
        }) {
            if let Some(ule_s) = self.prove_ule_depth(dag, a, b, depth.saturating_sub(1)) {
                if let Some(s) = self.try_emit(
                    dag,
                    target,
                    ProofRule::OrderBasic {
                        p1: Some(ule_s),
                        p2: Some(ne_s),
                    },
                ) {
                    return Some(s);
                }
            }
        }
        // Unrolled `IterCount` loop back-edge: `a = MulLo(v_iter + 1, k)` (`k in 2..=8`)
        // equals the loop's `Ne(rcx_2, b)` exit-guard term (e.g. `Inc(AddrVal(MulLo(v_iter, 2), 1))`)
        // via `RingAddrId`; transport `Ult(other, b)` to `Ult(a, b)`.
        if depth >= 1
            && matches!(
                dag.nodes.get(a as usize),
                Some(SymNode::MulLo {
                    w: Width::W64,
                    a: ma,
                    b: mb,
                    ..
                }) if dag.const_of(*ma).is_some_and(|c| (2..=8).contains(&c))
                    || dag.const_of(*mb).is_some_and(|c| (2..=8).contains(&c))
            )
        {
            let mut ne_others: Vec<u16> = Vec::new();
            for st in &self.steps {
                let other = match st.out {
                    Constraint::Ne { a: nx, b: ny } if ny == b && nx != a => nx,
                    Constraint::Ne { a: nx, b: ny } if nx == b && ny != a => ny,
                    _ => continue,
                };
                if !ne_others.contains(&other) {
                    ne_others.push(other);
                }
            }
            for other in ne_others {
                let (s0, n0) = (self.steps.len(), dag.nodes.len());
                if let Some(eq_oa) = self.prove_eq(dag, other, a) {
                    if let Some(ult_o) = self.prove_ult_depth(dag, other, b, depth) {
                        if let Some(res) = self.try_emit(
                            dag,
                            target,
                            ProofRule::SubstConstraint {
                                c_idx: ult_o,
                                eq_idx: eq_oa,
                            },
                        ) {
                            return Some(res);
                        }
                    }
                }
                self.rollback_to(dag, s0, n0);
            }
        }

        if let Some(res) = self.try_prove_shr_scaled_ult(dag, a, b, depth) {
            return Some(res);
        }

        let (ca, eq_a) = self.normalize_node(dag, a);
        let (cb, eq_b) = self.normalize_node(dag, b);
        if ca == cb || dag.const_of(cb) == Some(0) {
            return None;
        }
        if let (Some(va), Some(vb)) = (dag.const_of(ca), dag.const_of(cb)) {
            if va >= vb {
                return None;
            }
        }
        if ca != a || cb != b {
            if let Some(s_canon) = self.prove_ult_depth(dag, ca, cb, depth) {
                let eq_ca_a = match eq_a {
                    Some(ea) => Some(self.emit_eq_sym(dag, ea)?),
                    None => None,
                };
                let eq_cb_b = match eq_b {
                    Some(eb) => Some(self.emit_eq_sym(dag, eb)?),
                    None => None,
                };
                if let Some(res) = self.transport_binary_constraint(
                    dag,
                    s_canon,
                    ca,
                    a,
                    eq_ca_a,
                    cb,
                    b,
                    eq_cb_b,
                    |x, y| Constraint::Ult { a: x, b: y },
                ) {
                    return Some(res);
                }
            }
            if !self.ult_by_lhs.contains_key(&a)
                && !self.ule_by_lhs.contains_key(&a)
                && !self.eq_adj.contains_key(&a)
            {
                if cb == b
                    && matches!(
                        (dag.nodes.get(a as usize), dag.nodes.get(ca as usize)),
                        (Some(SymNode::UnaryVal { .. }), _)
                            | (Some(SymNode::AddrVal { .. }), Some(SymNode::AddrVal { .. }))
                    )
                {
                    return None;
                }
                if ca != a
                    && cb != b
                    && matches!(
                        dag.nodes.get(a as usize),
                        Some(SymNode::UnaryVal {
                            un_op: uws_x86_ct::isa::model::UnaryOp::Inc,
                            ..
                        })
                    )
                {
                    if self.ult_by_rhs.contains_key(&b)
                        || self.ule_by_rhs.contains_key(&b)
                        || self.eq_adj.contains_key(&b)
                    {
                        if let Some(s_ca_b) = self.prove_ult_depth(dag, ca, b, depth) {
                            if let Some(eq_ca_a) = eq_a.and_then(|ea| self.emit_eq_sym(dag, ea)) {
                                if let Some(res) = self.try_emit(
                                    dag,
                                    target,
                                    ProofRule::SubstConstraint {
                                        c_idx: s_ca_b,
                                        eq_idx: eq_ca_a,
                                    },
                                ) {
                                    return Some(res);
                                }
                            }
                        }
                    }
                    return None;
                }
            }
        }
        if depth == 0 {
            return None;
        }

        if let Some(s) = self.prove_scaled_index_bound(dag, a, b, true, depth) {
            return Some(s);
        }
        if let Some(s) = self.try_prove_const_lt_addr_base_index_disp(dag, a, b, depth) {
            return Some(s);
        }
        if let Some(s) = self.try_prove_add_addr_disp_lt(dag, a, b, depth) {
            return Some(s);
        }
        if let Some(s) = self.try_prove_unrolled_addr_step_ult(dag, a, b, depth) {
            return Some(s);
        }

        if let Some(ca) = dag.const_of(a) {
            if ca > 0 {
                let const_add_opt = match dag.nodes.get(b as usize).copied() {
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: ax,
                        b: ay,
                        cf_in: AbsFlagPub::Const(false),
                    }) => {
                        if dag.const_of(ay).is_some_and(|cy| ca < cy) {
                            Some((ax, ay, ay, true))
                        } else if dag.const_of(ax).is_some_and(|cx| ca < cx) {
                            Some((ax, ay, ax, true))
                        } else {
                            None
                        }
                    }
                    Some(SymNode::AddrVal {
                        base: Some(ax),
                        index: None,
                        disp,
                        mask: u64::MAX,
                        ..
                    }) if disp > ca && disp < (1u64 << 62) => {
                        let d_n = dag.const_u64(disp);
                        Some((ax, d_n, d_n, false))
                    }
                    _ => None,
                };
                if let Some((lhs_n, rhs_n, cy_n, is_alu)) = const_add_opt {
                    if let Some(no_ovf) =
                        self.prove_no_overflow_add_depth(dag, lhs_n, rhs_n, depth - 1)
                    {
                        if let Some(ult_a_cy) = self.try_emit(
                            dag,
                            Constraint::Ult { a, b: cy_n },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ) {
                            let sum_xy = if is_alu {
                                b
                            } else {
                                dag.alu_val(Width::W64, AluOp::Add, lhs_n, rhs_n)
                            };
                            if let Some(ule_cy_sum) = self.try_emit(
                                dag,
                                Constraint::Ule { a: cy_n, b: sum_xy },
                                ProofRule::AddSubOrder {
                                    p1: no_ovf,
                                    p2: None,
                                    p3: None,
                                },
                            ) {
                                if let Some(ult_a_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ult { a, b: sum_xy },
                                    ProofRule::OrderBasic {
                                        p1: Some(ult_a_cy),
                                        p2: Some(ule_cy_sum),
                                    },
                                ) {
                                    if sum_xy == b {
                                        return Some(ult_a_sum);
                                    }
                                    if let Some(eq_sb) = self.prove_eq(dag, sum_xy, b) {
                                        if let Some(res) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::SubstConstraint {
                                                c_idx: ult_a_sum,
                                                eq_idx: eq_sb,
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
        if a == const_0 {
            if let Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a: sub_y,
                b: sub_x,
                cf_in: AbsFlagPub::Const(false),
            }) = dag.nodes.get(b as usize).copied()
            {
                if let Some(ult_xy) = self.prove_ult_depth(dag, sub_x, sub_y, depth - 1) {
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::AddSubOrder {
                            p1: ult_xy,
                            p2: None,
                            p3: None,
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
            let pos_add_opt = match dag.nodes.get(b as usize).copied() {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: ax,
                    b: ay,
                    cf_in: AbsFlagPub::Const(false),
                }) => Some((ax, ay)),
                Some(SymNode::AddrVal {
                    base: Some(ax),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) if disp > 0 && disp < (1u64 << 62) => Some((ax, dag.const_u64(disp))),
                _ => None,
            };
            if let Some((ax, ay)) = pos_add_opt {
                if let Some(ult_0_y) = self.prove_ult_depth(dag, const_0, ay, depth - 1) {
                    if let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, ax, ay, depth - 1) {
                        let sum_xy = dag.alu_val(Width::W64, AluOp::Add, ax, ay);
                        if let Some(ult_x_sum) = self.try_emit(
                            dag,
                            Constraint::Ult { a: ax, b: sum_xy },
                            ProofRule::AddSubOrder {
                                p1: no_ovf,
                                p2: Some(ult_0_y),
                                p3: None,
                            },
                        ) {
                            if let Some(ule_0_x) = self.try_emit(
                                dag,
                                Constraint::Ule { a: const_0, b: ax },
                                ProofRule::OrderBasic { p1: None, p2: None },
                            ) {
                                if let Some(ult_0_sum) = self.try_emit(
                                    dag,
                                    Constraint::Ult {
                                        a: const_0,
                                        b: sum_xy,
                                    },
                                    ProofRule::OrderBasic {
                                        p1: Some(ule_0_x),
                                        p2: Some(ult_x_sum),
                                    },
                                ) {
                                    if sum_xy == b {
                                        return Some(ult_0_sum);
                                    }
                                    if let Some(eq_sb) = self.prove_eq(dag, sum_xy, b) {
                                        if let Some(res) = self.try_emit(
                                            dag,
                                            target,
                                            ProofRule::SubstConstraint {
                                                c_idx: ult_0_sum,
                                                eq_idx: eq_sb,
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

        if let Some(SymNode::DivRem {
            signed: false, div, ..
        }) = dag.nodes.get(a as usize).copied()
        {
            if let Some(u_0_div) = self.prove_ult_depth(dag, const_0, div, depth - 1) {
                if let Some(u_rem_div) = self.try_emit(
                    dag,
                    Constraint::Ult { a, b: div },
                    ProofRule::BitwiseShiftMul {
                        p1: Some(u_0_div),
                        p2: None,
                    },
                ) {
                    if div == b {
                        return Some(u_rem_div);
                    }
                    if let Some(u_div_b) = self.prove_ule_depth(dag, div, b, depth - 1) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(u_rem_div),
                                p2: Some(u_div_b),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }

        if let Some(s) = self.prove_ult_sub_and_disp(dag, a, b, const_0, depth) {
            return Some(s);
        }
        if let Some(s) = self.prove_ult_add_and_mask(dag, a, b, const_0, depth) {
            return Some(s);
        }

        // `Ule(a, cb - 1) && Ult(cb - 1, cb) ==> Ult(a, cb)` for `cb > 0`.
        if let Some(cb) = dag.const_of(b) {
            if cb > 0 {
                let cbm1 = dag.const_u64(cb - 1);
                let ule_s_opt = self
                    .prove_ule_depth(dag, a, cbm1, (depth - 1).min(2))
                    .or_else(|| {
                        if self.tight_const_max_of(dag, a).is_some_and(|ma| ma < cb) {
                            self.prove_ule_const_add_tree(dag, a, cb - 1, 8)
                        } else {
                            None
                        }
                    });
                if let Some(ule_s) = ule_s_opt {
                    if let Some(ult_c) = self.try_emit(
                        dag,
                        Constraint::Ult { a: cbm1, b },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(ule_s),
                                p2: Some(ult_c),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }

        // `Ult(ca, ca + 1) && Ule(ca + 1, b) ==> Ult(ca, b)` for `ca < u64::MAX`.
        if let Some(ca) = dag.const_of(a) {
            if ca < u64::MAX {
                let cap1 = dag.const_u64(ca + 1);
                if let Some(ule_s) = self.prove_ule_depth(dag, cap1, b, (depth - 1).min(2)) {
                    if let Some(ult_c) = self.try_emit(
                        dag,
                        Constraint::Ult { a, b: cap1 },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(ult_c),
                                p2: Some(ule_s),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }

        // `NoOverflowAdd(a, 1) && Ule(a + 1, b) ==> Ult(a, b)`
        if dag.const_of(a).is_none() {
            let const_1 = dag.const_u64(1);
            let a_plus_1 = dag.alu_val(Width::W64, AluOp::Add, a, const_1);
            if let Some(ule_ap1_b) = self.prove_ule_depth(dag, a_plus_1, b, (depth - 1).min(1)) {
                if let Some(no_ovf_a1) =
                    self.prove_no_overflow_add_depth(dag, a, const_1, (depth - 1).min(1))
                {
                    if let Some(ult_0_1) = self.try_emit(
                        dag,
                        Constraint::Ult {
                            a: const_0,
                            b: const_1,
                        },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) {
                        if let Some(ult_a_ap1) = self.try_emit(
                            dag,
                            Constraint::Ult { a, b: a_plus_1 },
                            ProofRule::AddSubOrder {
                                p1: no_ovf_a1,
                                p2: Some(ult_0_1),
                                p3: None,
                            },
                        ) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(ult_a_ap1),
                                    p2: Some(ule_ap1_b),
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
        }

        if let Some(SymNode::Ite { t_val, f_val, .. }) = dag.nodes.get(a as usize).copied() {
            let (first, second, swapped) =
                if dag.const_of(f_val).is_some() && dag.const_of(t_val).is_none() {
                    (f_val, t_val, true)
                } else {
                    (t_val, f_val, false)
                };
            if let Some(sf) = self.prove_ult_depth(dag, first, b, depth - 1) {
                if let Some(ss) = self.prove_ult_depth(dag, second, b, depth - 1) {
                    let (s1, s2) = if swapped { (ss, sf) } else { (sf, ss) };
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::BitwiseShiftMul {
                            p1: Some(s1),
                            p2: Some(s2),
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }
        if let Some(SymNode::Ite { t_val, f_val, .. }) = dag.nodes.get(b as usize).copied() {
            let (first, second, swapped) =
                if dag.const_of(f_val).is_some() && dag.const_of(t_val).is_none() {
                    (f_val, t_val, true)
                } else {
                    (t_val, f_val, false)
                };
            if let Some(sf) = self.prove_ult_depth(dag, a, first, depth - 1) {
                if let Some(ss) = self.prove_ult_depth(dag, a, second, depth - 1) {
                    let (s1, s2) = if swapped { (ss, sf) } else { (sf, ss) };
                    if let Some(s) = self.try_emit(
                        dag,
                        target,
                        ProofRule::BitwiseShiftMul {
                            p1: Some(s1),
                            p2: Some(s2),
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }

        // Fast O(1) constant-separator transitivity:
        // `Ule(a, Const(ca)) && Ule(Const(cb), b) && ca < cb ==> Ult(a, b)`!
        if dag.const_of(a).is_none() && dag.const_of(b).is_none() {
            let mut best_hi: Option<(u64, u16, u16)> = None;
            if let Some(idxs) = self.ule_by_lhs.get(&a) {
                for &si in idxs {
                    if let Constraint::Ule { a: ux, b: cn } = self.steps[si as usize].out {
                        if ux == a {
                            if let Some(cv) = dag.const_of(cn) {
                                if best_hi.is_none_or(|(prev, _, _)| cv < prev) {
                                    best_hi = Some((cv, cn, si));
                                }
                            }
                        }
                    }
                }
            }
            if let Some((ca_v, ca_n, u_a_ca)) = best_hi {
                let mut best_lo: Option<(u64, u16, u16)> = None;
                if let Some(idxs) = self.ule_by_rhs.get(&b) {
                    for &si in idxs {
                        if let Constraint::Ule { a: cn, b: uy } = self.steps[si as usize].out {
                            if uy == b {
                                if let Some(cv) = dag.const_of(cn) {
                                    if cv > ca_v && best_lo.is_none_or(|(prev, _, _)| cv > prev) {
                                        best_lo = Some((cv, cn, si));
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some((_, cb_n, u_cb_b)) = best_lo {
                    if let Some(ult_cc) = self.try_emit(
                        dag,
                        Constraint::Ult { a: ca_n, b: cb_n },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    ) {
                        if let Some(ult_a_cb) = self.try_emit(
                            dag,
                            Constraint::Ult { a, b: cb_n },
                            ProofRule::OrderBasic {
                                p1: Some(u_a_ca),
                                p2: Some(ult_cc),
                            },
                        ) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(ult_a_cb),
                                    p2: Some(u_cb_b),
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
        }
        // Fast O(V + E) 2-state BFS `(node, strict)` over existing `Ule`/`Ult` edges in `self.steps`
        // (including constant comparison `Const(c) <=/< Const(cb)` when `b` is constant).
        {
            let cb_opt = dag.const_of(b);
            let mut visited: FxHashMap<(u16, bool), (u16, bool, u16, bool)> = FxHashMap::default();
            let mut queue: std::collections::VecDeque<(u16, bool)> =
                std::collections::VecDeque::new();
            visited.insert((a, false), (a, false, 0, false));
            queue.push_back((a, false));
            let mut found_end: Option<(u16, bool, bool)> = None; // (end_node, end_strict, need_const_tail)
            'bfs_ult: while let Some((u, strict)) = queue.pop_front() {
                if let Some(idxs) = self.ult_by_lhs.get(&u) {
                    for &si in idxs {
                        if let Constraint::Ult { a: x, b: v } = self.steps[si as usize].out {
                            if x == u && !visited.contains_key(&(v, true)) {
                                visited.insert((v, true), (u, strict, si, true));
                                if v == b {
                                    found_end = Some((v, true, false));
                                    break 'bfs_ult;
                                }
                                if let (Some(cv), Some(cb)) = (dag.const_of(v), cb_opt) {
                                    if cv <= cb {
                                        found_end = Some((v, true, true));
                                        break 'bfs_ult;
                                    }
                                }
                                queue.push_back((v, true));
                            }
                        }
                    }
                }
                if let Some(idxs) = self.ule_by_lhs.get(&u) {
                    for &si in idxs {
                        if let Constraint::Ule { a: x, b: v } = self.steps[si as usize].out {
                            if x == u && !visited.contains_key(&(v, strict)) {
                                visited.insert((v, strict), (u, strict, si, false));
                                if v == b && strict {
                                    found_end = Some((v, true, false));
                                    break 'bfs_ult;
                                }
                                if let (Some(cv), Some(cb)) = (dag.const_of(v), cb_opt) {
                                    if (strict && cv <= cb) || (!strict && cv < cb) {
                                        found_end = Some((v, strict, true));
                                        break 'bfs_ult;
                                    }
                                }
                                queue.push_back((v, strict));
                            }
                        }
                    }
                }
            }
            if let Some((end_n, end_strict, need_const_tail)) = found_end {
                let mut edges: Vec<(u16, u16, u16, bool)> = Vec::new();
                let mut cur = (end_n, end_strict);
                while cur != (a, false) {
                    let (pu, ps, si, edge_is_ult) = visited[&cur];
                    edges.push((pu, cur.0, si, edge_is_ult));
                    cur = (pu, ps);
                }
                edges.reverse();
                let mut acc: Option<(u16, bool)> = None; // (step_idx, acc_is_ult)
                for (_u, v, si, edge_is_ult) in edges {
                    acc = match acc {
                        None => Some((si, edge_is_ult)),
                        Some((prev_s, prev_ult)) => {
                            let new_ult = prev_ult || edge_is_ult;
                            let out_c = if new_ult {
                                Constraint::Ult { a, b: v }
                            } else {
                                Constraint::Ule { a, b: v }
                            };
                            self.try_emit(
                                dag,
                                out_c,
                                ProofRule::OrderBasic {
                                    p1: Some(prev_s),
                                    p2: Some(si),
                                },
                            )
                            .map(|s| (s, new_ult))
                        }
                    };
                    if acc.is_none() {
                        break;
                    }
                }
                if let Some((res_s, res_ult)) = acc {
                    if !need_const_tail && end_n == b && res_ult {
                        return Some(res_s);
                    }
                    if need_const_tail && end_n != b {
                        let tail_c = if res_ult {
                            Constraint::Ule { a: end_n, b }
                        } else {
                            Constraint::Ult { a: end_n, b }
                        };
                        if let Some(s_c) = self.try_emit(
                            dag,
                            tail_c,
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        ) {
                            if let Some(s_fin) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(res_s),
                                    p2: Some(s_c),
                                },
                            ) {
                                return Some(s_fin);
                            }
                        }
                    }
                }
            }
        }
        let ult_hop_d_base = (depth - 1).min(1);
        let ult_lhs_cands: Vec<u16> = self.ult_by_lhs.get(&a).cloned().unwrap_or_default();
        for idx in ult_lhs_cands {
            if let Constraint::Ult { a: x, b: mid } = self.steps[idx as usize].out {
                if x == a && mid != b {
                    let ult_lhs_d = if depth >= 3
                        && matches!(
                            dag.nodes.get(mid as usize),
                            Some(
                                SymNode::MulLo { .. }
                                    | SymNode::ShiftVal { .. }
                                    | SymNode::DivQuot { .. }
                            )
                        )
                        && matches!(
                            dag.nodes.get(b as usize),
                            Some(
                                SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    ..
                                } | SymNode::AddrVal { .. }
                                    | SymNode::MulLo { .. }
                                    | SymNode::ShiftVal { .. }
                            )
                        ) {
                        (depth - 1).min(2)
                    } else {
                        ult_hop_d_base
                    };
                    if let Some(s2) = self.prove_ule_depth(dag, mid, b, ult_lhs_d) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(idx),
                                p2: Some(s2),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }
        let ult_rhs_cands: Vec<u16> = self.ult_by_rhs.get(&b).cloned().unwrap_or_default();
        let b_is_const = dag.const_of(b).is_some();
        let a_root = dag.as_base_plus_disp(a).0;
        for idx in ult_rhs_cands {
            if let Constraint::Ult { a: mid, b: y } = self.steps[idx as usize].out {
                if y == b && mid != a && !(b_is_const && dag.const_of(mid).is_some()) {
                    let rhs_d = if depth >= 3
                        && matches!(
                            dag.nodes.get(mid as usize),
                            Some(SymNode::AddrVal { disp, .. }) if *disp > 0 && *disp < 65536
                        )
                        && matches!(
                            dag.nodes.get(a as usize),
                            Some(
                                SymNode::AddrVal { .. }
                                    | SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        ..
                                    }
                            )
                        )
                        && (!b_is_const || dag.as_base_plus_disp(mid).0 == a_root)
                    {
                        2
                    } else {
                        ult_hop_d_base
                    };
                    if let Some(s1) = self.prove_ule_depth(dag, a, mid, rhs_d) {
                        if let Some(s) = self.try_emit(
                            dag,
                            target,
                            ProofRule::OrderBasic {
                                p1: Some(s1),
                                p2: Some(idx),
                            },
                        ) {
                            return Some(s);
                        }
                    }
                }
            }
        }
        // `Ult(a, mid) && Ule(mid, b) ==> Ult(a, b)` for structured `mid` (e.g. `Shl(DivQuot(...), 2)`
        // in `base64_encode`, where `0 < 4 * ((src_len + 2) / 3) <= out_len`).
        if depth >= 3 && dag.const_of(b).is_none() {
            let ule_rhs_cands: Vec<u16> = self.ule_by_rhs.get(&b).cloned().unwrap_or_default();
            // Dominance pruning for `AddrVal(base, None, 1, d)` (`0 < d < 65536`): when `base` is
            // safely bounded against overflow, keep only the largest `d` per `base` (smaller `d`
            // are strictly dominated; any direct `Ult(a, base + d)` was already found by the BFS).
            let mut max_disp_by_base: FxHashMap<u16, u64> = FxHashMap::default();
            for &idx in &ule_rhs_cands {
                if let Constraint::Ule { a: mid, b: y } = self.steps[idx as usize].out {
                    if y == b {
                        if let Some(SymNode::AddrVal {
                            base: Some(mb),
                            index: None,
                            scale: 1,
                            disp: md,
                            mask: u64::MAX,
                        }) = dag.nodes.get(mid as usize).copied()
                        {
                            if md > 0 && md < 65536 {
                                max_disp_by_base
                                    .entry(mb)
                                    .and_modify(|cur| {
                                        if md > *cur {
                                            *cur = md;
                                        }
                                    })
                                    .or_insert(md);
                            }
                        }
                    }
                }
            }
            let a_is_const = dag.const_of(a).is_some();
            let a_root = dag.as_base_plus_disp(a).0;
            let a_special = a_is_const
                || matches!(
                    dag.nodes.get(a as usize),
                    Some(
                        SymNode::DivRem { .. }
                            | SymNode::AluVal {
                                bin_op: AluOp::Sub | AluOp::And,
                                ..
                            }
                    )
                );
            let a_add_parts = match dag.nodes.get(a_root as usize).copied() {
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
                    mask: u64::MAX,
                    ..
                }) => Some((dag.as_base_plus_disp(ax).0, dag.as_base_plus_disp(ay).0)),
                _ => None,
            };
            for idx in ule_rhs_cands {
                if let Constraint::Ule { a: mid, b: y } = self.steps[idx as usize].out {
                    if y == b && mid != a && mid != b {
                        let Some(mid_nd) = dag.nodes.get(mid as usize).copied() else {
                            continue;
                        };
                        let is_mul_div_sh = matches!(
                            mid_nd,
                            SymNode::ShiftVal { .. }
                                | SymNode::DivQuot { .. }
                                | SymNode::MulLo { .. }
                        );
                        if !is_mul_div_sh
                            && !matches!(mid_nd, SymNode::AluVal { .. } | SymNode::AddrVal { .. })
                        {
                            continue;
                        }
                        if let SymNode::AddrVal {
                            base: Some(mb),
                            index: None,
                            scale: 1,
                            disp: md,
                            mask: u64::MAX,
                        } = mid_nd
                        {
                            if md > 0 && md < 65536 {
                                if let Some(&d_max) = max_disp_by_base.get(&mb) {
                                    if md < d_max
                                        && self
                                            .tight_const_max_of(dag, mb)
                                            .is_some_and(|m| m <= u64::MAX - d_max)
                                    {
                                        continue;
                                    }
                                }
                            }
                        }
                        let a_root_linked = self.ult_by_lhs.get(&a_root).is_some_and(|v| {
                            v.iter().any(|&si| {
                                matches!(
                                    self.steps[si as usize].out,
                                    Constraint::Ult { b: ub, .. } if ub == mid
                                )
                            })
                        }) || self.ule_by_lhs.get(&a_root).is_some_and(|v| {
                            v.iter().any(|&si| {
                                matches!(
                                    self.steps[si as usize].out,
                                    Constraint::Ule { b: ub, .. } if ub == mid
                                )
                            })
                        });
                        let shares_root = if is_mul_div_sh || a_special || a_root_linked {
                            true
                        } else {
                            fn add_tree_shares_root(
                                dag: &SymDag,
                                n: u16,
                                a_root: u16,
                                a_add_parts: Option<(u16, u16)>,
                                rem: u8,
                            ) -> bool {
                                let r = dag.as_base_plus_disp(n).0;
                                if r == a_root
                                    || a_add_parts.is_some_and(|(ax, ay)| r == ax || r == ay)
                                {
                                    return true;
                                }
                                if rem == 0 {
                                    return false;
                                }
                                match dag.nodes.get(r as usize).copied() {
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Sub, ..
                                    }) => true,
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Add,
                                        w: Width::W64,
                                        a: mx,
                                        b: my,
                                        cf_in: AbsFlagPub::Const(false),
                                    })
                                    | Some(SymNode::AddrVal {
                                        base: Some(mx),
                                        index: Some(my),
                                        scale: 1,
                                        mask: u64::MAX,
                                        ..
                                    }) => {
                                        add_tree_shares_root(dag, mx, a_root, a_add_parts, rem - 1)
                                            || add_tree_shares_root(
                                                dag,
                                                my,
                                                a_root,
                                                a_add_parts,
                                                rem - 1,
                                            )
                                    }
                                    _ => false,
                                }
                            }
                            add_tree_shares_root(dag, mid, a_root, a_add_parts, 16)
                                || self.eq_adj.get(&mid).is_some_and(|nbs| {
                                    nbs.iter().any(|&(nb, _, _)| {
                                        add_tree_shares_root(dag, nb, a_root, a_add_parts, 16)
                                    })
                                })
                        };
                        let mid_d = if shares_root { (depth - 1).min(2) } else { 1 };
                        if let Some(s1) = self.prove_ult_depth(dag, a, mid, mid_d) {
                            if let Some(s) = self.try_emit(
                                dag,
                                target,
                                ProofRule::OrderBasic {
                                    p1: Some(s1),
                                    p2: Some(idx),
                                },
                            ) {
                                return Some(s);
                            }
                        }
                    }
                }
            }
        }
        if depth > 0 {
            let direct_ne_of =
                |ctx: &mut ProofCtx, dag: &mut SymDag, x: u16, y: u16| -> Option<u16> {
                    ctx.find_step(&Constraint::Ne { a: x, b: y }).or_else(|| {
                        let rev = ctx.find_step(&Constraint::Ne { a: y, b: x })?;
                        ctx.try_emit(
                            dag,
                            Constraint::Ne { a: x, b: y },
                            ProofRule::NeSym { idx: rev },
                        )
                    })
                };
            let ne_opt = direct_ne_of(self, dag, a, b).or_else(|| {
                let (ca, eq_a) = self.normalize_node(dag, a);
                let (cb, eq_b) = self.normalize_node(dag, b);
                if ca == a && cb == b {
                    return None;
                }
                let ne_c = direct_ne_of(self, dag, ca, cb)?;
                let eq_ca_a = eq_a.and_then(|s| self.emit_eq_sym(dag, s));
                let eq_cb_b = eq_b.and_then(|s| self.emit_eq_sym(dag, s));
                self.transport_binary_constraint(
                    dag,
                    ne_c,
                    ca,
                    a,
                    eq_ca_a,
                    cb,
                    b,
                    eq_cb_b,
                    |p, q| Constraint::Ne { a: p, b: q },
                )
            });
            if let Some(ne_s) = ne_opt {
                if let Some(ule_s) = self.prove_ule_depth(dag, a, b, depth - 1) {
                    if let Some(s) = self.try_emit(
                        dag,
                        Constraint::Ult { a, b },
                        ProofRule::OrderBasic {
                            p1: Some(ule_s),
                            p2: Some(ne_s),
                        },
                    ) {
                        return Some(s);
                    }
                }
            }
        }
        // Un-flattened `eq_adj` alias fallback, `Add(p_rhs, q_rhs)` constant-delta `AddMono`,
        // and `+d` shift cancellation (`AddSubOrder`). Each fallback is tightly guarded so
        // non-matching `prove_ult` failures return immediately without recursive overhead.
        if depth > 0
            && matches!(
                dag.nodes.get(a as usize),
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    cf_in: AbsFlagPub::Const(false),
                    ..
                })
            )
        {
            if let Some(eq_cands) = self.eq_adj.get(&a).cloned() {
                for (ea, eq_step, forward) in eq_cands {
                    if ea == a {
                        continue;
                    }
                    let (alias_bounded, alias_d) = match dag.nodes.get(ea as usize) {
                        Some(SymNode::AddrVal {
                            base: Some(x),
                            index: None,
                            disp,
                            mask: u64::MAX,
                            ..
                        }) => (
                            *disp > 0 && *disp < 65536 && self.ule_by_lhs.contains_key(x),
                            (depth - 1).min(2),
                        ),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: x,
                            b: y,
                            cf_in: AbsFlagPub::Const(false),
                        }) => (
                            (self.ule_by_lhs.contains_key(x) || self.ule_by_lhs.contains_key(y))
                                && self.tight_const_max_of(dag, a).is_none()
                                && self.tight_const_max_of(dag, ea).is_some(),
                            (depth - 1).min(3),
                        ),
                        _ => (false, 0),
                    };
                    if !alias_bounded {
                        continue;
                    }
                    if let Some(u_ea) = self.prove_ult_depth(dag, ea, b, alias_d) {
                        let eq_ea_a = if forward {
                            self.emit_eq_sym(dag, eq_step)
                        } else {
                            Some(eq_step)
                        };
                        if let Some(eq_ea_a) = eq_ea_a {
                            if let Some(res) = self.try_emit(
                                dag,
                                target,
                                ProofRule::SubstConstraint {
                                    c_idx: u_ea,
                                    eq_idx: eq_ea_a,
                                },
                            ) {
                                return Some(res);
                            }
                        }
                    }
                }
            }
        }

        if depth >= 2 && dag.const_of(b).is_none() {
            let const_add_diff = |dag: &SymDag, lhs: u16, rhs: u16| -> Option<u64> {
                const_add_diff_rec(dag, lhs, rhs, 14)
            };

            let mut rhs_sums: [(u16, u16, Option<(u16, u16, bool)>); 16] = [(0, 0, None); 16];
            let mut rhs_sums_len = 0usize;
            let mut sum_sources: [(u16, Option<(u16, u16, bool)>); 8] = [(0, None); 8];
            let mut sum_sources_len = 1usize;
            sum_sources[0] = (b, None);
            if let Some(eq_cands) = self.eq_adj.get(&b) {
                for &(eb, eq_step, forward) in eq_cands {
                    if eb != b && sum_sources_len < sum_sources.len() {
                        sum_sources[sum_sources_len] = (eb, Some((eb, eq_step, forward)));
                        sum_sources_len += 1;
                    }
                }
            }
            for &(node, eq_info) in &sum_sources[..sum_sources_len] {
                if rhs_sums_len + 2 > rhs_sums.len() {
                    break;
                }
                match dag.nodes.get(node as usize).copied() {
                    Some(SymNode::AluVal {
                        bin_op: AluOp::Add,
                        w: Width::W64,
                        a: r1,
                        b: r2,
                        cf_in: AbsFlagPub::Const(false),
                    }) => {
                        rhs_sums[rhs_sums_len] = (r1, r2, eq_info);
                        rhs_sums[rhs_sums_len + 1] = (r2, r1, eq_info);
                        rhs_sums_len += 2;
                    }
                    Some(SymNode::AddrVal {
                        base: Some(r1),
                        index: Some(r2),
                        scale: 1,
                        disp,
                        mask: u64::MAX,
                    }) if disp < 65536 => {
                        let p1 = if disp == 0 {
                            r1
                        } else {
                            dag.addr_offset(r1, disp)
                        };
                        let p2 = if disp == 0 {
                            r2
                        } else {
                            dag.addr_offset(r2, disp)
                        };
                        rhs_sums[rhs_sums_len] = (p1, r2, eq_info);
                        rhs_sums[rhs_sums_len + 1] = (p2, r1, eq_info);
                        rhs_sums_len += 2;
                    }
                    _ => {}
                }
            }
            #[derive(Clone, Copy)]
            enum SmallDispLeaf {
                Direct(u16),
                ConstInAddr1 {
                    x: u16,
                    disp: u64,
                    node: u16,
                },
                ConstInAddr2 {
                    x: u16,
                    y: u16,
                    disp: u64,
                    node: u16,
                },
                BaseInAddr2 {
                    matched: u16,
                    other: u16,
                    disp: u64,
                    node: u16,
                },
            }
            fn find_smaller_disp_path(
                dag: &SymDag,
                node: u16,
                a_root: u16,
                a_d: u64,
                a_const: Option<u64>,
                rem_depth: u8,
                path: &mut [(u16, u16, u16); 6],
                path_len: &mut usize,
            ) -> Option<SmallDispLeaf> {
                if let Some(ca) = a_const {
                    match dag.nodes.get(node as usize).copied() {
                        Some(SymNode::AddrVal {
                            base: Some(x),
                            index: None,
                            scale: 1,
                            disp,
                            mask: u64::MAX,
                        }) if ca < disp && disp < 65536 => {
                            return Some(SmallDispLeaf::ConstInAddr1 { x, disp, node });
                        }
                        Some(SymNode::AddrVal {
                            base: Some(x),
                            index: Some(y),
                            scale: 1,
                            disp,
                            mask: u64::MAX,
                        }) if ca < disp && disp < 65536 => {
                            return Some(SmallDispLeaf::ConstInAddr2 { x, y, disp, node });
                        }
                        _ => {}
                    }
                } else {
                    let (p_root, p_d) = dag.as_base_plus_disp(node);
                    if a_root == p_root && a_d < p_d && p_d < 65536 {
                        return Some(SmallDispLeaf::Direct(node));
                    }
                    if let Some(SymNode::AddrVal {
                        base: Some(x),
                        index: Some(y),
                        scale: 1,
                        disp,
                        mask: u64::MAX,
                    }) = dag.nodes.get(node as usize).copied()
                    {
                        if (x == a_root || y == a_root) && a_d < disp && disp < 65536 {
                            let (matched, other) = if x == a_root { (x, y) } else { (y, x) };
                            return Some(SmallDispLeaf::BaseInAddr2 {
                                matched,
                                other,
                                disp,
                                node,
                            });
                        }
                    }
                }
                if rem_depth == 0 {
                    return None;
                }
                if let Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a: x,
                    b: y,
                    cf_in: AbsFlagPub::Const(false),
                }) = dag.nodes.get(node as usize).copied()
                {
                    let saved = *path_len;
                    if let Some(leaf) = find_smaller_disp_path(
                        dag,
                        x,
                        a_root,
                        a_d,
                        a_const,
                        rem_depth - 1,
                        path,
                        path_len,
                    ) {
                        if *path_len < path.len() {
                            path[*path_len] = (x, y, node);
                            *path_len += 1;
                            return Some(leaf);
                        }
                    }
                    *path_len = saved;
                    if let Some(leaf) = find_smaller_disp_path(
                        dag,
                        y,
                        a_root,
                        a_d,
                        a_const,
                        rem_depth - 1,
                        path,
                        path_len,
                    ) {
                        if *path_len < path.len() {
                            path[*path_len] = (y, x, node);
                            *path_len += 1;
                            return Some(leaf);
                        }
                    }
                    *path_len = saved;
                }
                None
            }
            if rhs_sums_len > 0 {
                let a_const_small = dag.const_of(a).filter(|&c| c < 65536);
                let (a_root_disp, a_d_disp) = dag.as_base_plus_disp(a);
                for &(p_rhs, q_rhs, eq_info) in &rhs_sums[..rhs_sums_len] {
                    let Some(delta) = const_add_diff(dag, a, p_rhs) else {
                        // Same-base smaller-displacement (or const `< disp`) term inside a (possibly
                        // nested) `Add` / `AddrVal` RHS:
                        // `Ult(a, p_leaf) && NoOverflowAdd(...) ==> Ule(p_leaf, b) ==> Ult(a, b)`.
                        let mut raw_path = [(0u16, 0u16, 0u16); 6];
                        let mut raw_len = 0usize;
                        if let Some(leaf) = find_smaller_disp_path(
                            dag,
                            p_rhs,
                            a_root_disp,
                            a_d_disp,
                            a_const_small,
                            4,
                            &mut raw_path,
                            &mut raw_len,
                        ) {
                            // For `a = Const(ca)` (< 65536), only apply when `b` itself has a
                            // finite constant upper bound (rejects pointer arithmetic like
                            // `rsp + 0x617` or `rsi - 12` immediately).
                            if a_const_small.is_some() && self.tight_const_max_of(dag, b).is_none()
                            {
                                continue;
                            }
                            let ovf_depth = 3u8;
                            // Check top-level `NoOverflowAdd(p_rhs, q_rhs)` FIRST before mutating
                            // `dag` or emitting any intermediate proof steps.
                            let Some(top_no_ovf) =
                                self.prove_no_overflow_add_depth(dag, p_rhs, q_rhs, ovf_depth)
                            else {
                                continue;
                            };
                            let mut full_path = [(0u16, 0u16, 0u16); 8];
                            let mut full_len = 0usize;
                            let p_leaf = match leaf {
                                SmallDispLeaf::Direct(n) => n,
                                SmallDispLeaf::ConstInAddr1 { x, disp, node } => {
                                    let c_d = dag.const_u64(disp);
                                    full_path[0] = (c_d, x, node);
                                    full_len = 1;
                                    c_d
                                }
                                SmallDispLeaf::ConstInAddr2 { x, y, disp, node } => {
                                    let c_d = dag.const_u64(disp);
                                    let yd = dag.addr_offset(y, disp);
                                    full_path[0] = (c_d, y, yd);
                                    full_path[1] = (yd, x, node);
                                    full_len = 2;
                                    c_d
                                }
                                SmallDispLeaf::BaseInAddr2 {
                                    matched,
                                    other,
                                    disp,
                                    node,
                                } => {
                                    let matched_disp = dag.addr_offset(matched, disp);
                                    full_path[0] = (matched_disp, other, node);
                                    full_len = 1;
                                    matched_disp
                                }
                            };
                            full_path[full_len..full_len + raw_len]
                                .copy_from_slice(&raw_path[..raw_len]);
                            full_len += raw_len;
                            let mut path_no_ovfs = [0u16; 8];
                            let mut all_no_ovf = true;
                            for i in 0..full_len {
                                let (child, other, _) = full_path[i];
                                let Some(no_ovf) =
                                    self.prove_no_overflow_add_depth(dag, child, other, ovf_depth)
                                else {
                                    all_no_ovf = false;
                                    break;
                                };
                                path_no_ovfs[i] = no_ovf;
                            }
                            if !all_no_ovf {
                                continue;
                            }
                            let leaf_ult_depth = if a_const_small.is_some() { 0 } else { 2 };
                            if let Some(mut ult_cur) =
                                self.prove_ult_depth(dag, a, p_leaf, leaf_ult_depth)
                            {
                                let mut ok = true;
                                for step_i in 0..full_len {
                                    let (child, other, parent) = full_path[step_i];
                                    let no_ovf = path_no_ovfs[step_i];
                                    let sum_alu = dag.alu_val(Width::W64, AluOp::Add, child, other);
                                    let Some(u_c_sum) = self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: child,
                                            b: sum_alu,
                                        },
                                        ProofRule::AddSubOrder {
                                            p1: no_ovf,
                                            p2: None,
                                            p3: None,
                                        },
                                    ) else {
                                        ok = false;
                                        break;
                                    };
                                    let Some(ult_a_sum) = self.try_emit(
                                        dag,
                                        Constraint::Ult { a, b: sum_alu },
                                        ProofRule::OrderBasic {
                                            p1: Some(ult_cur),
                                            p2: Some(u_c_sum),
                                        },
                                    ) else {
                                        ok = false;
                                        break;
                                    };
                                    ult_cur = if sum_alu == parent {
                                        ult_a_sum
                                    } else if let Some(eq_sp) = self.prove_eq(dag, sum_alu, parent)
                                    {
                                        if let Some(u_p) = self.try_emit(
                                            dag,
                                            Constraint::Ult { a, b: parent },
                                            ProofRule::SubstConstraint {
                                                c_idx: ult_a_sum,
                                                eq_idx: eq_sp,
                                            },
                                        ) {
                                            u_p
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    } else {
                                        ok = false;
                                        break;
                                    };
                                }
                                if ok {
                                    let rhs_alu = dag.alu_val(Width::W64, AluOp::Add, p_rhs, q_rhs);
                                    if let Some(u_p_sum) = self.try_emit(
                                        dag,
                                        Constraint::Ule {
                                            a: p_rhs,
                                            b: rhs_alu,
                                        },
                                        ProofRule::AddSubOrder {
                                            p1: top_no_ovf,
                                            p2: None,
                                            p3: None,
                                        },
                                    ) {
                                        if let Some(ult_a_sum) = self.try_emit(
                                            dag,
                                            Constraint::Ult { a, b: rhs_alu },
                                            ProofRule::OrderBasic {
                                                p1: Some(ult_cur),
                                                p2: Some(u_p_sum),
                                            },
                                        ) {
                                            if rhs_alu == b {
                                                return Some(ult_a_sum);
                                            }
                                            let eq_eb_b = match eq_info {
                                                Some((_, eq_step, true)) => {
                                                    self.emit_eq_sym(dag, eq_step)
                                                }
                                                Some((_, eq_step, false)) => Some(eq_step),
                                                None => None,
                                            };
                                            let eq_rhs_b = if let Some(eb_b) = eq_eb_b {
                                                let orig_eb = match self.steps[eb_b as usize].out {
                                                    Constraint::Eq { a: oe, .. } => oe,
                                                    _ => b,
                                                };
                                                if rhs_alu == orig_eb {
                                                    Some(eb_b)
                                                } else if let Some(eq_comm) =
                                                    self.prove_eq(dag, rhs_alu, orig_eb)
                                                {
                                                    self.chain_eq(dag, Some(eq_comm), Some(eb_b))
                                                } else {
                                                    self.prove_eq(dag, rhs_alu, b)
                                                }
                                            } else {
                                                self.prove_eq(dag, rhs_alu, b)
                                            };
                                            if let Some(eq_rhs_b) = eq_rhs_b {
                                                if let Some(res) = self.try_emit(
                                                    dag,
                                                    target,
                                                    ProofRule::SubstConstraint {
                                                        c_idx: ult_a_sum,
                                                        eq_idx: eq_rhs_b,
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
                        continue;
                    };
                    if delta >= 65536 {
                        continue;
                    }
                    let c_delta = dag.const_u64(delta);
                    let Some(ult_dq) = self.prove_ult_depth(dag, c_delta, q_rhs, 1) else {
                        continue;
                    };
                    let Some(no_ovf) = self.prove_no_overflow_add_depth(dag, p_rhs, q_rhs, 3)
                    else {
                        continue;
                    };
                    let rhs_alu = dag.alu_val(Width::W64, AluOp::Add, p_rhs, q_rhs);
                    let eq_eb_b = match eq_info {
                        Some((_, eq_step, true)) => self.emit_eq_sym(dag, eq_step),
                        Some((_, eq_step, false)) => Some(eq_step),
                        None => None,
                    };
                    let eq_rhs_b = if rhs_alu == b {
                        None
                    } else if let Some(eb_b) = eq_eb_b {
                        let orig_eb = match self.steps[eb_b as usize].out {
                            Constraint::Eq { a: oe, .. } => oe,
                            _ => b,
                        };
                        if rhs_alu == orig_eb {
                            Some(eb_b)
                        } else if let Some(eq_comm) = self.prove_eq(dag, rhs_alu, orig_eb) {
                            self.chain_eq(dag, Some(eq_comm), Some(eb_b))
                        } else {
                            self.prove_eq(dag, rhs_alu, b)
                        }
                    } else {
                        self.prove_eq(dag, rhs_alu, b)
                    };
                    if rhs_alu != b && eq_rhs_b.is_none() {
                        continue;
                    }
                    if delta == 0 {
                        if let Some(ult_p_sum) = self.try_emit(
                            dag,
                            Constraint::Ult {
                                a: p_rhs,
                                b: rhs_alu,
                            },
                            ProofRule::AddSubOrder {
                                p1: no_ovf,
                                p2: Some(ult_dq),
                                p3: None,
                            },
                        ) {
                            let eq_p_a = if p_rhs == a {
                                None
                            } else {
                                self.prove_eq(dag, p_rhs, a)
                            };
                            if p_rhs == a || eq_p_a.is_some() {
                                if let Some(res) = self.transport_binary_constraint(
                                    dag,
                                    ult_p_sum,
                                    p_rhs,
                                    a,
                                    eq_p_a,
                                    rhs_alu,
                                    b,
                                    eq_rhs_b,
                                    |x, y| Constraint::Ult { a: x, b: y },
                                ) {
                                    return Some(res);
                                }
                            }
                        }
                    } else {
                        let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, p_rhs, c_delta);
                        let Some(u_p) = self.prove_ule_depth(dag, p_rhs, p_rhs, 0) else {
                            continue;
                        };
                        if let Some(ult_sums) = self.try_emit(
                            dag,
                            Constraint::Ult {
                                a: lhs_alu,
                                b: rhs_alu,
                            },
                            ProofRule::AddSubOrder {
                                p1: u_p,
                                p2: Some(ult_dq),
                                p3: Some(no_ovf),
                            },
                        ) {
                            let eq_lhs_a = if lhs_alu == a {
                                None
                            } else {
                                self.prove_eq(dag, lhs_alu, a)
                            };
                            if lhs_alu == a || eq_lhs_a.is_some() {
                                if let Some(res) = self.transport_binary_constraint(
                                    dag,
                                    ult_sums,
                                    lhs_alu,
                                    a,
                                    eq_lhs_a,
                                    rhs_alu,
                                    b,
                                    eq_rhs_b,
                                    |x, y| Constraint::Ult { a: x, b: y },
                                ) {
                                    return Some(res);
                                }
                            }
                        }
                    }
                }
            }
        }

        if depth >= 3 && dag.const_of(a).is_none() && dag.const_of(b).is_none() {
            // `+d` shift cancellation (`AddSubOrder`): if `b + d` (`0 < d < 65536`) exists in
            // `eq_adj` as `b_p` and `b_p` is linked to a symbolic `Add(W64)` sum in `eq_adj`
            // (e.g. `total_rec == hs_len + 5 == (binders_off + 2) + binders_len`) OR directly
            // constrained by a `Ne` / `Ult` fact (e.g. `Inc(r10) != copy_n + 4` in
            // `http_extract_body`), prove `NoOverflowAdd(a, d) && Ult(a + d, b_p) ==> Ult(a, b_p - d == b)`.
            let has_add_eq = |node: u16| -> bool {
                self.ult_by_rhs.contains_key(&node)
                    || self.steps.iter().any(|st| {
                        matches!(st.out, Constraint::Ne { a: nx, b: ny } if nx == node || ny == node)
                    })
                    || self.eq_adj.get(&node).is_some_and(|nbrs| {
                        nbrs.iter().any(|&(m, _, _)| {
                            matches!(
                                dag.nodes.get(m as usize),
                                Some(SymNode::AluVal {
                                    bin_op: AluOp::Add,
                                    w: Width::W64,
                                    a: ax,
                                    b: ay,
                                    cf_in: AbsFlagPub::Const(false),
                                }) if dag.const_of(*ax).is_none() && dag.const_of(*ay).is_none()
                            )
                        })
                    })
            };
            let b_addr_parts = match dag.nodes.get(b as usize).copied() {
                Some(SymNode::AddrVal {
                    base,
                    index,
                    scale,
                    disp,
                    mask: u64::MAX,
                }) => Some((base, index, scale, disp)),
                _ => None,
            };
            let shift_above_b = |node: u16| -> Option<u64> {
                let (base, d) = dag.as_base_plus_disp(node);
                if base == b && d > 0 && d < 65536 {
                    return Some(d);
                }
                if let (
                    Some((bb, bi, bs, bd)),
                    Some(SymNode::AddrVal {
                        base: nb,
                        index: ni,
                        scale: ns,
                        disp: nd,
                        mask: u64::MAX,
                    }),
                ) = (b_addr_parts, dag.nodes.get(node as usize).copied())
                {
                    if nb == bb && ni == bi && ns == bs {
                        if let Some(d) = nd.checked_sub(bd) {
                            if d > 0 && d < 65536 {
                                return Some(d);
                            }
                        }
                    }
                }
                None
            };
            let mut shifted_rhs: Vec<(u16, u64)> = Vec::new();
            for (&node, nbrs) in &self.eq_adj {
                if let Some(d) = shift_above_b(node) {
                    if has_add_eq(node) && !shifted_rhs.contains(&(node, d)) {
                        shifted_rhs.push((node, d));
                    }
                    for &(nbr, _, _) in nbrs {
                        if has_add_eq(nbr) && !shifted_rhs.contains(&(nbr, d)) {
                            shifted_rhs.push((nbr, d));
                        }
                    }
                }
            }
            for (b_p, d) in shifted_rhs {
                let c_d = dag.const_u64(d);
                let sum_ad = dag.alu_val(Width::W64, AluOp::Add, a, c_d);
                let Some(no_ovf_ad) = self.prove_no_overflow_add_depth(dag, a, c_d, 2) else {
                    continue;
                };
                let Some(ult_sum_bp) = self.prove_ult_depth(dag, sum_ad, b_p, 2) else {
                    continue;
                };
                let diff_bp_d = dag.alu_val(Width::W64, AluOp::Sub, b_p, c_d);
                let Some(ult_a_diff) = self.try_emit(
                    dag,
                    Constraint::Ult { a, b: diff_bp_d },
                    ProofRule::AddSubOrder {
                        p1: no_ovf_ad,
                        p2: Some(ult_sum_bp),
                        p3: None,
                    },
                ) else {
                    continue;
                };
                if let Some(eq_diff_b) = self.prove_eq(dag, diff_bp_d, b) {
                    if let Some(res) = self.try_emit(
                        dag,
                        target,
                        ProofRule::SubstConstraint {
                            c_idx: ult_a_diff,
                            eq_idx: eq_diff_b,
                        },
                    ) {
                        return Some(res);
                    }
                }
            }
        }
        if let Some(s) = self.try_prove_rdata_finite(dag, Constraint::Ult { a, b }) {
            return Some(s);
        }
        None
    }
}
