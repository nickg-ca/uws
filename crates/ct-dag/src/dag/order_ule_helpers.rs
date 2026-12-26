//! Supporting tactics for `Ule` proof search (sum trees, scaled indices, graph BFS).

use super::FxHashMap;
use super::{ProofCtx, SymDag};
use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlagPub, Constraint, ProofRule, SymNode};

impl ProofCtx {
    /// Derive `Ule(a, cb_node)` from `Ult(a, cbp1)` where `cbp1 == Const(cb + 1)` and `cb_node == Const(cb)`.
    pub(super) fn emit_ult_const_to_ule_pred(
        &mut self,
        dag: &mut SymDag,
        ult_s: u16,
        a: u16,
        cbp1: u16,
        cb_node: u16,
    ) -> Option<u16> {
        let c1_n = dag.const_u64(1);
        let sub_n = dag.alu_val(Width::W64, AluOp::Sub, cbp1, c1_n);
        let u_sub = self.try_emit(
            dag,
            Constraint::Ule { a, b: sub_n },
            ProofRule::SuccPredOrder {
                p_idx: ult_s,
                const_node: c1_n,
            },
        )?;
        let eq_sub = self.try_emit(
            dag,
            Constraint::Eq {
                a: sub_n,
                b: cb_node,
            },
            ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        )?;
        self.try_emit(
            dag,
            Constraint::Ule { a, b: cb_node },
            ProofRule::SubstConstraint {
                c_idx: u_sub,
                eq_idx: eq_sub,
            },
        )
    }
    /// Look up an existing `AddrVal` predecessor (`x - 1`) without mutating `dag`.
    pub(super) fn addr_predecessor(dag: &SymDag, node: u16) -> Option<u16> {
        match dag.nodes.get(node as usize).copied() {
            Some(SymNode::AddrVal {
                base: Some(ra),
                index: None,
                disp: 1,
                mask: u64::MAX,
                ..
            }) => Some(ra),
            Some(SymNode::AddrVal {
                base: Some(ra),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) if disp >= 2 => dag.find(SymNode::AddrVal {
                base: Some(ra),
                index: None,
                scale: 1,
                disp: disp - 1,
                mask: u64::MAX,
            }),
            _ => None,
        }
    }
    /// Derive `Ule(target_lhs, target_rhs)` from `Ult(pred, target_rhs)` via `SuccPredOrder` + equality lift.
    pub(super) fn emit_succ_pred_ule_lift(
        &mut self,
        dag: &mut SymDag,
        ult_s: u16,
        pred: u16,
        target_lhs: u16,
        target_rhs: u16,
        const_1: u16,
    ) -> Option<u16> {
        let add1_addr = dag.addr_offset(pred, 1);
        let (add1, u_add1) = if let Some(s) = self.try_emit(
            dag,
            Constraint::Ule {
                a: add1_addr,
                b: target_rhs,
            },
            ProofRule::SuccPredOrder {
                p_idx: ult_s,
                const_node: const_1,
            },
        ) {
            (add1_addr, s)
        } else {
            let add1_alu = dag.alu_val(Width::W64, AluOp::Add, pred, const_1);
            let s = self.try_emit(
                dag,
                Constraint::Ule {
                    a: add1_alu,
                    b: target_rhs,
                },
                ProofRule::SuccPredOrder {
                    p_idx: ult_s,
                    const_node: const_1,
                },
            )?;
            (add1_alu, s)
        };
        if add1 == target_lhs {
            return Some(u_add1);
        }
        let eq_s = self
            .try_emit(
                dag,
                Constraint::Eq {
                    a: add1,
                    b: target_lhs,
                },
                ProofRule::RingAddrId { aux_node: None },
            )
            .or_else(|| self.prove_eq(dag, add1, target_lhs))?;
        self.try_emit(
            dag,
            Constraint::Ule {
                a: target_lhs,
                b: target_rhs,
            },
            ProofRule::SubstConstraint {
                c_idx: u_add1,
                eq_idx: eq_s,
            },
        )
    }
    /// Prove all 4 subslice-containment constraints for `(ptr, len)` inside `(reg_base, reg_len)`:
    ///   1. `Ule(reg_base, ptr)`
    ///   2. `Ule(off, reg_len)` where `off = Sub(ptr, reg_base)`
    ///   3. `NoOverflowAdd(off, len)`
    ///   4. `Ule(end, reg_len)` where `end = Add(off, len)`
    ///
    /// Proves (1), (3), (4) and derives (2) in 2 O(1) steps from (3)+(4) via `AddSubOrder`
    /// (`NoOverflowAdd(off, len) ==> Ule(off, Add(off, len))`) + `OrderBasic` (`UleTrans`).
    /// If (3) fails directly (e.g. needs `off <= reg_len` as a constant UB first), falls back
    /// to proving (2) first and retrying (3) and (4).
    pub fn prove_slice_in_region_depth(
        &mut self,
        dag: &mut SymDag,
        reg_base: u16,
        reg_len: u16,
        ptr: u16,
        len: u16,
        ule_depth: u8,
        no_ovf_depth: u8,
    ) -> bool {
        if self
            .prove_ule_depth(dag, reg_base, ptr, ule_depth)
            .is_none()
        {
            return false;
        }
        let off = dag.alu_val(Width::W64, AluOp::Sub, ptr, reg_base);
        let end = dag.alu_val(Width::W64, AluOp::Add, off, len);
        let s_p3 = match self.prove_no_overflow_add_depth(dag, off, len, no_ovf_depth) {
            Some(s) => s,
            None => {
                if self.prove_ule_depth(dag, off, reg_len, ule_depth).is_none() {
                    return false;
                }
                match self.prove_no_overflow_add_depth(dag, off, len, no_ovf_depth) {
                    Some(s) => s,
                    None => return false,
                }
            }
        };
        let Some(s_p4) = self.prove_ule_depth(dag, end, reg_len, ule_depth) else {
            return false;
        };
        let off_le_len = Constraint::Ule { a: off, b: reg_len };
        if self.find_step(&off_le_len).is_some() {
            return true;
        }
        if let Some(u_off_end) = self.try_emit(
            dag,
            Constraint::Ule { a: off, b: end },
            ProofRule::AddSubOrder {
                p1: s_p3,
                p2: None,
                p3: None,
            },
        ) {
            if self
                .try_emit(
                    dag,
                    off_le_len,
                    ProofRule::OrderBasic {
                        p1: Some(u_off_end),
                        p2: Some(s_p4),
                    },
                )
                .is_some()
            {
                return true;
            }
        }
        self.prove_ule_depth(dag, off, reg_len, ule_depth).is_some()
    }
    /// Given `ux: Ule(x, cx_n)` and `uy: Ule(y, cy_n)` for non-overflowing constants `(cx_n, cy_n)`,
    /// emit `Ule(Add(W64, x, y), sum_c)` where `sum_c = Const(val(cx_n) + val(cy_n))`.
    pub(super) fn prove_sum_const_pair(
        &mut self,
        dag: &mut SymDag,
        x: u16,
        ux: u16,
        cx_n: u16,
        y: u16,
        uy: u16,
        cy_n: u16,
        sum_c: u16,
    ) -> Option<u16> {
        let no_ovf = self.try_emit(
            dag,
            Constraint::NoOverflowAdd { a: cx_n, b: cy_n },
            ProofRule::EvalConst {
                eq1: None,
                eq2: None,
                eq3: None,
            },
        )?;
        let a_alu = dag.alu_val(Width::W64, AluOp::Add, x, y);
        let c_alu = dag.alu_val(Width::W64, AluOp::Add, cx_n, cy_n);
        let s_sum = self.try_emit(
            dag,
            Constraint::Ule { a: a_alu, b: c_alu },
            ProofRule::AddSubOrder {
                p1: ux,
                p2: Some(uy),
                p3: Some(no_ovf),
            },
        )?;
        let eq_c = self.prove_eq(dag, c_alu, sum_c)?;
        self.transport_binary_constraint(
            dag,
            s_sum,
            a_alu,
            a_alu,
            None,
            c_alu,
            sum_c,
            Some(eq_c),
            |u, v| Constraint::Ule { a: u, b: v },
        )
    }
    pub(super) fn prove_ule_graph_bfs(&mut self, dag: &mut SymDag, a: u16, b: u16) -> Option<u16> {
        let ca_opt = dag.const_of(a);
        let has_out = self.ule_by_lhs.get(&a).is_some_and(|v| !v.is_empty())
            || self.ult_by_lhs.get(&a).is_some_and(|v| !v.is_empty());
        let cb_opt = dag.const_of(b);
        let has_in = cb_opt.is_some()
            || self.ule_by_rhs.get(&b).is_some_and(|v| !v.is_empty())
            || self.ult_by_rhs.get(&b).is_some_and(|v| !v.is_empty());
        if (!has_out && ca_opt.is_none()) || !has_in {
            return None;
        }
        let target = Constraint::Ule { a, b };
        if has_out {
            let mut visited: FxHashMap<u16, (u16, u16, bool)> = FxHashMap::default();
            let mut queue: std::collections::VecDeque<u16> = std::collections::VecDeque::new();
            visited.insert(a, (a, 0, false));
            queue.push_back(a);
            let mut found_end: Option<(u16, bool)> = None;
            'bfs_ule: while let Some(u) = queue.pop_front() {
                if let Some(idxs) = self.ule_by_lhs.get(&u) {
                    for &si in idxs {
                        if let Constraint::Ule { a: x, b: v } = self.steps[si as usize].out {
                            if x == u && !visited.contains_key(&v) {
                                visited.insert(v, (u, si, false));
                                if v == b {
                                    found_end = Some((v, false));
                                    break 'bfs_ule;
                                }
                                if let (Some(cv), Some(cb)) = (dag.const_of(v), cb_opt) {
                                    if cv <= cb {
                                        found_end = Some((v, true));
                                        break 'bfs_ule;
                                    }
                                }
                                queue.push_back(v);
                            }
                        }
                    }
                }
                if let Some(idxs) = self.ult_by_lhs.get(&u) {
                    for &si in idxs {
                        if let Constraint::Ult { a: x, b: v } = self.steps[si as usize].out {
                            if x == u && !visited.contains_key(&v) {
                                visited.insert(v, (u, si, true));
                                if v == b {
                                    found_end = Some((v, false));
                                    break 'bfs_ule;
                                }
                                if let (Some(cv), Some(cb)) = (dag.const_of(v), cb_opt) {
                                    if cv <= cb {
                                        found_end = Some((v, true));
                                        break 'bfs_ule;
                                    }
                                }
                                queue.push_back(v);
                            }
                        }
                    }
                }
            }
            if let Some((end_n, need_const_tail)) = found_end {
                let mut edges: Vec<(u16, u16, u16, bool)> = Vec::new();
                let mut cur = end_n;
                while cur != a {
                    let (prev, si, is_ult) = visited[&cur];
                    edges.push((prev, cur, si, is_ult));
                    cur = prev;
                }
                edges.reverse();
                let mut acc_step: Option<u16> = None;
                for (u, v, si, is_ult) in edges {
                    let ule_uv = if is_ult {
                        match self.try_emit(
                            dag,
                            Constraint::Ule { a: u, b: v },
                            ProofRule::OrderBasic {
                                p1: Some(si),
                                p2: None,
                            },
                        ) {
                            Some(s) => s,
                            None => {
                                acc_step = None;
                                break;
                            }
                        }
                    } else {
                        si
                    };
                    acc_step = match acc_step {
                        None => Some(ule_uv),
                        Some(prev_s) => self.try_emit(
                            dag,
                            Constraint::Ule { a, b: v },
                            ProofRule::OrderBasic {
                                p1: Some(prev_s),
                                p2: Some(ule_uv),
                            },
                        ),
                    };
                    if acc_step.is_none() {
                        break;
                    }
                }
                if let Some(mut res_s) = acc_step {
                    if need_const_tail && end_n != b {
                        if let Some(s_c) = self.try_emit(
                            dag,
                            Constraint::Ule { a: end_n, b },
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
                                res_s = s_fin;
                            } else {
                                res_s = u16::MAX;
                            }
                        } else {
                            res_s = u16::MAX;
                        }
                    }
                    if res_s != u16::MAX {
                        return Some(res_s);
                    }
                }
            }
        }
        // Symmetric backward BFS from `b` when `a = Const(ca)`: find any chain
        // `Const(cu) <= ... <= b` with `ca <= cu` (e.g. `1 <= 256 <= mod_len == sig_len <= reg_len`).
        if let Some(ca) = ca_opt {
            if self.ule_by_rhs.get(&b).is_some_and(|v| !v.is_empty())
                || self.ult_by_rhs.get(&b).is_some_and(|v| !v.is_empty())
            {
                // `visited_rev[u] = (next_node_toward_b, step_idx, is_ult)`
                let mut visited_rev: FxHashMap<u16, (u16, u16, bool)> = FxHashMap::default();
                let mut queue: std::collections::VecDeque<u16> = std::collections::VecDeque::new();
                visited_rev.insert(b, (b, 0, false));
                queue.push_back(b);
                let mut found_start: Option<u16> = None;
                'bfs_rev: while let Some(v) = queue.pop_front() {
                    if let Some(idxs) = self.ule_by_rhs.get(&v) {
                        for &si in idxs {
                            if let Constraint::Ule { a: u, b: y } = self.steps[si as usize].out {
                                if y == v && !visited_rev.contains_key(&u) {
                                    visited_rev.insert(u, (v, si, false));
                                    if u == a || dag.const_of(u).is_some_and(|cu| ca <= cu) {
                                        found_start = Some(u);
                                        break 'bfs_rev;
                                    }
                                    queue.push_back(u);
                                }
                            }
                        }
                    }
                    if let Some(idxs) = self.ult_by_rhs.get(&v) {
                        for &si in idxs {
                            if let Constraint::Ult { a: u, b: y } = self.steps[si as usize].out {
                                if y == v && !visited_rev.contains_key(&u) {
                                    visited_rev.insert(u, (v, si, true));
                                    if u == a || dag.const_of(u).is_some_and(|cu| ca <= cu) {
                                        found_start = Some(u);
                                        break 'bfs_rev;
                                    }
                                    queue.push_back(u);
                                }
                            }
                        }
                    }
                }
                if let Some(start_n) = found_start {
                    let mut acc_step: Option<u16> = if start_n == a {
                        None
                    } else {
                        self.try_emit(
                            dag,
                            Constraint::Ule { a, b: start_n },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        )
                    };
                    let mut cur = start_n;
                    let mut ok = start_n == a || acc_step.is_some();
                    while ok && cur != b {
                        let (next, si, is_ult) = visited_rev[&cur];
                        let ule_cn = if is_ult {
                            match self.try_emit(
                                dag,
                                Constraint::Ule { a: cur, b: next },
                                ProofRule::OrderBasic {
                                    p1: Some(si),
                                    p2: None,
                                },
                            ) {
                                Some(s) => s,
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        } else {
                            si
                        };
                        acc_step = match acc_step {
                            None => Some(ule_cn),
                            Some(prev_s) => self.try_emit(
                                dag,
                                Constraint::Ule { a, b: next },
                                ProofRule::OrderBasic {
                                    p1: Some(prev_s),
                                    p2: Some(ule_cn),
                                },
                            ),
                        };
                        if acc_step.is_none() {
                            ok = false;
                            break;
                        }
                        cur = next;
                    }
                    if ok {
                        if let Some(res_s) = acc_step {
                            return Some(res_s);
                        }
                    }
                }
            }
        }
        None
    }
    /// Deterministically prove `Ule(a, Const(cb_val))` over nested `Add`/`AddrVal` trees up to
    /// `budget` levels deep when `tight_const_max_of` already certifies the sum fits `<= cb_val`.
    /// Avoids depth exhaustion in `prove_ule_depth` on deep accumulated offsets (e.g.
    /// `flight_pos + cv_need <= 7168` in `build_server_handshake_flight_resumable`) with zero
    /// search branching. Propagates remaining slack (`cb_val - m_other`) into each summand so a
    /// leaf whose heuristic `tight_const_max_of` came through a deep multi-hop `Eq`/`MulLo` chain
    /// still succeeds immediately via a direct `Ule(leaf, Const(k))` premise (`k <= limit`).
    pub(super) fn prove_ule_const_add_tree(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        cb_val: u64,
        budget: u8,
    ) -> Option<u16> {
        let (s0, n0) = (self.steps.len(), dag.nodes.len());
        let res = (|| {
            let (u_a_k, k) = self.prove_ule_const_add_tree_inner(dag, a, cb_val, budget, true)?;
            if k == cb_val {
                return Some(u_a_k);
            }
            let sum_c = dag.const_u64(k);
            let b = dag.const_u64(cb_val);
            let u_sc_b = self.try_emit(
                dag,
                Constraint::Ule { a: sum_c, b },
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
                    p1: Some(u_a_k),
                    p2: Some(u_sc_b),
                },
            )
        })();
        if res.is_none() {
            self.rollback_to(dag, s0, n0);
        }
        res
    }

    fn best_direct_const_ule(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        cb_val: u64,
    ) -> Option<(u16, u64)> {
        let mut best_ule: Option<(u16, u64)> = None;
        if let Some(cands) = self.ule_by_lhs.get(&a) {
            for &idx in cands {
                if let Constraint::Ule { a: ax, b: bx } = self.steps[idx as usize].out {
                    if ax == a {
                        if let Some(c) = dag.const_of(bx) {
                            if c <= cb_val && best_ule.is_none_or(|(_, prev)| c < prev) {
                                best_ule = Some((idx, c));
                            }
                        }
                    }
                }
            }
        }
        let mut best_ult: Option<(u16, u16, u64)> = None;
        if let Some(cands) = self.ult_by_lhs.get(&a) {
            for &idx in cands {
                if let Constraint::Ult { a: ax, b: bx } = self.steps[idx as usize].out {
                    if ax == a {
                        if let Some(c) = dag.const_of(bx) {
                            if c >= 1
                                && c - 1 <= cb_val
                                && best_ule.is_none_or(|(_, prev)| c - 1 < prev)
                                && best_ult.is_none_or(|(_, _, prev)| c - 1 < prev)
                            {
                                best_ult = Some((idx, bx, c - 1));
                            }
                        }
                    }
                }
            }
        }
        if let Some((idx, ub, pred_val)) = best_ult {
            let (s0, n0) = (self.steps.len(), dag.nodes.len());
            let const_1 = dag.const_u64(1);
            let sub_pred = dag.alu_val(Width::W64, AluOp::Sub, ub, const_1);
            if let Some(s_sub) = self.try_emit(
                dag,
                Constraint::Ule { a, b: sub_pred },
                ProofRule::SuccPredOrder {
                    p_idx: idx,
                    const_node: const_1,
                },
            ) {
                let pred_n = dag.const_u64(pred_val);
                if let Some(eq_p) = self.try_emit(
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
                ) {
                    if let Some(u_pred) = self.try_emit(
                        dag,
                        Constraint::Ule { a, b: pred_n },
                        ProofRule::SubstConstraint {
                            c_idx: s_sub,
                            eq_idx: eq_p,
                        },
                    ) {
                        return Some((u_pred, pred_val));
                    }
                }
            }
            self.rollback_to(dag, s0, n0);
        }
        best_ule
    }

    pub(super) fn prove_ule_const_add_tree_inner(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        cb_val: u64,
        budget: u8,
        is_root: bool,
    ) -> Option<(u16, u64)> {
        if let Some(ca) = dag.const_of(a) {
            if ca <= cb_val {
                let s = self.prove_ule_depth(dag, a, a, 0)?;
                return Some((s, ca));
            }
            return None;
        }
        let best_direct = self.best_direct_const_ule(dag, a, cb_val);
        let split_opt = match dag.nodes.get(a as usize).copied()? {
            SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a: x,
                b: y,
                cf_in: AbsFlagPub::Const(false),
            } => Some((x, y)),
            SymNode::AddrVal {
                base: Some(x),
                index: Some(y),
                scale: 1,
                disp: 0,
                mask: u64::MAX,
            } => Some((x, y)),
            SymNode::AddrVal {
                base: Some(x),
                index: Some(y),
                scale,
                disp,
                mask: u64::MAX,
            } if disp > 0 && disp < (1u64 << 62) => Some((
                dag.addr_val(Some(x), Some(y), scale, 0, u64::MAX),
                dag.const_u64(disp),
            )),
            SymNode::AddrVal {
                base: Some(x),
                index: Some(y),
                scale,
                disp: 0,
                mask: u64::MAX,
            } if scale > 1 => Some((x, dag.addr_val(None, Some(y), scale, 0, u64::MAX))),
            SymNode::AddrVal {
                base: Some(x),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            } if disp < (1u64 << 62) => Some((x, dag.const_u64(disp))),
            _ => None,
        };
        if let Some((step, c)) = best_direct {
            let tight_enough =
                split_opt.is_none() || self.tight_const_max_of(dag, a).is_none_or(|m| c <= m);
            if tight_enough {
                // If `tight_const_max_of` is strictly tighter and provable in O(1) at depth 0,
                // keep the tighter bound so siblings retain maximum slack.
                if let Some(m) = self.tight_const_max_of(dag, a) {
                    if m < c {
                        let (sm0, nm0) = (self.steps.len(), dag.nodes.len());
                        let cm = dag.const_u64(m);
                        if let Some(sm) = self.prove_ule_depth(dag, a, cm, 0) {
                            return Some((sm, m));
                        }
                        self.rollback_to(dag, sm0, nm0);
                    }
                }
                return Some((step, c));
            }
        }
        let try_leaf_fallback = |ctx: &mut Self, dag: &mut SymDag| -> Option<(u16, u64)> {
            if let Some((step, c)) = best_direct {
                return Some((step, c));
            }
            if is_root {
                return None;
            }
            let allow_d2 = ctx.active_goals.len() < 10;
            if let Some(m) = ctx.tight_const_max_of(dag, a) {
                if m <= cb_val {
                    let (sm0, nm0) = (ctx.steps.len(), dag.nodes.len());
                    let cm = dag.const_u64(m);
                    if let Some(s) = ctx.prove_ule_depth(dag, a, cm, 0) {
                        return Some((s, m));
                    }
                    if ctx.ule_by_lhs.contains_key(&a) || ctx.ult_by_lhs.contains_key(&a) {
                        if let Some(s) = ctx.prove_ule_depth(dag, a, cm, 1) {
                            return Some((s, m));
                        }
                    }
                    if allow_d2 {
                        if let Some(s) = ctx.prove_ule_depth(dag, a, cm, 2) {
                            return Some((s, m));
                        }
                    }
                    ctx.rollback_to(dag, sm0, nm0);
                    if m == cb_val {
                        return None;
                    }
                    let b = dag.const_u64(cb_val);
                    if let Some(s) = ctx.prove_ule_depth(dag, a, b, 0) {
                        return Some((s, cb_val));
                    }
                    if ctx.ule_by_lhs.contains_key(&a) || ctx.ult_by_lhs.contains_key(&a) {
                        if let Some(s) = ctx.prove_ule_depth(dag, a, b, 1) {
                            return Some((s, cb_val));
                        }
                    }
                    return None;
                }
            }
            let b = dag.const_u64(cb_val);
            if let Some(s) = ctx.prove_ule_depth(dag, a, b, 0) {
                return Some((s, cb_val));
            }
            if ctx.ule_by_lhs.contains_key(&a) || ctx.ult_by_lhs.contains_key(&a) {
                if let Some(s) = ctx.prove_ule_depth(dag, a, b, 1) {
                    return Some((s, cb_val));
                }
            }
            None
        };
        let Some((a1, b1)) = split_opt else {
            return try_leaf_fallback(self, dag);
        };
        if budget == 0 {
            return try_leaf_fallback(self, dag);
        }
        let split_res = (|| -> Option<(u16, u64)> {
            let m1 = self.tight_const_max_of(dag, a1)?;
            let m2 = self.tight_const_max_of(dag, b1)?;
            let m_sum = m1.checked_add(m2)?;
            if m_sum > cb_val {
                return None;
            }
            let (s0, n0) = (self.steps.len(), dag.nodes.len());
            let inner = (|| -> Option<(u16, u64)> {
                let limit1 = cb_val - m2;
                let (u1, k1) =
                    self.prove_ule_const_add_tree_inner(dag, a1, limit1, budget - 1, false)?;
                let limit2 = cb_val.checked_sub(k1)?;
                let (u2, k2) =
                    self.prove_ule_const_add_tree_inner(dag, b1, limit2, budget - 1, false)?;
                let k_sum = k1.checked_add(k2)?;
                if k_sum > cb_val {
                    return None;
                }
                let c1_n = dag.const_u64(k1);
                let c2_n = dag.const_u64(k2);
                let no_ovf = self.prove_no_overflow_add_depth(dag, c1_n, c2_n, 0)?;
                let sum_n = dag.alu_val(Width::W64, AluOp::Add, c1_n, c2_n);
                let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, a1, b1);
                let s_sum = self.try_emit(
                    dag,
                    Constraint::Ule {
                        a: lhs_alu,
                        b: sum_n,
                    },
                    ProofRule::AddSubOrder {
                        p1: u1,
                        p2: Some(u2),
                        p3: Some(no_ovf),
                    },
                )?;
                let sum_c = dag.const_u64(k_sum);
                let eq_a = self.prove_eq(dag, lhs_alu, a)?;
                let eq_sum = self.prove_eq(dag, sum_n, sum_c)?;
                let u_a_sumc = self.transport_binary_constraint(
                    dag,
                    s_sum,
                    lhs_alu,
                    a,
                    Some(eq_a),
                    sum_n,
                    sum_c,
                    Some(eq_sum),
                    |x, y| Constraint::Ule { a: x, b: y },
                )?;
                Some((u_a_sumc, k_sum))
            })();
            if inner.is_none() {
                self.rollback_to(dag, s0, n0);
            }
            inner
        })();
        if split_res.is_some() {
            return split_res;
        }
        best_direct
    }

    /// Deterministically prove `Ult(a, b)` (`strict = true`) or `Ule(a, b)` (`strict = false`)
    /// where `b == Sub(Const(cb), sub_c)` (or `AddrVal(Const(cb), -k)`) and `a + sub_c` fits
    /// below `cb` via `prove_ule_const_add_tree_inner` on both `a` and `sub_c` (handling deep
    /// `Add`/`AddrVal` trees and slack without recursive search or depth exhaustion).
    pub(super) fn prove_ord_const_sub_add_tree(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        sub_b: u16,
        sub_c: u16,
        b: u16,
        strict: bool,
    ) -> Option<u16> {
        let cb = dag.const_of(sub_b)?;
        let lim = if strict { cb.checked_sub(1)? } else { cb };
        let ma = self.tight_const_max_of(dag, a)?;
        let mc = self.tight_const_max_of(dag, sub_c)?;
        if ma.checked_add(mc)? > lim {
            return None;
        }
        let (s0, n0) = (self.steps.len(), dag.nodes.len());
        let res = (|| {
            let (u_a, ka) = self.prove_ule_const_add_tree_inner(dag, a, lim - mc, 8, false)?;
            let (u_c, kc) =
                self.prove_ule_const_add_tree_inner(dag, sub_c, lim.checked_sub(ka)?, 8, false)?;
            let k_sum = ka.checked_add(kc)?;
            if k_sum > lim {
                return None;
            }
            let c_ka = dag.const_u64(ka);
            let c_kc = dag.const_u64(kc);
            let no_ovf_c = self.try_emit(
                dag,
                Constraint::NoOverflowAdd { a: c_ka, b: c_kc },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            let no_ovf = self.try_emit(
                dag,
                Constraint::NoOverflowAdd { a, b: sub_c },
                ProofRule::OverflowAndRegion {
                    p1: no_ovf_c,
                    p2: Some(u_a),
                    p3: Some(u_c),
                    p4: None,
                },
            )?;
            let sum_ac = dag.alu_val(Width::W64, AluOp::Add, a, sub_c);
            let sum_k = dag.alu_val(Width::W64, AluOp::Add, c_ka, c_kc);
            let s_sum = self.try_emit(
                dag,
                Constraint::Ule {
                    a: sum_ac,
                    b: sum_k,
                },
                ProofRule::AddSubOrder {
                    p1: u_a,
                    p2: Some(u_c),
                    p3: Some(no_ovf_c),
                },
            )?;
            let k_sum_c = dag.const_u64(k_sum);
            let eq_sum = self.try_emit(
                dag,
                Constraint::Eq {
                    a: sum_k,
                    b: k_sum_c,
                },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            let u_ac_ksum = self.try_emit(
                dag,
                Constraint::Ule {
                    a: sum_ac,
                    b: k_sum_c,
                },
                ProofRule::SubstConstraint {
                    c_idx: s_sum,
                    eq_idx: eq_sum,
                },
            )?;
            let diff_bc = dag.alu_val(Width::W64, AluOp::Sub, sub_b, sub_c);
            let s_diff = if strict {
                let ult_c = self.try_emit(
                    dag,
                    Constraint::Ult {
                        a: k_sum_c,
                        b: sub_b,
                    },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                )?;
                let ult_sum = self.try_emit(
                    dag,
                    Constraint::Ult {
                        a: sum_ac,
                        b: sub_b,
                    },
                    ProofRule::OrderBasic {
                        p1: Some(u_ac_ksum),
                        p2: Some(ult_c),
                    },
                )?;
                self.try_emit(
                    dag,
                    Constraint::Ult { a, b: diff_bc },
                    ProofRule::AddSubOrder {
                        p1: no_ovf,
                        p2: Some(ult_sum),
                        p3: None,
                    },
                )?
            } else {
                let ule_sum = if k_sum_c == sub_b {
                    u_ac_ksum
                } else {
                    let ule_c = self.try_emit(
                        dag,
                        Constraint::Ule {
                            a: k_sum_c,
                            b: sub_b,
                        },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    )?;
                    self.try_emit(
                        dag,
                        Constraint::Ule {
                            a: sum_ac,
                            b: sub_b,
                        },
                        ProofRule::OrderBasic {
                            p1: Some(u_ac_ksum),
                            p2: Some(ule_c),
                        },
                    )?
                };
                self.try_emit(
                    dag,
                    Constraint::Ule { a, b: diff_bc },
                    ProofRule::AddSubOrder {
                        p1: no_ovf,
                        p2: Some(ule_sum),
                        p3: None,
                    },
                )?
            };
            if diff_bc == b {
                return Some(s_diff);
            }
            let eq_diff_b = self.prove_eq(dag, diff_bc, b)?;
            let target = if strict {
                Constraint::Ult { a, b }
            } else {
                Constraint::Ule { a, b }
            };
            self.try_emit(
                dag,
                target,
                ProofRule::SubstConstraint {
                    c_idx: s_diff,
                    eq_idx: eq_diff_b,
                },
            )
        })();
        if res.is_none() {
            self.rollback_to(dag, s0, n0);
        }
        res
    }
    /// `ScaledIndexBound`: `a == AddrVal(None, Some(x), sc, -sc*q)` (with `q >= 0`) and ground `b`.
    /// Rewrites `a == MulLo(x - q, sc)`, bounds `x - q <= cb` (`cb == (b - strict) / sc`), then
    /// `MulConstBound` gives `MulLo(x - q, sc) <= sc * cb <= b - strict`.
    pub(super) fn prove_scaled_index_bound(
        &mut self,
        dag: &mut SymDag,
        a: u16,
        b: u16,
        strict: bool,
        depth: u8,
    ) -> Option<u16> {
        let (x, sc, disp, is_addr_form, mul_signed) = match dag.nodes.get(a as usize).copied() {
            Some(SymNode::AddrVal {
                base: None,
                index: Some(x),
                scale: sc,
                disp,
                mask: u64::MAX,
            }) => (x, sc as u64, disp, true, false),
            _ => {
                // `MulLo(x, sc) + d` or `AddrVal(None, Some(x), sc, inner_d) + d` where `+ d` is
                // any chain of `AddrVal(Some(_), None, _, d_i)` / `Add(_, Const(d_i))` displacements
                // (summed).
                let mut cur = a;
                let mut d = 0u64;
                for _ in 0..4 {
                    match dag.nodes.get(cur as usize).copied()? {
                        SymNode::MulLo { .. } => break,
                        SymNode::AddrVal {
                            base: None,
                            index: Some(_),
                            scale,
                            mask: u64::MAX,
                            ..
                        } if scale >= 2 => break,
                        SymNode::AddrVal {
                            base: Some(n),
                            index: None,
                            disp,
                            mask: u64::MAX,
                            ..
                        } => {
                            d = d.wrapping_add(disp);
                            cur = n;
                        }
                        SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: Width::W64,
                            a: p,
                            b: q,
                            cf_in: AbsFlagPub::Const(false),
                        } => match (dag.const_of(p), dag.const_of(q)) {
                            (None, Some(c)) => {
                                d = d.wrapping_add(c);
                                cur = p;
                            }
                            (Some(c), None) => {
                                d = d.wrapping_add(c);
                                cur = q;
                            }
                            _ => return None,
                        },
                        _ => return None,
                    }
                }
                let m_n = cur;
                match dag.nodes.get(m_n as usize).copied()? {
                    SymNode::MulLo {
                        signed,
                        w: Width::W64,
                        a: ma,
                        b: mb,
                    } => {
                        if d >= (1u64 << 32) {
                            return None;
                        }
                        let (x, sc) = match (dag.const_of(ma), dag.const_of(mb)) {
                            (None, Some(c)) => (ma, c),
                            (Some(c), None) => (mb, c),
                            _ => return None,
                        };
                        (x, sc, d, false, signed)
                    }
                    SymNode::AddrVal {
                        base: None,
                        index: Some(ix),
                        scale,
                        disp: inner_d,
                        mask: u64::MAX,
                    } if scale >= 2 => (ix, scale as u64, d.wrapping_add(inner_d), true, false),
                    _ => return None,
                }
            }
        };
        if sc <= 1 || sc >= (1u64 << 32) {
            return None;
        }
        let Some(cl) = dag.const_of(b) else {
            // Symbolic `b`: `x + q_disp <= b / sc` (`Shr` when `sc` is a power of 2, `DivQuot` otherwise)
            // `==> sc * x + top_disp == sc * (x + q_disp) <= sc * (b / sc) <= b`.
            // Allow `disp > sc` (up to 16) only when `b` is directly `ShiftVal(Shl, q, sh)` with
            // `sc == 1 << sh`, keeping general symbolic `Shr`/`DivQuot` queries fast.
            let is_direct_shl = sc.is_power_of_two()
                && matches!(
                    dag.nodes.get(b as usize).copied(),
                    Some(SymNode::ShiftVal {
                        sh_op: ShiftOp::Shl,
                        w: Width::W64,
                        cnt,
                        ..
                    }) if dag.const_of(cnt) == Some(sc.trailing_zeros() as u64)
                );
            let max_disp = if is_direct_shl {
                16
            } else if strict {
                sc - 1
            } else {
                sc
            };
            if disp > max_disp || depth == 0 {
                return None;
            }
            let q_disp = if strict {
                (disp / sc) + 1
            } else if disp == 0 {
                1
            } else {
                disp.div_ceil(sc)
            };
            let top_disp = q_disp.checked_mul(sc)?;
            let sc_n = dag.const_u64(sc);
            let top_disp_n = dag.const_u64(top_disp);
            let xp1 = dag.addr_offset(x, q_disp);
            let (q_n, u_q_max, mul_q, u_mq_b) = if sc.is_power_of_two() {
                let sh = sc.trailing_zeros() as u64;
                let direct_shl = match dag.nodes.get(b as usize).copied() {
                    Some(SymNode::ShiftVal {
                        sh_op: ShiftOp::Shl,
                        w: Width::W64,
                        a: inner_q,
                        cnt,
                    }) if dag.const_of(cnt) == Some(sh) => Some(inner_q),
                    _ => None,
                };
                if let Some(q) = direct_shl {
                    let max_q = dag.const_u64(u64::MAX >> sh);
                    let u_qm = self.prove_ule_depth(dag, q, max_q, depth - 1)?;
                    let mq = dag.mul_lo(Width::W64, false, q, sc_n);
                    let eq_b_mq = self.try_emit(
                        dag,
                        Constraint::Eq { a: b, b: mq },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    )?;
                    let eq_mq_b = self.emit_eq_sym(dag, eq_b_mq)?;
                    let u_mq = self.try_emit(
                        dag,
                        Constraint::Ule { a: mq, b },
                        ProofRule::OrderBasic {
                            p1: Some(eq_mq_b),
                            p2: None,
                        },
                    )?;
                    (q, u_qm, mq, u_mq)
                } else {
                    let sh_n = dag.const_u64(sh);
                    let q = dag.shift_val(Width::W64, ShiftOp::Shr, b, sh_n);
                    let max_q = dag.const_u64(u64::MAX >> sh);
                    let u_qm = self.try_emit(
                        dag,
                        Constraint::Ule { a: q, b: max_q },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    )?;
                    let mq = dag.mul_lo(Width::W64, false, q, sc_n);
                    let align_m = dag.const_u64(!(sc - 1));
                    let and_b = dag.alu_val(Width::W64, AluOp::And, b, align_m);
                    let eq_mq_and = self.try_emit(
                        dag,
                        Constraint::Eq { a: mq, b: and_b },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    )?;
                    let eq_and_mq = self.emit_eq_sym(dag, eq_mq_and)?;
                    let u_and_b = self.try_emit(
                        dag,
                        Constraint::Ule { a: and_b, b },
                        ProofRule::BitwiseShiftMul { p1: None, p2: None },
                    )?;
                    let u_mq = self.try_emit(
                        dag,
                        Constraint::Ule { a: mq, b },
                        ProofRule::SubstConstraint {
                            c_idx: u_and_b,
                            eq_idx: eq_and_mq,
                        },
                    )?;
                    (q, u_qm, mq, u_mq)
                }
            } else {
                let z_n = dag.const_u64(0);
                let q = dag.div_quot(false, Width::W64, b, z_n, sc_n);
                let max_q = dag.const_u64(u64::MAX / sc);
                let u_qm = self.prove_ule_depth(dag, q, max_q, depth - 1)?;
                let mq = dag.mul_lo(Width::W64, false, q, sc_n);
                let u_mq = self.try_emit(
                    dag,
                    Constraint::Ule { a: mq, b },
                    ProofRule::BitwiseShiftMul { p1: None, p2: None },
                )?;
                (q, u_qm, mq, u_mq)
            };
            let u_xp1_q = self.prove_ule_depth(dag, xp1, q_n, depth - 1)?;
            let mul_xp1 = dag.mul_lo(Width::W64, false, xp1, sc_n);
            let u_mxp1_mq = self.try_emit(
                dag,
                Constraint::Ule {
                    a: mul_xp1,
                    b: mul_q,
                },
                ProofRule::BitwiseShiftMul {
                    p1: Some(u_xp1_q),
                    p2: Some(u_q_max),
                },
            )?;
            let u_mxp1_b = self.try_emit(
                dag,
                Constraint::Ule { a: mul_xp1, b },
                ProofRule::OrderBasic {
                    p1: Some(u_mxp1_mq),
                    p2: Some(u_mq_b),
                },
            )?;
            if disp == top_disp && !strict {
                if mul_xp1 == a {
                    return Some(u_mxp1_b);
                }
                if let Some(eq_ma) = self.prove_eq(dag, mul_xp1, a) {
                    if let Some(res) = self.try_emit(
                        dag,
                        Constraint::Ule { a, b },
                        ProofRule::SubstConstraint {
                            c_idx: u_mxp1_b,
                            eq_idx: eq_ma,
                        },
                    ) {
                        return Some(res);
                    }
                }
            }
            let mul_x = dag.mul_lo(Width::W64, mul_signed, x, sc_n);
            let top_addr = dag.addr_offset(mul_x, top_disp);
            let eq_mxp1_top = self.prove_eq(dag, mul_xp1, top_addr)?;
            let u_top_b = self.try_emit(
                dag,
                Constraint::Ule { a: top_addr, b },
                ProofRule::SubstConstraint {
                    c_idx: u_mxp1_b,
                    eq_idx: eq_mxp1_top,
                },
            )?;
            if disp == top_disp && !strict {
                if top_addr == a {
                    return Some(u_top_b);
                }
                let eq_ta = self.prove_eq(dag, top_addr, a)?;
                return self.try_emit(
                    dag,
                    Constraint::Ule { a, b },
                    ProofRule::SubstConstraint {
                        c_idx: u_top_b,
                        eq_idx: eq_ta,
                    },
                );
            }
            // `disp < top_disp`: `mul_x + disp < mul_x + top_disp <= b`, using `NoOverflowAdd(mul_x, top_disp)`.
            let no_ovf_top = self
                .prove_no_overflow_add_depth(dag, mul_x, top_disp_n, depth - 1)
                .or_else(|| {
                    let max_x = (u64::MAX - top_disp) / sc;
                    let max_x_n = dag.const_u64(max_x);
                    let u_x_max = self.prove_ule_depth(dag, x, max_x_n, 2)?;
                    let prod_n = dag.const_u64(max_x * sc);
                    let u_mx_prod = self.try_emit(
                        dag,
                        Constraint::Ule {
                            a: mul_x,
                            b: prod_n,
                        },
                        ProofRule::BitwiseShiftMul {
                            p1: Some(u_x_max),
                            p2: None,
                        },
                    )?;
                    let lim_n = dag.const_u64(u64::MAX - top_disp);
                    let u_mx_lim = if prod_n == lim_n {
                        u_mx_prod
                    } else {
                        let u_pl = self.try_emit(
                            dag,
                            Constraint::Ule {
                                a: prod_n,
                                b: lim_n,
                            },
                            ProofRule::EvalConst {
                                eq1: None,
                                eq2: None,
                                eq3: None,
                            },
                        )?;
                        self.try_emit(
                            dag,
                            Constraint::Ule { a: mul_x, b: lim_n },
                            ProofRule::OrderBasic {
                                p1: Some(u_mx_prod),
                                p2: Some(u_pl),
                            },
                        )?
                    };
                    let no_ovf_const = self.try_emit(
                        dag,
                        Constraint::NoOverflowAdd {
                            a: lim_n,
                            b: top_disp_n,
                        },
                        ProofRule::EvalConst {
                            eq1: None,
                            eq2: None,
                            eq3: None,
                        },
                    )?;
                    let u_td = self.prove_ule_depth(dag, top_disp_n, top_disp_n, 0)?;
                    self.try_emit(
                        dag,
                        Constraint::NoOverflowAdd {
                            a: mul_x,
                            b: top_disp_n,
                        },
                        ProofRule::OverflowAndRegion {
                            p1: no_ovf_const,
                            p2: Some(u_mx_lim),
                            p3: Some(u_td),
                            p4: None,
                        },
                    )
                })?;
            let disp_n = dag.const_u64(disp);
            let ult_d_sc = self.try_emit(
                dag,
                Constraint::Ult {
                    a: disp_n,
                    b: top_disp_n,
                },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            let u_mx_mx = self.prove_ule_depth(dag, mul_x, mul_x, 0)?;
            let lhs_alu = dag.alu_val(Width::W64, AluOp::Add, mul_x, disp_n);
            let top_alu = dag.alu_val(Width::W64, AluOp::Add, mul_x, top_disp_n);
            let ult_alu = self.try_emit(
                dag,
                Constraint::Ult {
                    a: lhs_alu,
                    b: top_alu,
                },
                ProofRule::AddSubOrder {
                    p1: u_mx_mx,
                    p2: Some(ult_d_sc),
                    p3: Some(no_ovf_top),
                },
            )?;
            let eq_la = self.prove_eq(dag, lhs_alu, a)?;
            let eq_tt = self.prove_eq(dag, top_alu, top_addr)?;
            let ult_a_top = self.transport_binary_constraint(
                dag,
                ult_alu,
                lhs_alu,
                a,
                Some(eq_la),
                top_alu,
                top_addr,
                Some(eq_tt),
                |p, q| Constraint::Ult { a: p, b: q },
            )?;
            let ult_a_b = self.try_emit(
                dag,
                Constraint::Ult { a, b },
                ProofRule::OrderBasic {
                    p1: Some(ult_a_top),
                    p2: Some(u_top_b),
                },
            )?;
            if strict {
                return Some(ult_a_b);
            }
            return self.try_emit(
                dag,
                Constraint::Ule { a, b },
                ProofRule::OrderBasic {
                    p1: Some(ult_a_b),
                    p2: None,
                },
            );
        };
        let lim = if strict { cl.checked_sub(1)? } else { cl };
        let sc64 = sc;
        let k = 0u64.wrapping_sub(disp);
        // `a == sc * (x - q) + r` with `0 <= r < sc` (negative `disp`) or `q == 0, r == disp`.
        let (q, r) = if disp == 0 {
            (0u64, 0u64)
        } else if is_addr_form && k < (1u64 << 32) {
            let q = k.div_ceil(sc64);
            (q, q * sc64 - k)
        } else if disp < (1u64 << 32) {
            (0u64, disp)
        } else {
            return None;
        };
        let lim = lim.checked_sub(r)?;
        let y = if q == 0 {
            x
        } else {
            dag.addr_offset(x, 0u64.wrapping_sub(q))
        };
        let sc_n = dag.const_u64(sc64);
        let m = dag.mul_lo(Width::W64, if q == 0 { mul_signed } else { false }, y, sc_n);
        let r_n = dag.const_u64(r);
        let lhs = if r == 0 {
            m
        } else {
            dag.alu_val(Width::W64, AluOp::Add, m, r_n)
        };
        let eq_m_a = self.prove_eq(dag, lhs, a)?;
        let cb = lim / sc64;
        let cb_n = dag.const_u64(cb);
        let ule_y = if q == 0 {
            let y_is_divrem_like = match dag.nodes.get(y as usize).copied() {
                Some(SymNode::DivRem { signed: false, .. }) => true,
                Some(SymNode::AluVal {
                    bin_op: AluOp::And,
                    w: Width::W64,
                    a: ax,
                    b: bx,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    (dag.const_of(bx).is_some()
                        && matches!(
                            dag.nodes.get(ax as usize).copied(),
                            Some(SymNode::DivRem { signed: false, .. })
                        ))
                        || (dag.const_of(ax).is_some()
                            && matches!(
                                dag.nodes.get(bx as usize).copied(),
                                Some(SymNode::DivRem { signed: false, .. })
                            ))
                }
                _ => false,
            };
            let sub_d = if y_is_divrem_like {
                depth.max(1)
            } else {
                depth.saturating_sub(1)
            };
            match self.prove_ule_depth(dag, y, cb_n, sub_d) {
                Some(s) => s,
                None => self.prove_ule_sub_const(dag, y, cb, depth)?,
            }
        } else if let Some(s) = self.find_step(&Constraint::Ule { a: y, b: cb_n }) {
            s
        } else {
            // `Ule(q, x) ==> Ule(x - q, x)` (`AddSubOrder`), then `Ule(x, cb)` transitivity.
            let q_n = dag.const_u64(q);
            let ule_q_x = self.prove_ule_depth(dag, q_n, x, depth.saturating_sub(1))?;
            let ule_y_x = self.try_emit(
                dag,
                Constraint::Ule { a: y, b: x },
                ProofRule::AddSubOrder {
                    p1: ule_q_x,
                    p2: None,
                    p3: None,
                },
            )?;
            let ule_x_cb = self.prove_ule_depth(dag, x, cb_n, depth.saturating_sub(1))?;
            self.try_emit(
                dag,
                Constraint::Ule { a: y, b: cb_n },
                ProofRule::OrderBasic {
                    p1: Some(ule_y_x),
                    p2: Some(ule_x_cb),
                },
            )?
        };
        let cr = cb.checked_mul(sc64)?;
        let cr_n = dag.const_u64(cr);
        let ule_m = self.try_emit(
            dag,
            Constraint::Ule { a: m, b: cr_n },
            ProofRule::BitwiseShiftMul {
                p1: Some(ule_y),
                p2: None,
            },
        )?;
        let (top_n, ule_top) = if r == 0 {
            (cr_n, ule_m)
        } else {
            let ule_rr = self.prove_ule_depth(dag, r_n, r_n, 0)?;
            let no_ovf = self.prove_no_overflow_add_depth(dag, cr_n, r_n, 1)?;
            let top = dag.alu_val(Width::W64, AluOp::Add, cr_n, r_n);
            let s = self.try_emit(
                dag,
                Constraint::Ule { a: lhs, b: top },
                ProofRule::AddSubOrder {
                    p1: ule_m,
                    p2: Some(ule_rr),
                    p3: Some(no_ovf),
                },
            )?;
            let top_c = dag.const_u64(cr.checked_add(r)?);
            let eq_top = self.prove_eq(dag, top, top_c)?;
            let s_c = self.try_emit(
                dag,
                Constraint::Ule { a: lhs, b: top_c },
                ProofRule::SubstConstraint {
                    c_idx: s,
                    eq_idx: eq_top,
                },
            )?;
            (top_c, s_c)
        };
        let rel_m = if strict {
            let ult_cr_b = self.try_emit(
                dag,
                Constraint::Ult { a: top_n, b },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            self.try_emit(
                dag,
                Constraint::Ult { a: lhs, b },
                ProofRule::OrderBasic {
                    p1: Some(ule_top),
                    p2: Some(ult_cr_b),
                },
            )?
        } else if top_n == b {
            ule_top
        } else {
            let ule_cr_b = self.try_emit(
                dag,
                Constraint::Ule { a: top_n, b },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            self.try_emit(
                dag,
                Constraint::Ule { a: lhs, b },
                ProofRule::OrderBasic {
                    p1: Some(ule_top),
                    p2: Some(ule_cr_b),
                },
            )?
        };
        let target = if strict {
            Constraint::Ult { a, b }
        } else {
            Constraint::Ule { a, b }
        };
        self.try_emit(
            dag,
            target,
            ProofRule::SubstConstraint {
                c_idx: rel_m,
                eq_idx: eq_m_a,
            },
        )
    }
}
