//! Proof-step rule checkers: substitution, congruence, constants, order, overflow, and bitwise.

use super::dag::*;
use super::proof_lemmas::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use vstd::prelude::*;

verus! {

// ----------------------------------------------------------------------------
// Executable Node Pattern Helpers & Modular Rule Checkers
// ----------------------------------------------------------------------------

pub open spec fn spec_is_const_node(n: SymNode, val: u64) -> bool {
    match n {
        SymNode::Const(c) => c == val,
        _ => false,
    }
}

pub(crate) fn is_const_node_exec(nodes: &[SymNode], idx: u16, val: u64) -> (ok: bool)
    requires
        (idx as int) < nodes@.len(),
    ensures
        ok == spec_is_const_node(nodes@[idx as int], val),
        ok ==> (forall|env: PubEnv| #[trigger] spec_eval_node(nodes@, idx as nat, env) == val),
{
    match nodes[idx as usize] {
        SymNode::Const(c) => {
            if c == val {
                proof { reveal(spec_eval_node); }
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Recognizes any `SymNode` at `idx` that computes `a + b` (modulo `2^64`).
pub(crate) fn is_add64_node_exec(nodes: &[SymNode], idx: u16, a: u16, b: u16) -> (ok: bool)
    requires
        (idx as int) < nodes@.len(),
        (a as int) < (idx as int),
        (b as int) < (idx as int),
    ensures
        ok ==> (forall|env: PubEnv|
            #[trigger] spec_eval_node(nodes@, idx as nat, env)
                == spec_eval_node(nodes@, a as nat, env).wrapping_add(spec_eval_node(nodes@, b as nat, env))),
{
    match nodes[idx as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: x, b: y, cf_in: AbsFlagPub::Const(false) } => {
            if (x == a && y == b) || (x == b && y == a) {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        #[trigger] spec_eval_node(nodes@, idx as nat, env)
                            == spec_eval_node(nodes@, a as nat, env).wrapping_add(spec_eval_node(nodes@, b as nat, env))
                    by {
                        let va = spec_eval_node(nodes@, a as nat, env);
                        let vb = spec_eval_node(nodes@, b as nat, env);
                        lemma_alu_w64_val_props(va, vb);
                        lemma_alu_w64_val_props(vb, va);
                        lemma_bv_ring_basic(va, vb, 0u64);
                    };
                }
                true
            } else {
                false
            }
        }
        SymNode::AddrVal { base: Some(x), index: Some(y), scale: 1, disp: 0, mask: u64::MAX } => {
            if (x == a && y == b) || (x == b && y == a) {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        #[trigger] spec_eval_node(nodes@, idx as nat, env)
                            == spec_eval_node(nodes@, a as nat, env).wrapping_add(spec_eval_node(nodes@, b as nat, env))
                    by {
                        let va = spec_eval_node(nodes@, a as nat, env);
                        let vb = spec_eval_node(nodes@, b as nat, env);
                        lemma_bv_ring_basic(va, vb, 0u64);
                        lemma_bv_ring_basic(vb, va, 0u64);
                        lemma_bv_ring_basic(va.wrapping_add(vb), 0u64, 0u64);
                    };
                }
                true
            } else {
                false
            }
        }
        SymNode::AddrVal { base: Some(x), index: None, scale: _, disp, mask: u64::MAX } => {
            if x == a && is_const_node_exec(nodes, b, disp) {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        #[trigger] spec_eval_node(nodes@, idx as nat, env)
                            == spec_eval_node(nodes@, a as nat, env).wrapping_add(spec_eval_node(nodes@, b as nat, env))
                    by {
                        let va = spec_eval_node(nodes@, a as nat, env);
                        lemma_bv_ring_basic(va, disp, 0u64);
                        lemma_bv_ring_basic(va.wrapping_add(disp), 0u64, 0u64);
                    };
                }
                true
            } else if x == b && is_const_node_exec(nodes, a, disp) {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        #[trigger] spec_eval_node(nodes@, idx as nat, env)
                            == spec_eval_node(nodes@, a as nat, env).wrapping_add(spec_eval_node(nodes@, b as nat, env))
                    by {
                        let vb = spec_eval_node(nodes@, b as nat, env);
                        lemma_bv_ring_basic(vb, disp, 0u64);
                        lemma_bv_ring_basic(vb.wrapping_add(disp), 0u64, 0u64);
                    };
                }
                true
            } else {
                false
            }
        }
        SymNode::AddrVal { base: None, index: Some(x), scale: 1, disp, mask: u64::MAX } => {
            if x == a && is_const_node_exec(nodes, b, disp) {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        #[trigger] spec_eval_node(nodes@, idx as nat, env)
                            == spec_eval_node(nodes@, a as nat, env).wrapping_add(spec_eval_node(nodes@, b as nat, env))
                    by {
                        let va = spec_eval_node(nodes@, a as nat, env);
                        lemma_bv_ring_basic(0u64, va, disp);
                        lemma_bv_ring_basic(va, disp, 0u64);
                        lemma_bv_ring_basic(va.wrapping_add(disp), 0u64, 0u64);
                    };
                }
                true
            } else if x == b && is_const_node_exec(nodes, a, disp) {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        #[trigger] spec_eval_node(nodes@, idx as nat, env)
                            == spec_eval_node(nodes@, a as nat, env).wrapping_add(spec_eval_node(nodes@, b as nat, env))
                    by {
                        let vb = spec_eval_node(nodes@, b as nat, env);
                        lemma_bv_ring_basic(0u64, vb, disp);
                        lemma_bv_ring_basic(vb, disp, 0u64);
                        lemma_bv_ring_basic(vb.wrapping_add(disp), 0u64, 0u64);
                    };
                }
                true
            } else {
                false
            }
        }
        SymNode::UnaryVal { un_op: UnaryOp::Inc, w: Width::W64, a: x } => {
            if x == a && is_const_node_exec(nodes, b, 1) {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        #[trigger] spec_eval_node(nodes@, idx as nat, env)
                            == spec_eval_node(nodes@, a as nat, env).wrapping_add(spec_eval_node(nodes@, b as nat, env))
                    by {
                        lemma_alu_w64_val_props(spec_eval_node(nodes@, a as nat, env), 1u64);
                    };
                }
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Recognizes any `SymNode` at `idx` that computes `a - b` (modulo `2^64`).
pub(crate) fn is_sub64_node_exec(nodes: &[SymNode], idx: u16, a: u16, b: u16) -> (ok: bool)
    requires
        (idx as int) < nodes@.len(),
        (a as int) < (idx as int),
        (b as int) < (idx as int),
    ensures
        ok ==> (forall|env: PubEnv|
            #[trigger] spec_eval_node(nodes@, idx as nat, env)
                == spec_eval_node(nodes@, a as nat, env).wrapping_sub(spec_eval_node(nodes@, b as nat, env))),
{
    match nodes[idx as usize] {
        SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: x, b: y, cf_in: AbsFlagPub::Const(false) } => {
            if x == a && y == b {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        #[trigger] spec_eval_node(nodes@, idx as nat, env)
                            == spec_eval_node(nodes@, a as nat, env).wrapping_sub(spec_eval_node(nodes@, b as nat, env))
                    by {
                        lemma_alu_w64_val_props(spec_eval_node(nodes@, a as nat, env), spec_eval_node(nodes@, b as nat, env));
                    };
                }
                true
            } else {
                false
            }
        }
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: x, b: y, cf_in: AbsFlagPub::Const(false) } => {
            if x == a && (y as usize) < (idx as usize) {
                if let (SymNode::Const(cb), SymNode::Const(cy)) = (nodes[b as usize], nodes[y as usize]) {
                    if cy == 0u64.wrapping_sub(cb) {
                        proof {
                            reveal(spec_eval_node);
                            assert forall|env: PubEnv|
                                #[trigger] spec_eval_node(nodes@, idx as nat, env)
                                    == spec_eval_node(nodes@, a as nat, env).wrapping_sub(spec_eval_node(nodes@, b as nat, env))
                            by {
                                let va = spec_eval_node(nodes@, a as nat, env);
                                let vb = spec_eval_node(nodes@, b as nat, env);
                                let vy = spec_eval_node(nodes@, y as nat, env);
                                assert(vb == cb) by { reveal(spec_eval_node); };
                                assert(vy == cy) by { reveal(spec_eval_node); };
                                lemma_alu_w64_val_props(va, vy);
                                lemma_bv_ring_basic(va, vb, 0u64);
                            };
                        }
                        return true;
                    }
                }
            }
            false
        }
        SymNode::AddrVal { base: Some(x), index: None, scale: _, disp, mask: u64::MAX } => {
            if x == a {
                if let SymNode::Const(cb) = nodes[b as usize] {
                    if disp == 0u64.wrapping_sub(cb) {
                        proof {
                            reveal(spec_eval_node);
                            assert forall|env: PubEnv|
                                #[trigger] spec_eval_node(nodes@, idx as nat, env)
                                    == spec_eval_node(nodes@, a as nat, env).wrapping_sub(spec_eval_node(nodes@, b as nat, env))
                            by {
                                let va = spec_eval_node(nodes@, a as nat, env);
                                let vb = spec_eval_node(nodes@, b as nat, env);
                                assert(vb == cb) by { reveal(spec_eval_node); };
                                lemma_bv_ring_basic(va, disp, 0u64);
                                lemma_bv_ring_basic(va, vb, 0u64);
                                lemma_bv_ring_basic(va.wrapping_sub(vb), 0u64, 0u64);
                            };
                        }
                        return true;
                    }
                }
            }
            false
        }
        SymNode::UnaryVal { un_op: UnaryOp::Dec, w: Width::W64, a: x } => {
            if x == a && is_const_node_exec(nodes, b, 1) {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        #[trigger] spec_eval_node(nodes@, idx as nat, env)
                            == spec_eval_node(nodes@, a as nat, env).wrapping_sub(spec_eval_node(nodes@, b as nat, env))
                    by {
                        lemma_alu_w64_val_props(spec_eval_node(nodes@, a as nat, env), 1u64);
                    };
                }
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

fn check_slot_subst(c_slot: u16, out_slot: u16, lhs: u16, rhs: u16) -> (ok: bool)
    ensures ok == (out_slot == c_slot || (c_slot == lhs && out_slot == rhs)),
{
    out_slot == c_slot || (c_slot == lhs && out_slot == rhs)
}

pub(crate) fn check_rule_subst(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    c_idx: u16,
    eq_idx: u16,
) -> (ok: bool)
    requires
        step_idx <= steps@.len(),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if (c_idx as usize) >= step_idx || (eq_idx as usize) >= step_idx {
        return false;
    }
    let (lhs, rhs) = match steps[eq_idx as usize].out {
        Constraint::Eq { a, b } => (a, b),
        _ => return false,
    };
    let src = steps[c_idx as usize].out;
    let ok = match (src, out) {
        (Constraint::Eq { a: a1, b: b1 }, Constraint::Eq { a: a2, b: b2 })
        | (Constraint::Ne { a: a1, b: b1 }, Constraint::Ne { a: a2, b: b2 })
        | (Constraint::Ule { a: a1, b: b1 }, Constraint::Ule { a: a2, b: b2 })
        | (Constraint::Ult { a: a1, b: b1 }, Constraint::Ult { a: a2, b: b2 })
        | (Constraint::NoOverflowAdd { a: a1, b: b1 }, Constraint::NoOverflowAdd { a: a2, b: b2 })
        | (Constraint::RegionValid { base: a1, len: b1 }, Constraint::RegionValid { base: a2, len: b2 }) =>
            check_slot_subst(a1, a2, lhs, rhs) && check_slot_subst(b1, b2, lhs, rhs),
        (
            Constraint::Disjoint { b1: x1, l1: y1, b2: x2, l2: y2 },
            Constraint::Disjoint { b1: u1, l1: v1, b2: u2, l2: v2 },
        ) =>
            check_slot_subst(x1, u1, lhs, rhs)
            && check_slot_subst(y1, v1, lhs, rhs)
            && check_slot_subst(x2, u2, lhs, rhs)
            && check_slot_subst(y2, v2, lhs, rhs),
        (Constraint::FlagEq { flag_node: f1, val: v1 }, Constraint::FlagEq { flag_node: f2, val: v2 }) =>
            v1 == v2 && check_slot_subst(f1, f2, lhs, rhs),
        (
            Constraint::DivValid { signed: s1, w: w1, lo: l1, hi: h1, div: d1 },
            Constraint::DivValid { signed: s2, w: w2, lo: l2, hi: h2, div: d2 },
        ) =>
            s1 == s2
            && width_eq_exec(w1, w2)
            && check_slot_subst(l1, l2, lhs, rhs)
            && check_slot_subst(h1, h2, lhs, rhs)
            && check_slot_subst(d1, d2, lhs, rhs),
        _ => false,
    };
    if ok {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                implies #[trigger] spec_eval_constraint(nodes@, out, env)
            by {
                assert(spec_eval_constraint(nodes@, steps@[eq_idx as int].out, env));
                assert(spec_eval_constraint(nodes@, steps@[c_idx as int].out, env));
            };
        }
    }
    ok
}

fn check_child_eq_exec(
    nodes: &[SymNode],
    x: u16,
    y: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    eq1: Option<u16>,
    eq2: Option<u16>,
    eq3: Option<u16>,
) -> (ok: bool)
    requires step_idx <= steps@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            #[trigger] spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> spec_eval_node(nodes@, x as nat, env) == spec_eval_node(nodes@, y as nat, env)),
{
    if x == y {
        return true;
    }
    let want = Constraint::Eq { a: x, b: y };
    if let Some(i1) = eq1 {
        if (i1 as usize) < step_idx && constraint_eq_exec(steps[i1 as usize].out, want) {
            proof {
                assert forall|env: PubEnv|
                    #[trigger] spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies spec_eval_node(nodes@, x as nat, env) == spec_eval_node(nodes@, y as nat, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                };
            }
            return true;
        }
    }
    if let Some(i2) = eq2 {
        if (i2 as usize) < step_idx && constraint_eq_exec(steps[i2 as usize].out, want) {
            proof {
                assert forall|env: PubEnv|
                    #[trigger] spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies spec_eval_node(nodes@, x as nat, env) == spec_eval_node(nodes@, y as nat, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                };
            }
            return true;
        }
    }
    if let Some(i3) = eq3 {
        if (i3 as usize) < step_idx && constraint_eq_exec(steps[i3 as usize].out, want) {
            proof {
                assert forall|env: PubEnv|
                    #[trigger] spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies spec_eval_node(nodes@, x as nat, env) == spec_eval_node(nodes@, y as nat, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[i3 as int].out, env));
                };
            }
            return true;
        }
    }
    false
}

#[verifier::rlimit(25)]
pub(crate) fn check_rule_congruence(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    eq1: Option<u16>,
    eq2: Option<u16>,
    eq3: Option<u16>,
    feq: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    let (na, nb) = match out {
        Constraint::Eq { a, b } => (a, b),
        _ => return false,
    };
    if let Some(i) = eq1 { if (i as usize) >= step_idx { return false; } }
    if let Some(i) = eq2 { if (i as usize) >= step_idx { return false; } }
    if let Some(i) = eq3 { if (i as usize) >= step_idx { return false; } }
    if let Some(i) = feq { if (i as usize) >= step_idx { return false; } }

    let da = nodes[na as usize];
    let db = nodes[nb as usize];
    proof {
        assert(spec_node_wf(nodes@[na as int], na as int, num_vars as int));
        assert(spec_node_wf(nodes@[nb as int], nb as int, num_vars as int));
    }

    // Special case: PackBytes(SymByte(x,0)..SymByte(x,7)) == x
    if let SymNode::PackBytes {
        b0: AbsBytePub::SymByte { node: n0, byte_idx: 0 },
        b1: AbsBytePub::SymByte { node: n1, byte_idx: 1 },
        b2: AbsBytePub::SymByte { node: n2, byte_idx: 2 },
        b3: AbsBytePub::SymByte { node: n3, byte_idx: 3 },
        b4: AbsBytePub::SymByte { node: n4, byte_idx: 4 },
        b5: AbsBytePub::SymByte { node: n5, byte_idx: 5 },
        b6: AbsBytePub::SymByte { node: n6, byte_idx: 6 },
        b7: AbsBytePub::SymByte { node: n7, byte_idx: 7 },
    } = da {
        if n0 == nb && n1 == nb && n2 == nb && n3 == nb && n4 == nb && n5 == nb && n6 == nb && n7 == nb {
            proof {
                reveal(spec_eval_node);
                reveal(spec_eval_pack_bytes_u64);
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    lemma_extract_pack_roundtrip_u64(spec_eval_node(nodes@, nb as nat, env));
                };
            }
            return true;
        }
    }

    let ok = match (da, db) {
        (SymNode::Const(c1), SymNode::Const(c2)) => c1 == c2,
        (SymNode::Var(v1), SymNode::Var(v2)) => v1 == v2,
        (
            SymNode::AluVal { bin_op: o1, w: w1, a: a1, b: b1, cf_in: c1 },
            SymNode::AluVal { bin_op: o2, w: w2, a: a2, b: b2, cf_in: c2 },
        ) =>
            alu_op_eq_exec(o1, o2)
            && width_eq_exec(w1, w2)
            && check_child_eq_exec(nodes, a1, a2, steps, step_idx, eq1, eq2, eq3)
            && check_child_eq_exec(nodes, b1, b2, steps, step_idx, eq1, eq2, eq3)
            && abs_flag_pub_eq_exec(c1, c2),
        (
            SymNode::UnaryVal { un_op: o1, w: w1, a: a1 },
            SymNode::UnaryVal { un_op: o2, w: w2, a: a2 },
        ) =>
            unary_op_eq_exec(o1, o2)
            && width_eq_exec(w1, w2)
            && check_child_eq_exec(nodes, a1, a2, steps, step_idx, eq1, eq2, eq3),
        (
            SymNode::ShiftVal { sh_op: o1, w: w1, a: a1, cnt: c1 },
            SymNode::ShiftVal { sh_op: o2, w: w2, a: a2, cnt: c2 },
        ) =>
            shift_op_eq_exec(o1, o2)
            && width_eq_exec(w1, w2)
            && check_child_eq_exec(nodes, a1, a2, steps, step_idx, eq1, eq2, eq3)
            && check_child_eq_exec(nodes, c1, c2, steps, step_idx, eq1, eq2, eq3),
        (
            SymNode::SignExt { src_w: s1, dst_w: d1, a: a1 },
            SymNode::SignExt { src_w: s2, dst_w: d2, a: a2 },
        ) =>
            width_eq_exec(s1, s2)
            && width_eq_exec(d1, d2)
            && check_child_eq_exec(nodes, a1, a2, steps, step_idx, eq1, eq2, eq3),
        (
            SymNode::AddrVal { base: b1, index: ix1, scale: s1, disp: d1, mask: m1 },
            SymNode::AddrVal { base: b2, index: ix2, scale: s2, disp: d2, mask: m2 },
        ) => {
            let bok = match (b1, b2) {
                (None, None) => true,
                (Some(x), Some(y)) => check_child_eq_exec(nodes, x, y, steps, step_idx, eq1, eq2, eq3),
                _ => false,
            };
            let iok = match (ix1, ix2) {
                (None, None) => true,
                (Some(x), Some(y)) => check_child_eq_exec(nodes, x, y, steps, step_idx, eq1, eq2, eq3),
                _ => false,
            };
            bok && iok && s1 == s2 && d1 == d2 && m1 == m2
        }
        (
            SymNode::MulLo { signed: s1, w: w1, a: a1, b: b1 },
            SymNode::MulLo { signed: s2, w: w2, a: a2, b: b2 },
        ) =>
            s1 == s2
            && width_eq_exec(w1, w2)
            && check_child_eq_exec(nodes, a1, a2, steps, step_idx, eq1, eq2, eq3)
            && check_child_eq_exec(nodes, b1, b2, steps, step_idx, eq1, eq2, eq3),
        (
            SymNode::LoadPub { addr: a1, w: w1 },
            SymNode::LoadPub { addr: a2, w: w2 },
        ) =>
            width_eq_exec(w1, w2) && check_child_eq_exec(nodes, a1, a2, steps, step_idx, eq1, eq2, eq3),
        (
            SymNode::Ite { cond: c1, t_val: t1, f_val: f1 },
            SymNode::Ite { cond: c2, t_val: t2, f_val: f2 },
        ) =>
            abs_flag_pub_eq_exec(c1, c2)
            && check_child_eq_exec(nodes, t1, t2, steps, step_idx, eq1, eq2, eq3)
            && check_child_eq_exec(nodes, f1, f2, steps, step_idx, eq1, eq2, eq3),
        _ => false,
    };
    if ok {
        proof {
            reveal(spec_eval_node);
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                implies #[trigger] spec_eval_constraint(nodes@, out, env)
            by {};
        }
    }
    ok
}

fn resolve_const_val_exec(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    step_idx: usize,
    n: u16,
    eq_hint: Option<u16>,
) -> (res: Option<u64>)
    requires
        (n as int) < nodes@.len(),
        step_idx <= steps@.len(),
    ensures
        res.is_some() ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_node(nodes@, n as nat, env) == res.unwrap()),
{
    if let SymNode::Const(c) = nodes[n as usize] {
        proof {
            reveal(spec_eval_node);
        }
        return Some(c);
    }
    if let Some(eidx) = eq_hint {
        if (eidx as usize) < step_idx {
            if let Constraint::Eq { a, b } = steps[eidx as usize].out {
                if a == n && (b as usize) < nodes.len() {
                    if let SymNode::Const(c) = nodes[b as usize] {
                        proof {
                            reveal(spec_eval_node);
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_node(nodes@, n as nat, env) == c
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[eidx as int].out, env));
                            };
                        }
                        return Some(c);
                    }
                }
            }
        }
    }
    None
}

fn resolve_abs_flag_const_exec(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    step_idx: usize,
    flag_node: u16,
    af: AbsFlag,
    eq1: Option<u16>,
    eq2: Option<u16>,
) -> (res: SecBit)
    requires
        (flag_node as int) <= nodes@.len(),
        step_idx <= steps@.len(),
    ensures
        forall|env: PubEnv|
            #[trigger] spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> spec_sec_bit_approx(
                    res,
                    match af {
                        AbsFlag::Secret => SecBit::Secret,
                        AbsFlag::Const(b) => SecBit::Public(b),
                        AbsFlag::Sym(n) => if (n as nat) < (flag_node as nat) {
                            SecBit::Public(spec_eval_node(nodes@, n as nat, env) != 0u64)
                        } else {
                            SecBit::Secret
                        },
                    },
                ),
{
    match af {
        AbsFlag::Secret => SecBit::Secret,
        AbsFlag::Const(b) => SecBit::Public(b),
        AbsFlag::Sym(n) => {
            if (n as usize) >= (flag_node as usize) {
                return SecBit::Secret;
            }
            if let Some(i1) = eq1 {
                if (i1 as usize) < step_idx {
                    if let Constraint::FlagEq { flag_node: fn1, val: v1 } = steps[i1 as usize].out {
                        if fn1 == n {
                            proof {
                                assert forall|env: PubEnv|
                                    #[trigger] spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies (spec_eval_node(nodes@, n as nat, env) != 0u64) == v1
                                by {
                                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                };
                            }
                            return SecBit::Public(v1);
                        }
                    }
                }
            }
            if let Some(i2) = eq2 {
                if (i2 as usize) < step_idx {
                    if let Constraint::FlagEq { flag_node: fn2, val: v2 } = steps[i2 as usize].out {
                        if fn2 == n {
                            proof {
                                assert forall|env: PubEnv|
                                    #[trigger] spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies (spec_eval_node(nodes@, n as nat, env) != 0u64) == v2
                                by {
                                    assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                                };
                            }
                            return SecBit::Public(v2);
                        }
                    }
                }
            }
            SecBit::Secret
        }
    }
}

fn check_rule_eval_const_rel(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    eq1: Option<u16>,
    eq2: Option<u16>,
    eq3: Option<u16>,
) -> (ok: bool)
    requires
        step_idx <= steps@.len(),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    match out {
        Constraint::Ule { a, b } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, a, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, b, eq2),
            ) {
                (Some(va), Some(vb)) => va <= vb,
                _ => false,
            }
        }
        Constraint::Ult { a, b } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, a, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, b, eq2),
            ) {
                (Some(va), Some(vb)) => va < vb,
                _ => false,
            }
        }
        Constraint::Ne { a, b } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, a, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, b, eq2),
            ) {
                (Some(va), Some(vb)) => va != vb,
                _ => false,
            }
        }
        Constraint::NoOverflowAdd { a, b } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, a, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, b, eq2),
            ) {
                (Some(va), Some(vb)) => va <= u64::MAX - vb,
                _ => false,
            }
        }
        Constraint::RegionValid { base, len } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, base, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, len, eq2),
            ) {
                (Some(vb), Some(vl)) => (vb as u128) + (vl as u128) <= 0x1_0000_0000_0000_0000u128,
                _ => false,
            }
        }
        Constraint::Disjoint { b1, l1, b2, l2 } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, b1, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, l1, None),
                resolve_const_val_exec(nodes, steps, step_idx, b2, eq2),
                resolve_const_val_exec(nodes, steps, step_idx, l2, None),
            ) {
                (Some(vb1), Some(vl1), Some(vb2), Some(vl2)) =>
                    vl1 == 0
                    || vl2 == 0
                    || (vb1 as u128) + (vl1 as u128) <= (vb2 as u128)
                    || (vb2 as u128) + (vl2 as u128) <= (vb1 as u128),
                _ => false,
            }
        }
        Constraint::DivValid { signed, w, lo, hi, div } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, lo, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, hi, eq2),
                resolve_const_val_exec(nodes, steps, step_idx, div, eq3),
            ) {
                (Some(vlo), Some(vhi), Some(vdiv)) => compute_div(signed, w, vlo, vhi, vdiv).is_some(),
                _ => false,
            }
        }
        _ => false,
    }
}

fn check_rule_eval_const_eq(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    a: u16,
    b: u16,
    eq1: Option<u16>,
    eq2: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        out == (Constraint::Eq { a, b }),
        (a as int) < nodes@.len(),
        (b as int) < nodes@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    let vc = match nodes[b as usize] {
        SymNode::Const(c) => c,
        _ => return false,
    };
    proof {
        assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int));
    }
    match nodes[a as usize] {
        SymNode::Const(ca) => {
            if ca == vc {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        lemma_eval_const_node(nodes@, a as nat, ca, env);
                        lemma_eval_const_node(nodes@, b as nat, vc, env);
                    };
                }
                true
            } else {
                false
            }
        }
        SymNode::AluVal { bin_op, w, a: x, b: y, cf_in: AbsFlagPub::Const(cf_b) } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, x, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, y, eq2),
            ) {
                (Some(vx), Some(vy)) => {
                    let res = compute_alu(bin_op, w, vx, vy, cf_b, false).0;
                    if res == vc {
                        proof {
                            reveal(spec_eval_alu_val);
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, bin_op, w, x, y, cf_b, env);
                                lemma_eval_const_node(nodes@, b as nat, vc, env);
                                let _ = spec_eval_node(nodes@, x as nat, env);
                                let _ = spec_eval_node(nodes@, y as nat, env);
                            };
                        }
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        SymNode::UnaryVal { un_op, w, a: x } => {
            match resolve_const_val_exec(nodes, steps, step_idx, x, eq1) {
                Some(vx) => {
                    let res = compute_unary(un_op, w, vx, dummy_arch_flags_exec()).0;
                    if res == vc {
                        proof {
                            reveal(spec_eval_unary_val);
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_unary_val_node(nodes@, num_vars as int, a as nat, un_op, w, x, env);
                                lemma_eval_const_node(nodes@, b as nat, vc, env);
                                let _ = spec_eval_node(nodes@, x as nat, env);
                            };
                        }
                        true
                    } else {
                        false
                    }
                }
                None => false,
            }
        }
        SymNode::ShiftVal { sh_op, w, a: x, cnt } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, x, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, cnt, eq2),
            ) {
                (Some(vx), Some(vcnt)) => {
                    let res = compute_shift(sh_op, w, vx, extract_byte(vcnt, 0), dummy_arch_flags_exec()).0;
                    if res == vc {
                        proof {
                            reveal(spec_eval_shift_val);
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_shift_val_node(nodes@, num_vars as int, a as nat, sh_op, w, x, cnt, env);
                                lemma_eval_const_node(nodes@, b as nat, vc, env);
                                let _ = spec_eval_node(nodes@, x as nat, env);
                                let _ = spec_eval_node(nodes@, cnt as nat, env);
                            };
                        }
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        SymNode::SignExt { src_w, dst_w, a: x } => {
            match resolve_const_val_exec(nodes, steps, step_idx, x, eq1) {
                Some(vx) => {
                    let res = sign_extend_val(vx, src_w, dst_w);
                    if res == vc {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_sign_ext_node(nodes@, num_vars as int, a as nat, src_w, dst_w, x, env);
                                lemma_eval_const_node(nodes@, b as nat, vc, env);
                                let _ = spec_eval_node(nodes@, x as nat, env);
                            };
                        }
                        true
                    } else {
                        false
                    }
                }
                None => false,
            }
        }
        SymNode::AddrVal { base, index, scale, disp, mask } => {
            let bv_opt = match base {
                None => Some(0u64),
                Some(bn) => resolve_const_val_exec(nodes, steps, step_idx, bn, eq1),
            };
            let iv_opt = match index {
                None => Some(0u64),
                Some(ixn) => match resolve_const_val_exec(nodes, steps, step_idx, ixn, eq2) {
                    Some(v) => Some(v.wrapping_mul(scale as u64)),
                    None => None,
                },
            };
            match (bv_opt, iv_opt) {
                (Some(bv), Some(iv)) => {
                    let res = (bv.wrapping_add(iv).wrapping_add(disp)) & mask;
                    if res == vc {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_addr_val_node(nodes@, num_vars as int, a as nat, base, index, scale, disp, mask, env);
                                lemma_eval_const_node(nodes@, b as nat, vc, env);
                                if let Some(bn) = base {
                                    let _ = spec_eval_node(nodes@, bn as nat, env);
                                }
                                if let Some(ixn) = index {
                                    let _ = spec_eval_node(nodes@, ixn as nat, env);
                                }
                            };
                        }
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        SymNode::MulLo { signed, w: Width::W64, a: x, b: y } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, x, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, y, eq2),
            ) {
                (Some(vx), Some(vy)) => {
                    let res = vx.wrapping_mul(vy);
                    if res == vc {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_mul_lo_node(nodes@, num_vars as int, a as nat, signed, Width::W64, x, y, env);
                                lemma_eval_const_node(nodes@, b as nat, vc, env);
                                let _ = spec_eval_node(nodes@, x as nat, env);
                                let _ = spec_eval_node(nodes@, y as nat, env);
                                lemma_mul128_w64_lo(signed, vx, vy);
                            };
                        }
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
            match (b0, b1, b2, b3, b4, b5, b6, b7) {
                (
                    AbsBytePub::Const(c0),
                    AbsBytePub::Const(c1),
                    AbsBytePub::Const(c2),
                    AbsBytePub::Const(c3),
                    AbsBytePub::Const(c4),
                    AbsBytePub::Const(c5),
                    AbsBytePub::Const(c6),
                    AbsBytePub::Const(c7),
                ) => {
                    if pack_u64(c0, c1, c2, c3, c4, c5, c6, c7) == vc {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_pack_const_bytes_node(nodes@, a as nat, c0, c1, c2, c3, c4, c5, c6, c7, env);
                                lemma_eval_const_node(nodes@, b as nat, vc, env);
                            };
                        }
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn check_rule_eval_const_flag(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    flag_node: u16,
    val: bool,
    eq1: Option<u16>,
    eq2: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        out == (Constraint::FlagEq { flag_node, val }),
        (flag_node as int) < nodes@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    proof {
        assert(spec_node_wf(nodes@[flag_node as int], flag_node as int, num_vars as int));
    }
    match nodes[flag_node as usize] {
        SymNode::AluFlag { bin_op, w, a: x, b: y, cf_in: AbsFlagPub::Const(cf_b), which } => {
            match (
                resolve_const_val_exec(nodes, steps, step_idx, x, eq1),
                resolve_const_val_exec(nodes, steps, step_idx, y, eq2),
            ) {
                (Some(vx), Some(vy)) => {
                    let f_out = compute_alu(bin_op, w, vx, vy, cf_b, false).1;
                    if pick_arch_flag_exec(f_out, which) == val {
                        proof {
                            reveal(spec_eval_alu_flag);
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_alu_flag_node(nodes@, num_vars as int, flag_node as nat, bin_op, w, x, y, AbsFlagPub::Const(cf_b), which, env);
                                let _ = spec_eval_node(nodes@, x as nat, env);
                                let _ = spec_eval_node(nodes@, y as nat, env);
                            };
                        }
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        SymNode::CondCode { cc, cf, pf, zf, sf, of } => {
            let rf = RelFlags {
                cf: resolve_abs_flag_const_exec(nodes, steps, step_idx, flag_node, cf, eq1, eq2),
                pf: resolve_abs_flag_const_exec(nodes, steps, step_idx, flag_node, pf, eq1, eq2),
                af: SecBit::Secret,
                zf: resolve_abs_flag_const_exec(nodes, steps, step_idx, flag_node, zf, eq1, eq2),
                sf: resolve_abs_flag_const_exec(nodes, steps, step_idx, flag_node, sf, eq1, eq2),
                of: resolve_abs_flag_const_exec(nodes, steps, step_idx, flag_node, of, eq1, eq2),
                df: SecBit::Public(false),
            };
            match eval_cond_ct(rf, cc) {
                SecBit::Public(b) => {
                    if b == val {
                        proof {
                            reveal(spec_eval_cond_node);
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_cond_code_node(nodes@, flag_node as nat, cc, cf, pf, zf, sf, of, env);
                                let id = flag_node as nat;
                                let exact = RelFlags {
                                    cf: match cf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(cb) => SecBit::Public(cb), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes@, n as nat, env) != 0u64) } else { SecBit::Secret } },
                                    pf: match pf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(cb) => SecBit::Public(cb), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes@, n as nat, env) != 0u64) } else { SecBit::Secret } },
                                    af: SecBit::Secret,
                                    zf: match zf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(cb) => SecBit::Public(cb), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes@, n as nat, env) != 0u64) } else { SecBit::Secret } },
                                    sf: match sf { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(cb) => SecBit::Public(cb), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes@, n as nat, env) != 0u64) } else { SecBit::Secret } },
                                    of: match of { AbsFlag::Secret => SecBit::Secret, AbsFlag::Const(cb) => SecBit::Public(cb), AbsFlag::Sym(n) => if (n as nat) < id { SecBit::Public(spec_eval_node(nodes@, n as nat, env) != 0u64) } else { SecBit::Secret } },
                                    df: SecBit::Public(false),
                                };
                                lemma_eval_cond_ct_approx(rf, exact, cc, b);
                            };
                        }
                        true
                    } else {
                        false
                    }
                }
                SecBit::Secret => false,
            }
        }
        _ => false,
    }
}

pub(crate) fn check_rule_eval_const(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    eq1: Option<u16>,
    eq2: Option<u16>,
    eq3: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    match out {
        Constraint::Eq { a, b } =>
            check_rule_eval_const_eq(nodes, num_vars, steps, step_idx, out, a, b, eq1, eq2),
        Constraint::FlagEq { flag_node, val } =>
            check_rule_eval_const_flag(nodes, num_vars, steps, step_idx, out, flag_node, val, eq1, eq2),
        _ =>
            check_rule_eval_const_rel(nodes, steps, step_idx, out, eq1, eq2, eq3),
    }
}

pub(crate) fn check_rule_order_basic(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    p1: Option<u16>,
    p2: Option<u16>,
) -> (ok: bool)
    requires
        step_idx <= steps@.len(),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if let Some(i1) = p1 { if (i1 as usize) >= step_idx { return false; } }
    if let Some(i2) = p2 { if (i2 as usize) >= step_idx { return false; } }

    // Zero / reflexivity axioms (`p1 == None && p2 == None`)
    if p1.is_none() && p2.is_none() {
        return match out {
            Constraint::Ule { a, b } => {
                if a == b {
                    true
                } else if matches!(nodes[a as usize], SymNode::Const(0)) {
                    proof { reveal(spec_eval_node); }
                    true
                } else {
                    false
                }
            }
            Constraint::NoOverflowAdd { a, b } => {
                if matches!(nodes[a as usize], SymNode::Const(0)) || matches!(nodes[b as usize], SymNode::Const(0)) {
                    proof { reveal(spec_eval_node); }
                    true
                } else {
                    false
                }
            }
            Constraint::RegionValid { base: _, len } => {
                if matches!(nodes[len as usize], SymNode::Const(0)) {
                    proof { reveal(spec_eval_node); }
                    true
                } else {
                    false
                }
            }
            _ => false,
        };
    }

    // Single-premise order conversions (`p1 == Some(i1), p2 == None`)
    if let (Some(i1), None) = (p1, p2) {
        let c1 = steps[i1 as usize].out;
        let ok = match (c1, out) {
            (Constraint::Ult { a: x1, b: y1 }, Constraint::Ule { a: x2, b: y2 }) => x1 == x2 && y1 == y2,
            (Constraint::Ult { a: x1, b: y1 }, Constraint::Ne { a: x2, b: y2 }) =>
                (x1 == x2 && y1 == y2) || (x1 == y2 && y1 == x2),
            (Constraint::Ne { a: x1, b: z1 }, Constraint::Ult { a: z2, b: x2 }) =>
                x1 == x2 && z1 == z2 && matches!(nodes[z1 as usize], SymNode::Const(0)),
            (Constraint::Eq { a: x1, b: y1 }, Constraint::Ule { a: x2, b: y2 }) =>
                (x1 == x2 && y1 == y2) || (x1 == y2 && y1 == x2),
            _ => false,
        };
        if ok {
            proof {
                reveal(spec_eval_node);
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                };
            }
        }
        return ok;
    }

    // Two-premise order transitivity, antisymmetry, and `Ule + Ne -> Ult`
    if let (Some(i1), Some(i2)) = (p1, p2) {
        let c1 = steps[i1 as usize].out;
        let c2 = steps[i2 as usize].out;
        let ok = match (c1, c2, out) {
            (Constraint::Ule { a, b }, Constraint::Ule { a: b2, b: c }, Constraint::Ule { a: a2, b: c2 }) =>
                b == b2 && a == a2 && c == c2,
            (Constraint::Ult { a, b }, Constraint::Ule { a: b2, b: c }, Constraint::Ult { a: a2, b: c2 }) =>
                b == b2 && a == a2 && c == c2,
            (Constraint::Ule { a, b }, Constraint::Ult { a: b2, b: c }, Constraint::Ult { a: a2, b: c2 }) =>
                b == b2 && a == a2 && c == c2,
            (Constraint::Ult { a, b }, Constraint::Ult { a: b2, b: c }, Constraint::Ult { a: a2, b: c2 }) =>
                b == b2 && a == a2 && c == c2,
            (Constraint::Ule { a, b }, Constraint::Ule { a: b2, b: a2 }, Constraint::Eq { a: a3, b: b3 }) =>
                b == b2 && a == a2 && a == a3 && b == b3,
            (Constraint::Ule { a, b }, Constraint::Ne { a: a2, b: b2 }, Constraint::Ult { a: a3, b: b3 }) =>
                a == a3 && b == b3 && ((a == a2 && b == b2) || (a == b2 && b == a2)),
            _ => false,
        };
        if ok {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                    assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                };
            }
        }
        return ok;
    }
    false
}

pub(crate) fn check_rule_succ_pred_order(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    p_idx: u16,
    const_node: u16,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if (p_idx as usize) >= step_idx || (const_node as usize) >= nodes.len() {
        return false;
    }
    if !matches!(nodes[const_node as usize], SymNode::Const(1)) {
        return false;
    }
    let (xa, xb) = match steps[p_idx as usize].out {
        Constraint::Ult { a, b } => (a, b),
        _ => return false,
    };
    match out {
        Constraint::NoOverflowAdd { a, b } => {
            if (a == xa && b == const_node) || (a == const_node && b == xa) {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[p_idx as int].out, env));
                    };
                }
                true
            } else {
                false
            }
        }
        Constraint::Ule { a: out_a, b: out_b } => {
            if out_b == xb && (xa as usize) < (out_a as usize) && (const_node as usize) < (out_a as usize)
                && is_add64_node_exec(nodes, out_a, xa, const_node)
            {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[p_idx as int].out, env));
                        let va = spec_eval_node(nodes@, xa as nat, env);
                        let vb = spec_eval_node(nodes@, xb as nat, env);
                        assert(va < vb);
                        assert(va.wrapping_add(1u64) == (va + 1) as u64);
                    };
                }
                true
            } else if out_a == xa && (xb as usize) < (out_b as usize) && (const_node as usize) < (out_b as usize)
                && is_sub64_node_exec(nodes, out_b, xb, const_node)
            {
                proof {
                    reveal(spec_eval_node);
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[p_idx as int].out, env));
                        let va = spec_eval_node(nodes@, xa as nat, env);
                        let vb = spec_eval_node(nodes@, xb as nat, env);
                        assert(va < vb);
                        assert(vb.wrapping_sub(1u64) == (vb - 1) as u64);
                    };
                }
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

pub(crate) fn check_rule_overflow_and_region(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    p1: u16,
    p2: Option<u16>,
    p3: Option<u16>,
    p4: Option<u16>,
) -> (ok: bool)
    requires
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if (p1 as usize) >= step_idx {
        return false;
    }
    if let Some(i) = p2 { if (i as usize) >= step_idx { return false; } }
    if let Some(i) = p3 { if (i as usize) >= step_idx { return false; } }
    if let Some(i) = p4 { if (i as usize) >= step_idx { return false; } }

    proof {
        assert(spec_constraint_wf(steps@[p1 as int].out, nodes@.len() as int));
    }
    let c1 = steps[p1 as usize].out;
    // Single premise: symmetry, `NoOverflowAdd -> RegionValid`, or `NoOverflowAdd(a, Const(c)) -> Ule(a, Const(MAX - c))`
    if p2.is_none() && p3.is_none() && p4.is_none() {
        if let (Constraint::NoOverflowAdd { a, b }, Constraint::Ule { a: oa, b: max_n }) = (c1, out) {
            if oa == a {
                if let (SymNode::Const(cb), SymNode::Const(cm)) = (nodes[b as usize], nodes[max_n as usize]) {
                    if u64::MAX.wrapping_sub(cb) <= cm {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                                lemma_eval_const_node(nodes@, b as nat, cb, env);
                                lemma_eval_const_node(nodes@, max_n as nat, cm, env);
                                let va = spec_eval_node(nodes@, a as nat, env);
                                assert(u64::MAX.wrapping_sub(cb) == (u64::MAX - cb) as u64);
                                assert(va <= (u64::MAX - cb) as u64);
                            };
                        }
                        return true;
                    }
                }
            }
        }
        let ok = match (c1, out) {
            (Constraint::NoOverflowAdd { a, b }, Constraint::RegionValid { base, len }) =>
                (a == base && b == len) || (a == len && b == base),
            (Constraint::NoOverflowAdd { a, b }, Constraint::NoOverflowAdd { a: a2, b: b2 }) =>
                a == b2 && b == a2,
            _ => false,
        };
        if ok {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                };
            }
        }
        return ok;
    }

    // Associativity: `NoOverflowAdd(b, c) && NoOverflowAdd(a, b + c) ==> NoOverflowAdd(a + b, c)`
    if let (Some(i2), None, None) = (p2, p3, p4) {
        proof {
            assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int));
        }
        let c2 = steps[i2 as usize].out;
        if let (
            Constraint::NoOverflowAdd { a: b, b: c },
            Constraint::NoOverflowAdd { a, b: sum_bc },
            Constraint::NoOverflowAdd { a: oa, b: ob },
        ) = (c1, c2, out) {
            let sum_ab = if ob == c { oa } else if oa == c { ob } else { return false; };
            if (b as usize) < (sum_bc as usize)
                && (c as usize) < (sum_bc as usize)
                && (a as usize) < (sum_ab as usize)
                && (b as usize) < (sum_ab as usize)
                && is_add64_node_exec(nodes, sum_bc, b, c)
                && is_add64_node_exec(nodes, sum_ab, a, b)
            {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                        assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                        let va = spec_eval_node(nodes@, a as nat, env);
                        let vb = spec_eval_node(nodes@, b as nat, env);
                        let vc = spec_eval_node(nodes@, c as nat, env);
                        assert(vb.wrapping_add(vc) == (vb + vc) as u64);
                        assert(va.wrapping_add(vb) == (va + vb) as u64);
                    };
                }
                return true;
            }
        }
        return false;
    }

    // Monotonicity: `(NoOverflowAdd/RegionValid)(a2, b2) && Ule(a1, a2) && Ule(b1, b2)`
    if let (Some(i2), Some(i3), None) = (p2, p3, p4) {
        let c2 = steps[i2 as usize].out;
        let c3 = steps[i3 as usize].out;
        let ok = match (c1, c2, c3, out) {
            (
                Constraint::NoOverflowAdd { a: a2, b: b2 },
                Constraint::Ule { a: a1, b: a2_p },
                Constraint::Ule { a: b1, b: b2_p },
                Constraint::NoOverflowAdd { a: oa, b: ob },
            ) => a2 == a2_p && b2 == b2_p && a1 == oa && b1 == ob,
            (
                Constraint::RegionValid { base: a2, len: b2 },
                Constraint::Ule { a: a1, b: a2_p },
                Constraint::Ule { a: b1, b: b2_p },
                Constraint::RegionValid { base: oa, len: ob },
            ) => a2 == a2_p && b2 == b2_p && a1 == oa && b1 == ob,
            _ => false,
        };
        if ok {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                    assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                    assert(spec_eval_constraint(nodes@, steps@[i3 as int].out, env));
                };
            }
        }
        return ok;
    }

    // RegionSubOffset: `RegionValid(base, len) && NoOverflowAdd(off, w) && Ule(off_plus_w, len) && Ult(zero, w)`
    // => `NoOverflowAdd(base, off)` OR `RegionValid(base_plus_off, w)`
    if let (Some(i2), Some(i3), Some(i4)) = (p2, p3, p4) {
        proof {
            assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int));
            assert(spec_constraint_wf(steps@[i3 as int].out, nodes@.len() as int));
            assert(spec_constraint_wf(steps@[i4 as int].out, nodes@.len() as int));
        }
        let (base, len) = match c1 {
            Constraint::RegionValid { base, len } => (base, len),
            _ => return false,
        };
        let (off, w) = match steps[i2 as usize].out {
            Constraint::NoOverflowAdd { a, b } => (a, b),
            _ => return false,
        };
        let off_plus_w = match steps[i3 as usize].out {
            Constraint::Ule { a, b } => {
                if b == len { a } else { return false; }
            }
            _ => return false,
        };
        let z_ok = match steps[i4 as usize].out {
            Constraint::Ult { a: z, b: w2 } => {
                w2 == w && is_const_node_exec(nodes, z, 0)
            }
            _ => false,
        };
        if !z_ok {
            return false;
        }
        if (off as usize) >= (off_plus_w as usize)
            || (w as usize) >= (off_plus_w as usize)
            || !is_add64_node_exec(nodes, off_plus_w, off, w)
        {
            return false;
        }
        match out {
            Constraint::NoOverflowAdd { a: oa, b: ob } => {
                if (oa == base && ob == off) || (oa == off && ob == base) {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i3 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i4 as int].out, env));
                            if let Constraint::Ult { a: z, .. } = steps@[i4 as int].out {
                                let _ = spec_eval_node(nodes@, z as nat, env);
                            }
                            let voff = spec_eval_node(nodes@, off as nat, env);
                            let vw = spec_eval_node(nodes@, w as nat, env);
                            assert(voff.wrapping_add(vw) == (voff + vw) as u64);
                        };
                    }
                    return true;
                }
            }
            Constraint::RegionValid { base: obase, len: olen } => {
                if olen == w
                    && (base as usize) < (obase as usize)
                    && (off as usize) < (obase as usize)
                    && is_add64_node_exec(nodes, obase, base, off)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i3 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i4 as int].out, env));
                            if let Constraint::Ult { a: z, .. } = steps@[i4 as int].out {
                                let _ = spec_eval_node(nodes@, z as nat, env);
                            }
                            let vbase = spec_eval_node(nodes@, base as nat, env);
                            let voff = spec_eval_node(nodes@, off as nat, env);
                            let vw = spec_eval_node(nodes@, w as nat, env);
                            assert(voff.wrapping_add(vw) == (voff + vw) as u64);
                            assert(vbase.wrapping_add(voff) == (vbase + voff) as u64);
                        };
                    }
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

#[verifier::rlimit(20)]
fn check_wrap_range_check_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    c1: Constraint,
    p1: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        (p1 as int) < step_idx,
        steps@[p1 as int].out == c1,
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    proof {
        assert(spec_constraint_wf(steps@[p1 as int].out, nodes@.len() as int));
    }
    // Extract `(mode, c_node, s_node)` from `c1`:
    //   mode 0: Ult(Const(c_hi), s)  [s > c_hi]
    //   mode 1: Ule(Const(c_lo), s)  [s >= c_lo]
    //   mode 2: Ule(s, Const(c_hi))  [s <= c_hi]
    //   mode 3: Ult(s, Const(c_hi))  [s < c_hi]
    let (mode, c_node, s_node): (u8, u16, u16) = match c1 {
        Constraint::Ult { a, b } => {
            if matches!(nodes[a as usize], SymNode::Const(_)) {
                (0u8, a, b)
            } else if matches!(nodes[b as usize], SymNode::Const(_)) {
                (3u8, b, a)
            } else {
                return false;
            }
        }
        Constraint::Ule { a, b } => {
            if matches!(nodes[a as usize], SymNode::Const(_)) {
                (1u8, a, b)
            } else if matches!(nodes[b as usize], SymNode::Const(_)) {
                (2u8, b, a)
            } else {
                return false;
            }
        }
        _ => return false,
    };
    let c_val: u64 = match nodes[c_node as usize] {
        SymNode::Const(v) => v,
        _ => return false,
    };
    // Unpack `s_node` as `x.wrapping_add(disp)`:
    //   kind 0: AddrVal { base: Some(x), index: None, scale, disp, mask: u64::MAX }
    //   kind 1: AluVal { Add, W64, x, Const(disp), false }
    //   kind 2: AluVal { Sub, W64, x, Const(k), false } with disp = 0u64.wrapping_sub(k)
    let (s_kind, x, disp, sc_or_zero, aux_c): (u8, u16, u64, u8, u16) = match nodes[s_node as usize] {
        SymNode::AddrVal { base: Some(bx), index: None, scale, disp, mask } => {
            if mask == u64::MAX {
                (0u8, bx, disp, scale, 0u16)
            } else {
                return false;
            }
        }
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: bx, b: bc, cf_in: AbsFlagPub::Const(false) } => {
            proof { assert(spec_node_wf(nodes@[s_node as int], s_node as int, num_vars as int)); }
            match nodes[bc as usize] {
                SymNode::Const(d) => (1u8, bx, d, 0u8, bc),
                _ => return false,
            }
        }
        SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: bx, b: bc, cf_in: AbsFlagPub::Const(false) } => {
            proof { assert(spec_node_wf(nodes@[s_node as int], s_node as int, num_vars as int)); }
            match nodes[bc as usize] {
                SymNode::Const(k) => (2u8, bx, 0u64.wrapping_sub(k), 0u8, bc),
                _ => return false,
            }
        }
        _ => return false,
    };
    if disp == 0u64 {
        return false;
    }
    let (lo, hi_m1): (u64, u64) = if mode == 0u8 {
        if c_val >= disp && c_val < u64::MAX {
            ((c_val - disp) + 1u64, u64::MAX - disp)
        } else {
            return false;
        }
    } else if mode == 1u8 {
        if c_val >= disp {
            (c_val - disp, u64::MAX - disp)
        } else {
            return false;
        }
    } else if mode == 2u8 {
        if c_val < disp {
            let l = 0u64.wrapping_sub(disp);
            (l, l.wrapping_add(c_val))
        } else {
            return false;
        }
    } else {
        if c_val > 0u64 && c_val <= disp {
            let l = 0u64.wrapping_sub(disp);
            (l, l.wrapping_add(c_val - 1u64))
        } else {
            return false;
        }
    };
    let (out_kind, out_c_node, out_c_val): (u8, u16, u64) = match out {
        Constraint::Ule { a, b } => {
            if b == x {
                match nodes[a as usize] {
                    SymNode::Const(v) => if v <= lo { (0u8, a, v) } else { return false; },
                    _ => return false,
                }
            } else if a == x {
                match nodes[b as usize] {
                    SymNode::Const(v) => if hi_m1 <= v { (1u8, b, v) } else { return false; },
                    _ => return false,
                }
            } else {
                return false;
            }
        }
        Constraint::Ult { a, b } => {
            if a == x {
                match nodes[b as usize] {
                    SymNode::Const(v) => if hi_m1 < v { (2u8, b, v) } else { return false; },
                    _ => return false,
                }
            } else {
                return false;
            }
        }
        _ => return false,
    };
    proof {
        assert(spec_node_wf(nodes@[s_node as int], s_node as int, num_vars as int));
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
            implies #[trigger] spec_eval_constraint(nodes@, out, env)
        by {
            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
            lemma_eval_const_node(nodes@, c_node as nat, c_val, env);
            lemma_eval_const_node(nodes@, out_c_node as nat, out_c_val, env);
            let vx = spec_eval_node(nodes@, x as nat, env);
            let vs = spec_eval_node(nodes@, s_node as nat, env);
            if s_kind == 0u8 {
                lemma_eval_addr_val_node(nodes@, num_vars as int, s_node as nat, Some(x), None, sc_or_zero, disp, u64::MAX, env);
                assert(vs == vx.wrapping_add(disp)) by (bit_vector)
                    requires vs == (vx.wrapping_add(0u64.wrapping_mul(sc_or_zero as u64)).wrapping_add(disp)) & u64::MAX;
            } else if s_kind == 1u8 {
                lemma_eval_alu_val_node(nodes@, num_vars as int, s_node as nat, AluOp::Add, Width::W64, x, aux_c, false, env);
                lemma_eval_const_node(nodes@, aux_c as nat, disp, env);
                lemma_alu_w64_val_props(vx, disp);
                assert(vs == vx.wrapping_add(disp));
            } else {
                let k_sub = 0u64.wrapping_sub(disp);
                lemma_eval_alu_val_node(nodes@, num_vars as int, s_node as nat, AluOp::Sub, Width::W64, x, aux_c, false, env);
                lemma_eval_const_node(nodes@, aux_c as nat, k_sub, env);
                lemma_alu_w64_val_props(vx, k_sub);
                assert(vs == vx.wrapping_add(disp)) by (bit_vector)
                    requires vs == vx.wrapping_sub(k_sub), k_sub == 0u64.wrapping_sub(disp);
            }
            if mode == 0u8 {
                assert(lo <= vx && vx <= hi_m1) by (bit_vector)
                    requires
                        disp > 0u64,
                        c_val >= disp,
                        c_val < u64::MAX,
                        lo == c_val.wrapping_sub(disp).wrapping_add(1u64),
                        hi_m1 == u64::MAX.wrapping_sub(disp),
                        c_val < vx.wrapping_add(disp);
            } else if mode == 1u8 {
                assert(lo <= vx && vx <= hi_m1) by (bit_vector)
                    requires
                        disp > 0u64,
                        c_val >= disp,
                        lo == c_val.wrapping_sub(disp),
                        hi_m1 == u64::MAX.wrapping_sub(disp),
                        c_val <= vx.wrapping_add(disp);
            } else if mode == 2u8 {
                assert(lo <= vx && vx <= hi_m1) by (bit_vector)
                    requires
                        disp > 0u64,
                        c_val < disp,
                        lo == 0u64.wrapping_sub(disp),
                        hi_m1 == lo.wrapping_add(c_val),
                        vx.wrapping_add(disp) <= c_val;
            } else {
                assert(lo <= vx && vx <= hi_m1) by (bit_vector)
                    requires
                        disp > 0u64,
                        c_val > 0u64,
                        c_val <= disp,
                        lo == 0u64.wrapping_sub(disp),
                        hi_m1 == lo.wrapping_add(c_val.wrapping_sub(1u64)),
                        vx.wrapping_add(disp) < c_val;
            }
            let _ = out_kind;
        };
    }
    true
}

#[verifier::rlimit(20)]
pub(crate) fn check_rule_add_sub_order(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    p1: u16,
    p2: Option<u16>,
    p3: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if (p1 as usize) >= step_idx {
        return false;
    }
    if let Some(i) = p2 { if (i as usize) >= step_idx { return false; } }
    if let Some(i) = p3 { if (i as usize) >= step_idx { return false; } }

    proof {
        assert(spec_constraint_wf(steps@[p1 as int].out, nodes@.len() as int));
    }
    let c1 = steps[p1 as usize].out;
    // Single premise (`p2 == None && p3 == None`):
    // - `NoOverflowAdd(a, b) ==> Ule(a, a + b)` / `Ule(b, a + b)`
    // - `Ule(a, b) ==> Ule(b - a, b)` / `NoOverflowAdd(a, b - a)` / `NoOverflowAdd(b - a, a)`
    // - `Ult(a, b) ==> Ult(0, b - a)`
    if p2.is_none() && p3.is_none() {
        match (c1, out) {
            (Constraint::NoOverflowAdd { a, b }, Constraint::Ule { a: oa, b: sum_n }) => {
                if (oa == a || oa == b)
                    && (a as usize) < (sum_n as usize)
                    && (b as usize) < (sum_n as usize)
                    && is_add64_node_exec(nodes, sum_n, a, b)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            let va = spec_eval_node(nodes@, a as nat, env);
                            let vb = spec_eval_node(nodes@, b as nat, env);
                            assert(va.wrapping_add(vb) == (va + vb) as u64);
                        };
                    }
                    return true;
                }
            }
            (Constraint::Ule { a, b }, Constraint::Ule { a: diff_n, b: ob }) => {
                if ob == b
                    && (a as usize) < (diff_n as usize)
                    && (b as usize) < (diff_n as usize)
                    && is_sub64_node_exec(nodes, diff_n, b, a)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            let va = spec_eval_node(nodes@, a as nat, env);
                            let vb = spec_eval_node(nodes@, b as nat, env);
                            assert(vb.wrapping_sub(va) == (vb - va) as u64);
                        };
                    }
                    return true;
                }
            }
            (Constraint::Ule { a, b }, Constraint::NoOverflowAdd { a: oa, b: ob }) => {
                let diff_n = if oa == a { ob } else if ob == a { oa } else { return false; };
                if (a as usize) < (diff_n as usize)
                    && (b as usize) < (diff_n as usize)
                    && is_sub64_node_exec(nodes, diff_n, b, a)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            let va = spec_eval_node(nodes@, a as nat, env);
                            let vb = spec_eval_node(nodes@, b as nat, env);
                            assert(vb.wrapping_sub(va) == (vb - va) as u64);
                        };
                    }
                    return true;
                }
            }
            (Constraint::Ult { a, b }, Constraint::Ult { a: z, b: diff_n }) => {
                if is_const_node_exec(nodes, z, 0)
                    && (a as usize) < (diff_n as usize)
                    && (b as usize) < (diff_n as usize)
                    && is_sub64_node_exec(nodes, diff_n, b, a)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            let va = spec_eval_node(nodes@, a as nat, env);
                            let vb = spec_eval_node(nodes@, b as nat, env);
                            let _ = spec_eval_node(nodes@, z as nat, env);
                            assert(vb.wrapping_sub(va) == (vb - va) as u64);
                        };
                    }
                    return true;
                }
            }
            _ => {}
        }
        return check_wrap_range_check_exec(nodes, num_vars, steps, step_idx, c1, p1, out);
    }

    // Two premises (`p2 == Some(i2), p3 == None`):
    // - `SubAntiMono`: `Ule(a, c) && Ule(c, b) ==> Ule(b - c, b - a)`
    // - `Ult(a, c) && Ule(c, b) ==> Ult(b - c, b - a)`
    // - `NoOverflowAdd(a, b) && Ult(0, b) ==> Ult(a, a + b)`
    // - `AddLeToLeSub`: `NoOverflowAdd(a, c) && Ule(a + c, b) ==> Ule(a, b - c)`
    // - `AddLtToLtSub`: `NoOverflowAdd(a, c) && Ult(a + c, b) ==> Ult(a, b - c)`
    if let (Some(i2), None) = (p2, p3) {
        proof {
            assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int));
        }
        let c2 = steps[i2 as usize].out;
        match (c1, c2, out) {
            (
                Constraint::Ule { a, b: c },
                Constraint::Ule { a: c_p, b },
                Constraint::Ule { a: d_bc, b: d_ba },
            ) => {
                if c == c_p
                    && (b as usize) < (d_bc as usize) && (c as usize) < (d_bc as usize)
                    && (b as usize) < (d_ba as usize) && (a as usize) < (d_ba as usize)
                    && is_sub64_node_exec(nodes, d_bc, b, c)
                    && is_sub64_node_exec(nodes, d_ba, b, a)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            let va = spec_eval_node(nodes@, a as nat, env);
                            let vc = spec_eval_node(nodes@, c as nat, env);
                            let vb = spec_eval_node(nodes@, b as nat, env);
                            assert(vb.wrapping_sub(vc) == (vb - vc) as u64);
                            assert(vb.wrapping_sub(va) == (vb - va) as u64);
                        };
                    }
                    return true;
                }
            }
            (
                Constraint::Ult { a, b: c },
                Constraint::Ule { a: c_p, b },
                Constraint::Ult { a: d_bc, b: d_ba },
            ) => {
                if c == c_p
                    && (b as usize) < (d_bc as usize) && (c as usize) < (d_bc as usize)
                    && (b as usize) < (d_ba as usize) && (a as usize) < (d_ba as usize)
                    && is_sub64_node_exec(nodes, d_bc, b, c)
                    && is_sub64_node_exec(nodes, d_ba, b, a)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            let va = spec_eval_node(nodes@, a as nat, env);
                            let vc = spec_eval_node(nodes@, c as nat, env);
                            let vb = spec_eval_node(nodes@, b as nat, env);
                            assert(vb.wrapping_sub(vc) == (vb - vc) as u64);
                            assert(vb.wrapping_sub(va) == (vb - va) as u64);
                        };
                    }
                    return true;
                }
            }
            (
                Constraint::NoOverflowAdd { a, b },
                Constraint::Ult { a: z, b: b_p },
                Constraint::Ult { a: oa, b: out_rhs },
            ) => {
                if b == b_p && oa == a && is_const_node_exec(nodes, z, 0)
                    && (a as usize) < (out_rhs as usize) && (b as usize) < (out_rhs as usize)
                    && is_add64_node_exec(nodes, out_rhs, a, b)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            let _ = spec_eval_node(nodes@, z as nat, env);
                            let va = spec_eval_node(nodes@, a as nat, env);
                            let vb = spec_eval_node(nodes@, b as nat, env);
                            assert(va.wrapping_add(vb) == (va + vb) as u64);
                        };
                    }
                    return true;
                }
                if oa == a
                    && (a as usize) < (z as usize) && (b as usize) < (z as usize)
                    && (b_p as usize) < (out_rhs as usize) && (b as usize) < (out_rhs as usize)
                    && is_add64_node_exec(nodes, z, a, b)
                    && is_sub64_node_exec(nodes, out_rhs, b_p, b)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            let va = spec_eval_node(nodes@, a as nat, env);
                            let vc = spec_eval_node(nodes@, b as nat, env);
                            let vb = spec_eval_node(nodes@, b_p as nat, env);
                            assert(va.wrapping_add(vc) == (va + vc) as u64);
                            assert(vb.wrapping_sub(vc) == (vb - vc) as u64);
                        };
                    }
                    return true;
                }
            }
            (
                Constraint::NoOverflowAdd { a, b: c },
                Constraint::Ule { a: sum_ac, b },
                Constraint::Ule { a: oa, b: diff_bc },
            ) => {
                if oa == a
                    && (a as usize) < (sum_ac as usize) && (c as usize) < (sum_ac as usize)
                    && (b as usize) < (diff_bc as usize) && (c as usize) < (diff_bc as usize)
                    && is_add64_node_exec(nodes, sum_ac, a, c)
                    && is_sub64_node_exec(nodes, diff_bc, b, c)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            let va = spec_eval_node(nodes@, a as nat, env);
                            let vc = spec_eval_node(nodes@, c as nat, env);
                            let vb = spec_eval_node(nodes@, b as nat, env);
                            assert(va.wrapping_add(vc) == (va + vc) as u64);
                            assert(vb.wrapping_sub(vc) == (vb - vc) as u64);
                        };
                    }
                    return true;
                }
            }
            _ => {}
        }
        return false;
    }

    // Three premises (`AddMono`):
    // `(Ule/Ult)(a1, a2) && (Ule/Ult)(b1, b2) && NoOverflowAdd(a2, b2) ==> (Ule/Ult)(a1 + b1, a2 + b2)`
    if let (Some(i2), Some(i3)) = (p2, p3) {
        proof {
            assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int));
            assert(spec_constraint_wf(steps@[i3 as int].out, nodes@.len() as int));
        }
        let c2 = steps[i2 as usize].out;
        let c3 = steps[i3 as usize].out;
        let (a2, b2) = match c3 {
            Constraint::NoOverflowAdd { a, b } => (a, b),
            _ => return false,
        };
        let (a1, strict1) = match c1 {
            Constraint::Ule { a, b } => if b == a2 { (a, false) } else { return false; },
            Constraint::Ult { a, b } => if b == a2 { (a, true) } else { return false; },
            _ => return false,
        };
        let (b1, strict2) = match c2 {
            Constraint::Ule { a, b } => if b == b2 { (a, false) } else { return false; },
            Constraint::Ult { a, b } => if b == b2 { (a, true) } else { return false; },
            _ => return false,
        };
        let (sum1, sum2, out_strict) = match out {
            Constraint::Ule { a, b } => (a, b, false),
            Constraint::Ult { a, b } => (a, b, true),
            _ => return false,
        };
        if out_strict && !strict1 && !strict2 {
            return false;
        }
        if (a1 as usize) < (sum1 as usize) && (b1 as usize) < (sum1 as usize)
            && (a2 as usize) < (sum2 as usize) && (b2 as usize) < (sum2 as usize)
            && is_add64_node_exec(nodes, sum1, a1, b1)
            && is_add64_node_exec(nodes, sum2, a2, b2)
        {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                    assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                    assert(spec_eval_constraint(nodes@, steps@[i3 as int].out, env));
                    let va1 = spec_eval_node(nodes@, a1 as nat, env);
                    let vb1 = spec_eval_node(nodes@, b1 as nat, env);
                    let va2 = spec_eval_node(nodes@, a2 as nat, env);
                    let vb2 = spec_eval_node(nodes@, b2 as nat, env);
                    assert(va1.wrapping_add(vb1) == (va1 + vb1) as u64);
                    assert(va2.wrapping_add(vb2) == (va2 + vb2) as u64);
                };
            }
            return true;
        }
    }
    false
}

proof fn lemma_pack_low_bytes_bound(x0: u8, x1: u8, x2: u8, x3: u8)
    ensures
        spec_pack_u64(x0, x1, x2, x3, 0u8, 0u8, 0u8, 0u8) <= 0xffff_ffffu64,
        spec_pack_u64(x0, x1, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) <= 0xffffu64,
        spec_pack_u64(x0, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) <= 0xffu64,
{
    assert(
        spec_pack_u64(x0, x1, x2, x3, 0u8, 0u8, 0u8, 0u8) <= 0xffff_ffffu64
        && spec_pack_u64(x0, x1, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) <= 0xffffu64
        && spec_pack_u64(x0, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) <= 0xffu64
    ) by (bit_vector);
}

pub proof fn lemma_eval_ite_sym_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    fn_idx: u16,
    t_val: u16,
    f_val: u16,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::Ite { cond: AbsFlagPub::Sym(fn_idx), t_val, f_val }),
    ensures
        (fn_idx as nat) < idx,
        (t_val as nat) < idx,
        (f_val as nat) < idx,
        spec_eval_node(nodes, idx, env) == (
            if spec_eval_node(nodes, fn_idx as nat, env) != 0u64 {
                spec_eval_node(nodes, t_val as nat, env)
            } else {
                spec_eval_node(nodes, f_val as nat, env)
            }
        ),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
}

proof fn lemma_eval_cond_code_cf_0x2_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    cc: u8,
    cfn: u16,
    pf: AbsFlag,
    zf: AbsFlag,
    sf: AbsFlag,
    of: AbsFlag,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::CondCode { cc, cf: AbsFlag::Sym(cfn), pf, zf, sf, of }),
        (cc & 0xfu8) == 0x2u8,
    ensures
        (cfn as nat) < idx,
        (spec_eval_node(nodes, idx, env) != 0u64) == (spec_eval_node(nodes, cfn as nat, env) != 0u64),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_cond_node);
}

proof fn lemma_eval_cond_code_cf_0x3_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    idx: nat,
    cc: u8,
    cfn: u16,
    pf: AbsFlag,
    zf: AbsFlag,
    sf: AbsFlag,
    of: AbsFlag,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        idx < nodes.len(),
        nodes[idx as int] == (SymNode::CondCode { cc, cf: AbsFlag::Sym(cfn), pf, zf, sf, of }),
        (cc & 0xfu8) == 0x3u8,
    ensures
        (cfn as nat) < idx,
        (spec_eval_node(nodes, idx, env) != 0u64) == !(spec_eval_node(nodes, cfn as nat, env) != 0u64),
{
    assert(spec_node_wf(nodes[idx as int], idx as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_cond_node);
}

proof fn lemma_mask_width_bound_single_node(
    nodes: Seq<SymNode>,
    num_vars: int,
    a: nat,
    nm: u64,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        a < nodes.len(),
        match nodes[a as int] {
            SymNode::AluVal { w, .. }
            | SymNode::UnaryVal { w, .. }
            | SymNode::ShiftVal { w, .. }
            | SymNode::SignExt { dst_w: w, .. }
            | SymNode::BitSetVal { w, .. }
            | SymNode::LoadPub { w, .. } => nm == spec_width_mask(w),
            SymNode::AddrVal { mask, .. } => nm == mask,
            SymNode::SetccVal { .. } => nm == 1u64,
            SymNode::PackBytes {
                b4: AbsBytePub::Const(0), b5: AbsBytePub::Const(0),
                b6: AbsBytePub::Const(0), b7: AbsBytePub::Const(0),
                b2, b3, b1, ..
            } => (
                if matches!((b1, b2, b3), (AbsBytePub::Const(0), AbsBytePub::Const(0), AbsBytePub::Const(0))) {
                    nm == 0xffu64
                } else if matches!((b2, b3), (AbsBytePub::Const(0), AbsBytePub::Const(0))) {
                    nm == 0xffffu64
                } else {
                    nm == 0xffff_ffffu64
                }
            ),
            _ => false,
        },
    ensures
        spec_eval_node(nodes, a, env) <= nm,
{
    assert(spec_node_wf(nodes[a as int], a as int, num_vars));
    reveal(spec_eval_node);
    reveal(spec_eval_alu_val);
    reveal(spec_eval_unary_val);
    reveal(spec_eval_shift_val);
    reveal(spec_eval_pack_bytes_u64);
    reveal(spec_compute_alu);
    reveal(spec_compute_unary);
    reveal(spec_compute_shift);
    match nodes[a as int] {
        SymNode::PackBytes { b0, b1, b2, b3, .. } => {
            let x0 = match b0 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < a { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
            let x1 = match b1 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < a { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
            let x2 = match b2 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < a { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
            let x3 = match b3 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < a { spec_extract_byte(spec_eval_node(nodes, node as nat, env), byte_idx as int) } else { 0u8 } };
            lemma_pack_low_bytes_bound(x0, x1, x2, x3);
        }
        SymNode::LoadPub { addr, w } => {
            reveal(spec_pack_pub_mem);
            let ea = spec_eval_node(nodes, addr as nat, env);
            let b0 = env.pub_mem[ea];
            let b1 = if w.spec_bytes() >= 2 { env.pub_mem[ea.wrapping_add(1u64)] } else { 0u8 };
            let b2 = if w.spec_bytes() >= 4 { env.pub_mem[ea.wrapping_add(2u64)] } else { 0u8 };
            let b3 = if w.spec_bytes() >= 4 { env.pub_mem[ea.wrapping_add(3u64)] } else { 0u8 };
            if w != Width::W64 {
                lemma_pack_low_bytes_bound(b0, b1, b2, b3);
            }
        }
        SymNode::AluVal { bin_op, w, a: na, b: nb, cf_in } => {
            assert forall|u: u64| #[trigger] (u & nm) <= nm by {
                lemma_bv_mask_upper(u, nm);
            };
            let vx = spec_eval_node(nodes, na as nat, env);
            let vy = spec_eval_node(nodes, nb as nat, env);
            let cfb = match cf_in {
                AbsFlagPub::Const(c) => c,
                AbsFlagPub::Sym(n) => if (n as nat) < a { spec_eval_node(nodes, n as nat, env) != 0u64 } else { false },
            };
            let _ = spec_compute_alu(bin_op, w, vx, vy, cfb, false).0;
            assert(((vx & nm) & (vy & nm)) == ((vx & vy) & nm)
                && ((vx & nm) | (vy & nm)) == ((vx | vy) & nm)
                && ((vx & nm) ^ (vy & nm)) == ((vx ^ vy) & nm)) by (bit_vector);
        }
        _ => {
            assert forall|u: u64| #[trigger] (u & nm) <= nm by {
                lemma_bv_mask_upper(u, nm);
            };
        }
    }
}

#[verifier::rlimit(25)]
fn check_rule_bitwise_eq_trunc(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    a: u16,
    b: u16,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        out == (Constraint::Eq { a, b }),
        (a as int) < nodes@.len(),
        (b as int) < nodes@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    proof {
        assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int));
        assert(spec_node_wf(nodes@[b as int], b as int, num_vars as int));
    }
    // 1) `PackBytes_low{8,16,32}(x) == (x &_{W64} Const(mask))`
    if let (
        SymNode::PackBytes {
            b0: AbsBytePub::SymByte { node: n0, byte_idx: 0 },
            b1,
            b2,
            b3,
            b4: AbsBytePub::Const(0),
            b5: AbsBytePub::Const(0),
            b6: AbsBytePub::Const(0),
            b7: AbsBytePub::Const(0),
        },
        SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x2, b: mask_n, cf_in: AbsFlagPub::Const(false) },
    ) = (nodes[a as usize], nodes[b as usize]) {
        if n0 == x2 {
            if let SymNode::Const(cmask) = nodes[mask_n as usize] {
                let shape_ok = if cmask == 0xffu64 {
                    matches!((b1, b2, b3), (AbsBytePub::Const(0), AbsBytePub::Const(0), AbsBytePub::Const(0)))
                } else if cmask == 0xffffu64 {
                    matches!(
                        (b1, b2, b3),
                        (AbsBytePub::SymByte { node: n1, byte_idx: 1 }, AbsBytePub::Const(0), AbsBytePub::Const(0))
                        if n1 == x2
                    )
                } else if cmask == 0xffff_ffffu64 {
                    matches!(
                        (b1, b2, b3),
                        (
                            AbsBytePub::SymByte { node: n1, byte_idx: 1 },
                            AbsBytePub::SymByte { node: n2, byte_idx: 2 },
                            AbsBytePub::SymByte { node: n3, byte_idx: 3 },
                        ) if n1 == x2 && n2 == x2 && n3 == x2
                    )
                } else {
                    false
                };
                if shape_ok {
                    proof {
                        reveal(spec_eval_node);
                        reveal(spec_eval_pack_bytes_u64);
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_alu_val_node(nodes@, num_vars as int, b as nat, AluOp::And, Width::W64, x2, mask_n, false, env);
                            lemma_eval_const_node(nodes@, mask_n as nat, cmask, env);
                            let vx = spec_eval_node(nodes@, x2 as nat, env);
                            lemma_alu_w64_val_props(vx, cmask);
                            lemma_extract_pack_roundtrip_u64(vx);
                        };
                    }
                    return true;
                }
            }
        }
    }
    // 2) `And(w, y_or_pack32(x), Const(cm)) == And(W64, x, Const(cm))` when `(cm & width_mask(w)) == cm`
    if let (
        SymNode::AluVal { bin_op: AluOp::And, w, a: a_in, b: m1, cf_in: AbsFlagPub::Const(false) },
        SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x2, b: m2, cf_in: AbsFlagPub::Const(false) },
    ) = (nodes[a as usize], nodes[b as usize]) {
        if let (SymNode::Const(cm1), SymNode::Const(cm2)) = (nodes[m1 as usize], nodes[m2 as usize]) {
            let wm = width_mask(w);
            if cm1 == cm2 && (cm1 & wm) == cm1 {
                if a_in == x2 {
                    proof {
                        reveal(spec_eval_alu_val);
                        reveal(spec_compute_alu);
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::And, w, a_in, m1, false, env);
                            lemma_eval_alu_val_node(nodes@, num_vars as int, b as nat, AluOp::And, Width::W64, x2, m2, false, env);
                            lemma_eval_const_node(nodes@, m1 as nat, cm1, env);
                            lemma_eval_const_node(nodes@, m2 as nat, cm2, env);
                            let vx = spec_eval_node(nodes@, x2 as nat, env);
                            lemma_alu_w64_val_props(vx, cm1);
                            lemma_compute_alu_props(AluOp::And, w, vx, cm1, false, false, false, false);
                            assert(wm == spec_width_mask(w));
                            assert(((vx & wm) & (cm1 & wm)) == (vx & cm1)) by (bit_vector)
                                requires (cm1 & wm) == cm1;
                        };
                    }
                    return true;
                }
                proof { assert(spec_node_wf(nodes@[a_in as int], a_in as int, num_vars as int)); }
                if matches!(w, Width::W32) {
                    if let SymNode::PackBytes {
                        b0: AbsBytePub::SymByte { node: n0, byte_idx: 0 },
                        b1: AbsBytePub::SymByte { node: n1, byte_idx: 1 },
                        b2: AbsBytePub::SymByte { node: n2, byte_idx: 2 },
                        b3: AbsBytePub::SymByte { node: n3, byte_idx: 3 },
                        b4: AbsBytePub::Const(0),
                        b5: AbsBytePub::Const(0),
                        b6: AbsBytePub::Const(0),
                        b7: AbsBytePub::Const(0),
                    } = nodes[a_in as usize] {
                        if n0 == x2 && n1 == x2 && n2 == x2 && n3 == x2 {
                            proof {
                                reveal(spec_eval_node);
                                reveal(spec_eval_pack_bytes_u64);
                                reveal(spec_eval_alu_val);
                                reveal(spec_compute_alu);
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::And, Width::W32, a_in, m1, false, env);
                                    lemma_eval_alu_val_node(nodes@, num_vars as int, b as nat, AluOp::And, Width::W64, x2, m2, false, env);
                                    lemma_eval_const_node(nodes@, m1 as nat, cm1, env);
                                    lemma_eval_const_node(nodes@, m2 as nat, cm2, env);
                                    let vx = spec_eval_node(nodes@, x2 as nat, env);
                                    lemma_extract_pack_roundtrip_u64(vx);
                                    lemma_alu_w64_val_props(vx, cm1);
                                    let vlow = vx & 0xffff_ffffu64;
                                    lemma_compute_alu_props(AluOp::And, Width::W32, vlow, cm1, false, false, false, false);
                                    assert(spec_width_mask(Width::W32) == 0xffff_ffffu64);
                                    assert(((vlow & 0xffff_ffffu64) & (cm1 & 0xffff_ffffu64)) == (vx & cm1)) by (bit_vector)
                                        requires
                                            vlow == (vx & 0xffff_ffffu64),
                                            (cm1 & 0xffff_ffffu64) == cm1;
                                };
                            }
                            return true;
                        }
                    }
                }
            }
        }
    }
    // 3) `And(W64, And(W64, x, Const(m1)), Const(m2)) == And(W64, x, Const(m1 & m2))`
    if let (
        SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: inner, b: m2, cf_in: AbsFlagPub::Const(false) },
        SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x2, b: mout, cf_in: AbsFlagPub::Const(false) },
    ) = (nodes[a as usize], nodes[b as usize]) {
        proof { assert(spec_node_wf(nodes@[inner as int], inner as int, num_vars as int)); }
        if let SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x1, b: m1, cf_in: AbsFlagPub::Const(false) } = nodes[inner as usize] {
            if x1 == x2 {
                if let (SymNode::Const(cm1), SymNode::Const(cm2), SymNode::Const(cmout)) =
                    (nodes[m1 as usize], nodes[m2 as usize], nodes[mout as usize])
                {
                    if cmout == (cm1 & cm2) {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::And, Width::W64, inner, m2, false, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, inner as nat, AluOp::And, Width::W64, x1, m1, false, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, b as nat, AluOp::And, Width::W64, x2, mout, false, env);
                                lemma_eval_const_node(nodes@, m1 as nat, cm1, env);
                                lemma_eval_const_node(nodes@, m2 as nat, cm2, env);
                                lemma_eval_const_node(nodes@, mout as nat, cmout, env);
                                let vx = spec_eval_node(nodes@, x1 as nat, env);
                                lemma_alu_w64_val_props(vx, cm1);
                                lemma_alu_w64_val_props(vx & cm1, cm2);
                                lemma_alu_w64_val_props(vx, cmout);
                                assert(((vx & cm1) & cm2) == (vx & (cm1 & cm2))) by (bit_vector);
                            };
                        }
                        return true;
                    }
                }
            }
        }
    }
    false
}

#[verifier::rlimit(25)]
pub(crate) fn check_rule_bitwise_no_premise(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    match out {
        Constraint::Ule { a, b } => {
            proof {
                assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int));
            }
            // 1) `AndBound`: `((x & w_mask) & (y & w_mask)) <= x` and `<= y` for any width `w`
            if let SymNode::AluVal { bin_op: AluOp::And, w, a: x, b: y, cf_in: AbsFlagPub::Const(false) } = nodes[a as usize] {
                if b == x || b == y {
                    proof {
                        reveal(spec_eval_alu_val);
                        reveal(spec_compute_alu);
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::And, w, x, y, false, env);
                            let vx = spec_eval_node(nodes@, x as nat, env);
                            let vy = spec_eval_node(nodes@, y as nat, env);
                            let wm = spec_width_mask(w);
                            lemma_compute_alu_props(AluOp::And, w, vx, vy, false, false, false, false);
                            assert(((vx & wm) & (vy & wm)) <= vx
                                && ((vx & wm) & (vy & wm)) <= vy) by (bit_vector);
                        };
                    }
                    return true;
                }
            }
            // 2) `MaskWidthBound`: `node <= Const(mask)`
            if let SymNode::Const(cm) = nodes[b as usize] {
                let node_mask_opt: Option<u64> = match nodes[a as usize] {
                    SymNode::AluVal { w, .. }
                    | SymNode::UnaryVal { w, .. }
                    | SymNode::ShiftVal { w, .. }
                    | SymNode::SignExt { dst_w: w, .. }
                    | SymNode::BitSetVal { w, .. }
                    | SymNode::LoadPub { w, .. } => Some(width_mask(w)),
                    SymNode::AddrVal { mask, .. } => Some(mask),
                    SymNode::SetccVal { .. } => Some(1u64),
                    SymNode::PackBytes {
                        b4: AbsBytePub::Const(0), b5: AbsBytePub::Const(0),
                        b6: AbsBytePub::Const(0), b7: AbsBytePub::Const(0),
                        b2, b3, b1, ..
                    } => {
                        if matches!((b1, b2, b3), (AbsBytePub::Const(0), AbsBytePub::Const(0), AbsBytePub::Const(0))) {
                            Some(0xffu64)
                        } else if matches!((b2, b3), (AbsBytePub::Const(0), AbsBytePub::Const(0))) {
                            Some(0xffffu64)
                        } else {
                            Some(0xffff_ffffu64)
                        }
                    }
                    _ => None,
                };
                if let Some(nm) = node_mask_opt {
                    if nm <= cm {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_const_node(nodes@, b as nat, cm, env);
                                lemma_mask_width_bound_single_node(nodes@, num_vars as int, a as nat, nm, env);
                            };
                        }
                        return true;
                    }
                }
                if let SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: x, cnt } = nodes[a as usize] {
                    if let SymNode::Const(ck) = nodes[cnt as usize] {
                        if ck > 0 && ck < 64 && (u64::MAX >> ck) <= cm {
                            proof {
                                reveal(spec_eval_shift_val);
                                reveal(spec_compute_shift);
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    lemma_eval_const_node(nodes@, b as nat, cm, env);
                                    lemma_eval_const_node(nodes@, cnt as nat, ck, env);
                                    lemma_eval_shift_val_node(nodes@, num_vars as int, a as nat, ShiftOp::Shr, Width::W64, x, cnt, env);
                                    let vx = spec_eval_node(nodes@, x as nat, env);
                                    assert((spec_extract_byte(ck, 0) & 63u8) as u64 == ck) by (bit_vector)
                                        requires ck < 64u64;
                                    lemma_bv_ring_basic(vx, 0u64, 0u64);
                                    lemma_bv_ring_basic(vx >> ck, 0u64, 0u64);
                                    lemma_bv_shr_shl_mul(vx, u64::MAX, ck);
                                };
                            }
                            return true;
                        }
                    }
                }
            }
            // 3) `MinIdiom`: `Ite(Sym(fn), x, y)` where `fn` is `Cf(Cmp(W64, x, y))` or `CondCode(0x2, Cf(Cmp(W64, x, y)))`
            if let SymNode::Ite { cond: AbsFlagPub::Sym(fn_idx), t_val, f_val } = nodes[a as usize] {
                if b == t_val || b == f_val {
                    proof { assert(spec_node_wf(nodes@[fn_idx as int], fn_idx as int, num_vars as int)); }
                    match nodes[fn_idx as usize] {
                        SymNode::AluFlag { bin_op: AluOp::Cmp, w: Width::W64, a: x, b: y, cf_in, which: FlagId::Cf } => {
                            if x == t_val && y == f_val {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        lemma_eval_ite_sym_node(nodes@, num_vars as int, a as nat, fn_idx, t_val, f_val, env);
                                        lemma_eval_alu_flag_node(nodes@, num_vars as int, fn_idx as nat, AluOp::Cmp, Width::W64, x, y, cf_in, FlagId::Cf, env);
                                        let vx = spec_eval_node(nodes@, t_val as nat, env);
                                        let vy = spec_eval_node(nodes@, f_val as nat, env);
                                        let cfb = spec_eval_abs_flag_pub(nodes@, cf_in, env);
                                        lemma_bv_ring_basic(vx, vy, 0u64);
                                        lemma_bv_ring_basic(vy, vx, 0u64);
                                        lemma_flag_bridge_cmp_sub(AluOp::Cmp, Width::W64, vx, vy, cfb);
                                    };
                                }
                                return true;
                            }
                        }
                        SymNode::CondCode { cc, cf: AbsFlag::Sym(cfn), pf, zf, sf, of } => {
                            if (cc & 0xf) == 0x2 {
                                proof { assert(spec_node_wf(nodes@[cfn as int], cfn as int, num_vars as int)); }
                                if let SymNode::AluFlag { bin_op: AluOp::Cmp, w: Width::W64, a: x, b: y, cf_in, which: FlagId::Cf } = nodes[cfn as usize] {
                                    if x == t_val && y == f_val {
                                        proof {
                                            assert forall|env: PubEnv|
                                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                            by {
                                                lemma_eval_ite_sym_node(nodes@, num_vars as int, a as nat, fn_idx, t_val, f_val, env);
                                                lemma_eval_cond_code_cf_0x2_node(nodes@, num_vars as int, fn_idx as nat, cc, cfn, pf, zf, sf, of, env);
                                                lemma_eval_alu_flag_node(nodes@, num_vars as int, cfn as nat, AluOp::Cmp, Width::W64, x, y, cf_in, FlagId::Cf, env);
                                                let vx = spec_eval_node(nodes@, t_val as nat, env);
                                                let vy = spec_eval_node(nodes@, f_val as nat, env);
                                                let cfb = spec_eval_abs_flag_pub(nodes@, cf_in, env);
                                                lemma_bv_ring_basic(vx, vy, 0u64);
                                                lemma_bv_ring_basic(vy, vx, 0u64);
                                                lemma_flag_bridge_cmp_sub(AluOp::Cmp, Width::W64, vx, vy, cfb);
                                            };
                                        }
                                        return true;
                                    }
                                }
                            } else if (cc & 0xf) == 0x3 {
                                proof { assert(spec_node_wf(nodes@[cfn as int], cfn as int, num_vars as int)); }
                                if let SymNode::AluFlag { bin_op: AluOp::Cmp, w: Width::W64, a: x, b: y, cf_in, which: FlagId::Cf } = nodes[cfn as usize] {
                                    if x == f_val && y == t_val {
                                        proof {
                                            assert forall|env: PubEnv|
                                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                            by {
                                                lemma_eval_ite_sym_node(nodes@, num_vars as int, a as nat, fn_idx, t_val, f_val, env);
                                                lemma_eval_cond_code_cf_0x3_node(nodes@, num_vars as int, fn_idx as nat, cc, cfn, pf, zf, sf, of, env);
                                                lemma_eval_alu_flag_node(nodes@, num_vars as int, cfn as nat, AluOp::Cmp, Width::W64, x, y, cf_in, FlagId::Cf, env);
                                                let vx = spec_eval_node(nodes@, f_val as nat, env);
                                                let vy = spec_eval_node(nodes@, t_val as nat, env);
                                                let cfb = spec_eval_abs_flag_pub(nodes@, cf_in, env);
                                                lemma_bv_ring_basic(vx, vy, 0u64);
                                                lemma_bv_ring_basic(vy, vx, 0u64);
                                                lemma_flag_bridge_cmp_sub(AluOp::Cmp, Width::W64, vx, vy, cfb);
                                            };
                                        }
                                        return true;
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if check_addr_mask_ule_exec(nodes, num_vars, steps, step_idx, a, b, out) {
                return true;
            }
            if check_min_idiom_w32_exec(nodes, num_vars, steps, step_idx, a, b, out) {
                return true;
            }
        }
        // 4) `AndSplitSum`: `NoOverflowAdd(x & !m, x & m)`
        Constraint::NoOverflowAdd { a, b } => {
            proof {
                assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int));
                assert(spec_node_wf(nodes@[b as int], b as int, num_vars as int));
            }
            if let (
                SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x1, b: m1, cf_in: AbsFlagPub::Const(false) },
                SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x2, b: m2, cf_in: AbsFlagPub::Const(false) },
            ) = (nodes[a as usize], nodes[b as usize]) {
                if x1 == x2 {
                    if let (SymNode::Const(cm1), SymNode::Const(cm2)) = (nodes[m1 as usize], nodes[m2 as usize]) {
                        if (cm1 & cm2) == 0u64 {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::And, Width::W64, x1, m1, false, env);
                                    lemma_eval_alu_val_node(nodes@, num_vars as int, b as nat, AluOp::And, Width::W64, x2, m2, false, env);
                                    lemma_eval_const_node(nodes@, m1 as nat, cm1, env);
                                    lemma_eval_const_node(nodes@, m2 as nat, cm2, env);
                                    let vx = spec_eval_node(nodes@, x1 as nat, env);
                                    lemma_alu_w64_val_props(vx, cm1);
                                    lemma_alu_w64_val_props(vx, cm2);
                                    lemma_bv_disjoint_mask_sum(vx, cm1, cm2);
                                };
                            }
                            return true;
                        }
                    }
                }
            }
        }
        // 5) `AndSplitSum` Eq & Shift/Mask/Mul identities:
        // - `(x & !m) + (x & m) == x`
        // - `(x << k) == x * (1 << k)` (`0 < k < 64`)
        // - `((x >> k) * (1 << k)) == (x & !((1 << k) - 1))` (`0 < k < 64`)
        // - `((x >> k) << k) == (x & !((1 << k) - 1))` (`0 < k < 64`)
        Constraint::Eq { a, b } => {
            proof {
                assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int));
                assert(spec_node_wf(nodes@[b as int], b as int, num_vars as int));
            }
            // `(x & !m) + (x & m) == x`
            if let SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: n1, b: n2, cf_in: AbsFlagPub::Const(false) } = nodes[a as usize] {
                proof {
                    assert(spec_node_wf(nodes@[n1 as int], n1 as int, num_vars as int));
                    assert(spec_node_wf(nodes@[n2 as int], n2 as int, num_vars as int));
                }
                if let (
                    SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x1, b: m1, cf_in: AbsFlagPub::Const(false) },
                    SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x2, b: m2, cf_in: AbsFlagPub::Const(false) },
                ) = (nodes[n1 as usize], nodes[n2 as usize]) {
                    if x1 == b && x2 == b {
                        if let (SymNode::Const(cm1), SymNode::Const(cm2)) = (nodes[m1 as usize], nodes[m2 as usize]) {
                            if cm1 == !cm2 {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::Add, Width::W64, n1, n2, false, env);
                                        lemma_eval_alu_val_node(nodes@, num_vars as int, n1 as nat, AluOp::And, Width::W64, x1, m1, false, env);
                                        lemma_eval_alu_val_node(nodes@, num_vars as int, n2 as nat, AluOp::And, Width::W64, x2, m2, false, env);
                                        lemma_eval_const_node(nodes@, m1 as nat, cm1, env);
                                        lemma_eval_const_node(nodes@, m2 as nat, cm2, env);
                                        let vx = spec_eval_node(nodes@, b as nat, env);
                                        lemma_alu_w64_val_props(vx, cm1);
                                        lemma_alu_w64_val_props(vx, cm2);
                                        lemma_alu_w64_val_props(vx & cm1, vx & cm2);
                                        lemma_bv_and_split_sum(vx, cm2);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                    if x1 == x2 {
                        if let SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x3, b: m3, cf_in: AbsFlagPub::Const(false) } = nodes[b as usize] {
                            if x1 == x3 {
                                if let (SymNode::Const(cm1), SymNode::Const(cm2), SymNode::Const(cm3)) =
                                    (nodes[m1 as usize], nodes[m2 as usize], nodes[m3 as usize])
                                {
                                    if (cm1 & cm2) == 0u64 && cm3 == (cm1 | cm2) {
                                        proof {
                                            assert forall|env: PubEnv|
                                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                            by {
                                                lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::Add, Width::W64, n1, n2, false, env);
                                                lemma_eval_alu_val_node(nodes@, num_vars as int, n1 as nat, AluOp::And, Width::W64, x1, m1, false, env);
                                                lemma_eval_alu_val_node(nodes@, num_vars as int, n2 as nat, AluOp::And, Width::W64, x2, m2, false, env);
                                                lemma_eval_alu_val_node(nodes@, num_vars as int, b as nat, AluOp::And, Width::W64, x3, m3, false, env);
                                                lemma_eval_const_node(nodes@, m1 as nat, cm1, env);
                                                lemma_eval_const_node(nodes@, m2 as nat, cm2, env);
                                                lemma_eval_const_node(nodes@, m3 as nat, cm3, env);
                                                let vx = spec_eval_node(nodes@, x1 as nat, env);
                                                lemma_alu_w64_val_props(vx, cm1);
                                                lemma_alu_w64_val_props(vx, cm2);
                                                lemma_alu_w64_val_props(vx, cm3);
                                                lemma_alu_w64_val_props(vx & cm1, vx & cm2);
                                                lemma_bv_disjoint_mask_sum(vx, cm1, cm2);
                                            };
                                        }
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // `(x << k) == x * (1 << k)`
            if let (
                SymNode::ShiftVal { sh_op: ShiftOp::Shl, w: Width::W64, a: x1, cnt },
                SymNode::MulLo { signed, w: Width::W64, a: x2, b: m_node },
            ) = (nodes[a as usize], nodes[b as usize]) {
                if x1 == x2 {
                    if let (SymNode::Const(ck), SymNode::Const(cm)) = (nodes[cnt as usize], nodes[m_node as usize]) {
                        if ck > 0 && ck < 64 && cm == (1u64 << ck) {
                            proof {
                                reveal(spec_eval_shift_val);
                                reveal(spec_compute_shift);
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    lemma_eval_shift_val_node(nodes@, num_vars as int, a as nat, ShiftOp::Shl, Width::W64, x1, cnt, env);
                                    lemma_eval_mul_lo_node(nodes@, num_vars as int, b as nat, signed, Width::W64, x2, m_node, env);
                                    lemma_eval_const_node(nodes@, cnt as nat, ck, env);
                                    lemma_eval_const_node(nodes@, m_node as nat, cm, env);
                                    let vx = spec_eval_node(nodes@, x1 as nat, env);
                                    assert((spec_extract_byte(ck, 0) & 63u8) as u64 == ck) by (bit_vector)
                                        requires ck < 64u64;
                                    lemma_bv_ring_basic(vx, 0u64, 0u64);
                                    lemma_bv_ring_basic(vx << ck, 0u64, 0u64);
                                    lemma_mul128_w64_lo(signed, vx, cm);
                                    lemma_bv_shr_shl_mul(vx, vx, ck);
                                };
                            }
                            return true;
                        }
                    }
                }
            }
            // `((x >> k) * (1 << k)) == (x & !((1 << k) - 1))`
            if let (
                SymNode::MulLo { signed, w: Width::W64, a: shr_n, b: mul_c },
                SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x2, b: mask_n, cf_in: AbsFlagPub::Const(false) },
            ) = (nodes[a as usize], nodes[b as usize]) {
                proof { assert(spec_node_wf(nodes@[shr_n as int], shr_n as int, num_vars as int)); }
                if let SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: x1, cnt } = nodes[shr_n as usize] {
                    if x1 == x2 {
                        if let (SymNode::Const(ck), SymNode::Const(cmul), SymNode::Const(cmask)) =
                            (nodes[cnt as usize], nodes[mul_c as usize], nodes[mask_n as usize])
                        {
                            if ck > 0 && ck < 64 && cmul == (1u64 << ck) && cmask == !((1u64 << ck).wrapping_sub(1u64)) {
                                proof {
                                    reveal(spec_eval_shift_val);
                                    reveal(spec_compute_shift);
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        lemma_eval_mul_lo_node(nodes@, num_vars as int, a as nat, signed, Width::W64, shr_n, mul_c, env);
                                        lemma_eval_shift_val_node(nodes@, num_vars as int, shr_n as nat, ShiftOp::Shr, Width::W64, x1, cnt, env);
                                        lemma_eval_alu_val_node(nodes@, num_vars as int, b as nat, AluOp::And, Width::W64, x2, mask_n, false, env);
                                        lemma_eval_const_node(nodes@, cnt as nat, ck, env);
                                        lemma_eval_const_node(nodes@, mul_c as nat, cmul, env);
                                        lemma_eval_const_node(nodes@, mask_n as nat, cmask, env);
                                        let vx = spec_eval_node(nodes@, x1 as nat, env);
                                        assert((spec_extract_byte(ck, 0) & 63u8) as u64 == ck) by (bit_vector)
                                            requires ck < 64u64;
                                        lemma_bv_ring_basic(vx, 0u64, 0u64);
                                        lemma_bv_ring_basic(vx >> ck, 0u64, 0u64);
                                        lemma_mul128_w64_lo(signed, vx >> ck, cmul);
                                        lemma_alu_w64_val_props(vx, cmask);
                                        lemma_bv_shr_shl_mul(vx, vx, ck);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                }
            }
            // `((x >> k) << k) == (x & !((1 << k) - 1))`
            if let (
                SymNode::ShiftVal { sh_op: ShiftOp::Shl, w: Width::W64, a: shr_n, cnt: cnt2 },
                SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x2, b: mask_n, cf_in: AbsFlagPub::Const(false) },
            ) = (nodes[a as usize], nodes[b as usize]) {
                proof { assert(spec_node_wf(nodes@[shr_n as int], shr_n as int, num_vars as int)); }
                if let SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: x1, cnt: cnt1 } = nodes[shr_n as usize] {
                    if x1 == x2 {
                        if let (SymNode::Const(ck1), SymNode::Const(ck2), SymNode::Const(cmask)) =
                            (nodes[cnt1 as usize], nodes[cnt2 as usize], nodes[mask_n as usize])
                        {
                            if ck1 > 0 && ck1 < 64 && ck1 == ck2 && cmask == !((1u64 << ck1).wrapping_sub(1u64)) {
                                proof {
                                    reveal(spec_eval_shift_val);
                                    reveal(spec_compute_shift);
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        lemma_eval_shift_val_node(nodes@, num_vars as int, a as nat, ShiftOp::Shl, Width::W64, shr_n, cnt2, env);
                                        lemma_eval_shift_val_node(nodes@, num_vars as int, shr_n as nat, ShiftOp::Shr, Width::W64, x1, cnt1, env);
                                        lemma_eval_alu_val_node(nodes@, num_vars as int, b as nat, AluOp::And, Width::W64, x2, mask_n, false, env);
                                        lemma_eval_const_node(nodes@, cnt1 as nat, ck1, env);
                                        lemma_eval_const_node(nodes@, cnt2 as nat, ck2, env);
                                        lemma_eval_const_node(nodes@, mask_n as nat, cmask, env);
                                        let vx = spec_eval_node(nodes@, x1 as nat, env);
                                        assert((spec_extract_byte(ck1, 0) & 63u8) as u64 == ck1) by (bit_vector)
                                            requires ck1 < 64u64;
                                        lemma_bv_ring_basic(vx, 0u64, 0u64);
                                        lemma_bv_ring_basic(vx >> ck1, 0u64, 0u64);
                                        lemma_bv_ring_basic((vx >> ck1) << ck1, 0u64, 0u64);
                                        lemma_alu_w64_val_props(vx, cmask);
                                        lemma_bv_shr_shl_mul(vx, vx, ck1);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                }
            }
            if check_rule_bitwise_eq_trunc(nodes, num_vars, steps, step_idx, out, a, b) {
                return true;
            }
        }
        _ => {}
    }
    false
}

#[verifier::rlimit(20)]
pub(crate) fn check_rule_bitwise_with_premises(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    p1: Option<u16>,
    p2: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        p1.is_none() || (p1.unwrap() as int) < step_idx,
        p2.is_none() || (p2.unwrap() as int) < step_idx,
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    // Single-premise rules (`p1 == Some(i1), p2 == None`):
    // - `IteSelect`: `FlagEq(cond, val) ==> Eq(Ite(cond, t, f), if val { t } else { f })`
    // - `ShrBound`: `Ule(x, bound) ==> Ule(x >> k, Const(cb >> k))`
    // - `MulConstBound`: `Ule(x, Const(cb)) ==> Ule(x * ck, Const(cb * ck))` (when `cb * ck <= u64::MAX`)
    if let (Some(i1), None) = (p1, p2) {
        proof {
            assert(spec_constraint_wf(steps@[i1 as int].out, nodes@.len() as int));
        }
        let c1 = steps[i1 as usize].out;
        match (c1, out) {
            (Constraint::FlagEq { flag_node, val }, Constraint::Eq { a: ite_n, b: target }) => {
                proof { assert(spec_node_wf(nodes@[ite_n as int], ite_n as int, num_vars as int)); }
                if let SymNode::Ite { cond: AbsFlagPub::Sym(fn_c), t_val, f_val } = nodes[ite_n as usize] {
                    if fn_c == flag_node && ((val && target == t_val) || (!val && target == f_val)) {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                lemma_eval_ite_sym_node(nodes@, num_vars as int, ite_n as nat, fn_c, t_val, f_val, env);
                            };
                        }
                        return true;
                    }
                }
            }
            (Constraint::Ne { a: lhs, b: z }, Constraint::FlagEq { flag_node, val }) => {
                if val && check_ite_bool_comb_exec(nodes, num_vars, steps, step_idx, i1, out, true, lhs, z, flag_node) {
                    return true;
                }
            }
            (Constraint::Eq { a: lhs, b: z }, Constraint::FlagEq { flag_node, val }) => {
                if !val && check_ite_bool_comb_exec(nodes, num_vars, steps, step_idx, i1, out, false, lhs, z, flag_node) {
                    return true;
                }
            }
            (Constraint::Ult { a: x, b: shr_n }, Constraint::Ult { a: lhs, b: rhs }) => {
                if check_shr_scaled_ult_exec(nodes, num_vars, steps, step_idx, i1, x, shr_n, lhs, rhs, out) {
                    return true;
                }
            }
            (Constraint::Ule { a: x, b: bnd }, Constraint::Ule { a: lhs, b: rhs }) => {
                proof {
                    assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
                    assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
                }
                // `ShrMono`: `Ule(x, bnd) ==> Ule(ShiftVal(Shr, W64, x, Const(ck)), ShiftVal(Shr, W64, bnd, Const(ck)))`
                if check_shr_mono_exec(nodes, num_vars, steps, step_idx, i1, x, bnd, lhs, rhs, out) {
                    return true;
                }
                // `ShrLowerBound`: `Ule(Const(cb), y) ==> Ule(Const(cl), ShiftVal(Shr, W64, y, Const(ck)))` (`cl <= cb >> ck`)
                if let (SymNode::Const(cb), SymNode::Const(cl)) = (nodes[x as usize], nodes[lhs as usize]) {
                    if let SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: y1, cnt } = nodes[rhs as usize] {
                        if y1 == bnd {
                            if let SymNode::Const(ck) = nodes[cnt as usize] {
                                if ck > 0 && ck < 64 && cl <= (cb >> ck) {
                                    proof {
                                        reveal(spec_eval_shift_val);
                                        reveal(spec_compute_shift);
                                        assert forall|env: PubEnv|
                                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                        by {
                                            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                            lemma_eval_const_node(nodes@, x as nat, cb, env);
                                            lemma_eval_const_node(nodes@, lhs as nat, cl, env);
                                            lemma_eval_const_node(nodes@, cnt as nat, ck, env);
                                            lemma_eval_shift_val_node(nodes@, num_vars as int, rhs as nat, ShiftOp::Shr, Width::W64, y1, cnt, env);
                                            let vy = spec_eval_node(nodes@, bnd as nat, env);
                                            assert((spec_extract_byte(ck, 0) & 63u8) as u64 == ck) by (bit_vector)
                                                requires ck < 64u64;
                                            lemma_bv_ring_basic(vy, 0u64, 0u64);
                                            lemma_bv_ring_basic(vy >> ck, 0u64, 0u64);
                                            lemma_bv_shr_shl_mul(cb, vy, ck);
                                        };
                                    }
                                    return true;
                                }
                            }
                        }
                    }
                }
                if let (SymNode::Const(cb), SymNode::Const(cr)) = (nodes[bnd as usize], nodes[rhs as usize]) {
                    // `ShrBound`
                    if let SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: x1, cnt } = nodes[lhs as usize] {
                        if x1 == x {
                            if let SymNode::Const(ck) = nodes[cnt as usize] {
                                if ck > 0 && ck < 64 && cr >= (cb >> ck) {
                                    proof {
                                        reveal(spec_eval_shift_val);
                                        reveal(spec_compute_shift);
                                        assert forall|env: PubEnv|
                                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                        by {
                                            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                            lemma_eval_const_node(nodes@, bnd as nat, cb, env);
                                            lemma_eval_const_node(nodes@, rhs as nat, cr, env);
                                            lemma_eval_const_node(nodes@, cnt as nat, ck, env);
                                            lemma_eval_shift_val_node(nodes@, num_vars as int, lhs as nat, ShiftOp::Shr, Width::W64, x1, cnt, env);
                                            let vx = spec_eval_node(nodes@, x as nat, env);
                                            assert((spec_extract_byte(ck, 0) & 63u8) as u64 == ck) by (bit_vector)
                                                requires ck < 64u64;
                                            lemma_bv_ring_basic(vx, 0u64, 0u64);
                                            lemma_bv_ring_basic(vx >> ck, 0u64, 0u64);
                                            lemma_bv_shr_shl_mul(vx, cb, ck);
                                        };
                                    }
                                    return true;
                                }
                            }
                        }
                    }
                    // `MulConstBound`
                    if let SymNode::MulLo { signed, w: Width::W64, a: x1, b: k_n } = nodes[lhs as usize] {
                        if x1 == x {
                            if let SymNode::Const(ck) = nodes[k_n as usize] {
                                proof {
                                    assert((cb as u128) * (ck as u128) <= 0xffff_ffff_ffff_ffffu128 * 0xffff_ffff_ffff_ffffu128)
                                        by (nonlinear_arith)
                                        requires
                                            cb <= 0xffff_ffff_ffff_ffffu64,
                                            ck <= 0xffff_ffff_ffff_ffffu64;
                                }
                                let prod128 = (cb as u128) * (ck as u128);
                                if prod128 <= (u64::MAX as u128) && (prod128 as u64) <= cr {
                                    proof {
                                        assert forall|env: PubEnv|
                                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                        by {
                                            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                            lemma_eval_const_node(nodes@, bnd as nat, cb, env);
                                            lemma_eval_const_node(nodes@, rhs as nat, cr, env);
                                            lemma_eval_const_node(nodes@, k_n as nat, ck, env);
                                            lemma_eval_mul_lo_node(nodes@, num_vars as int, lhs as nat, signed, Width::W64, x1, k_n, env);
                                            let vx = spec_eval_node(nodes@, x as nat, env);
                                            lemma_mul128_w64_lo(signed, vx, ck);
                                            lemma_no_overflow_u64_mul_mono(vx, cb, ck);
                                        };
                                    }
                                    return true;
                                }
                            }
                        }
                    }
                    if check_shl_w32_bound_exec(nodes, num_vars, steps, step_idx, i1, x, bnd, lhs, rhs, out) {
                        return true;
                    }
                }
            }
            (Constraint::Ule { a: x, b: bnd }, Constraint::Eq { a: lhs, b: rhs }) => {
                if check_and_w32_to_w64_exec(nodes, num_vars, steps, step_idx, i1, x, bnd, lhs, rhs, out) {
                    return true;
                }
                proof { assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int)); }
                if rhs == x {
                    if let (
                        SymNode::Const(cb),
                        SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x1, b: m_n, cf_in: AbsFlagPub::Const(false) },
                    ) = (nodes[bnd as usize], nodes[lhs as usize]) {
                        if x1 == x {
                            if let SymNode::Const(cm) = nodes[m_n as usize] {
                                if ((cm < u64::MAX && (cm & (cm + 1u64)) == 0u64) || cm == u64::MAX) && cb <= cm {
                                    proof {
                                        assert forall|env: PubEnv|
                                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                        by {
                                            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                            lemma_eval_const_node(nodes@, bnd as nat, cb, env);
                                            lemma_eval_const_node(nodes@, m_n as nat, cm, env);
                                            lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::And, Width::W64, x1, m_n, false, env);
                                            let vx = spec_eval_node(nodes@, x as nat, env);
                                            lemma_alu_w64_val_props(vx, cm);
                                            lemma_bv_width_mask_bound(vx, cm);
                                        };
                                    }
                                    return true;
                                }
                            }
                        }
                    }
                }
                // `Ule(x, Const(cb)) ==> Eq(And(W64, x, Const(cm)), Const(0))` when `cb <= low_mask(cm)`
                // where `low_mask(cm) = (!cm) & (cm - 1)` is the mask of trailing zero bits of `cm`.
                if let (
                    SymNode::Const(cb),
                    SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x1, b: m_n, cf_in: AbsFlagPub::Const(false) },
                    SymNode::Const(0u64),
                ) = (nodes[bnd as usize], nodes[lhs as usize], nodes[rhs as usize]) {
                    if x1 == x {
                        if let SymNode::Const(cm) = nodes[m_n as usize] {
                            let low_mask: u64 = if cm == 0u64 { u64::MAX } else { (!cm) & cm.wrapping_sub(1u64) };
                            if cb <= low_mask {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                        lemma_eval_const_node(nodes@, bnd as nat, cb, env);
                                        lemma_eval_const_node(nodes@, m_n as nat, cm, env);
                                        lemma_eval_const_node(nodes@, rhs as nat, 0u64, env);
                                        lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::And, Width::W64, x1, m_n, false, env);
                                        let vx = spec_eval_node(nodes@, x as nat, env);
                                        lemma_alu_w64_val_props(vx, cm);
                                        if cm == 0u64 {
                                            assert((vx & 0u64) == 0u64) by (bit_vector);
                                        } else {
                                            assert(vx <= low_mask && low_mask == ((!cm) & sub(cm, 1u64)) ==> (vx & cm) == 0u64) by (bit_vector);
                                        }
                                    };
                                }
                                return true;
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        return false;
    }

    // Two-premise `IteBound`: `(Ule/Ult)(t, b) && (Ule/Ult)(f, b) ==> (Ule/Ult)(Ite(c, t, f), b)` (and lower bound)
    if let (Some(i1), Some(i2)) = (p1, p2) {
        let c1 = steps[i1 as usize].out;
        let c2 = steps[i2 as usize].out;
        let rel_pair: Option<(u16, u16, u16, u16, u16, u16)> = match (c1, c2, out) {
            (Constraint::Ule { a: a1, b: b1 }, Constraint::Ule { a: a2, b: b2 }, Constraint::Ule { a: oa, b: ob }) =>
                Some((a1, b1, a2, b2, oa, ob)),
            (Constraint::Ult { a: a1, b: b1 }, Constraint::Ult { a: a2, b: b2 }, Constraint::Ult { a: oa, b: ob }) =>
                Some((a1, b1, a2, b2, oa, ob)),
            _ => None,
        };
        if let Some((a1, b1, a2, b2, oa, ob)) = rel_pair {
            if b1 == b2 && ob == b1 {
                proof { assert(spec_node_wf(nodes@[oa as int], oa as int, num_vars as int)); }
                if let SymNode::Ite { t_val, f_val, .. } = nodes[oa as usize] {
                    if a1 == t_val && a2 == f_val {
                        proof {
                            reveal(spec_eval_node);
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            };
                        }
                        return true;
                    }
                }
            }
            if a1 == a2 && oa == a1 {
                proof { assert(spec_node_wf(nodes@[ob as int], ob as int, num_vars as int)); }
                if let SymNode::Ite { t_val, f_val, .. } = nodes[ob as usize] {
                    if b1 == t_val && b2 == f_val {
                        proof {
                            reveal(spec_eval_node);
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            };
                        }
                        return true;
                    }
                }
            }
        }
        // `MulConstMono`: `Ule(x, y) && Ule(y, Const(cb)) ==> Ule(x * ck, y * ck)` (when `cb * ck <= u64::MAX`)
        if let (
            Constraint::Ule { a: x, b: y },
            Constraint::Ule { a: y2, b: bnd },
            Constraint::Ule { a: lhs, b: rhs },
        ) = (c1, c2, out) {
            if y == y2 {
                proof {
                    assert(spec_constraint_wf(steps@[i1 as int].out, nodes@.len() as int));
                    assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int));
                    assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
                    assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
                }
                if let (
                    SymNode::Const(cb),
                    SymNode::MulLo { signed: s1, w: Width::W64, a: x1, b: k1 },
                    SymNode::MulLo { signed: s2, w: Width::W64, a: y1, b: k2 },
                ) = (nodes[bnd as usize], nodes[lhs as usize], nodes[rhs as usize]) {
                    if x1 == x && y1 == y {
                        if let (SymNode::Const(ck1), SymNode::Const(ck2)) = (nodes[k1 as usize], nodes[k2 as usize]) {
                            proof {
                                assert((cb as u128) * (ck1 as u128) <= 0xffff_ffff_ffff_ffffu128 * 0xffff_ffff_ffff_ffffu128)
                                    by (nonlinear_arith)
                                    requires
                                        cb <= 0xffff_ffff_ffff_ffffu64,
                                        ck1 <= 0xffff_ffff_ffff_ffffu64;
                            }
                            let prod128 = (cb as u128) * (ck1 as u128);
                            if ck1 == ck2 && prod128 <= (u64::MAX as u128) {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                        assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                                        lemma_eval_const_node(nodes@, bnd as nat, cb, env);
                                        lemma_eval_const_node(nodes@, k1 as nat, ck1, env);
                                        lemma_eval_const_node(nodes@, k2 as nat, ck2, env);
                                        lemma_eval_mul_lo_node(nodes@, num_vars as int, lhs as nat, s1, Width::W64, x1, k1, env);
                                        lemma_eval_mul_lo_node(nodes@, num_vars as int, rhs as nat, s2, Width::W64, y1, k2, env);
                                        let vx = spec_eval_node(nodes@, x as nat, env);
                                        let vy = spec_eval_node(nodes@, y as nat, env);
                                        lemma_mul128_w64_lo(s1, vx, ck1);
                                        lemma_mul128_w64_lo(s2, vy, ck1);
                                        assert((vy as int) * (ck1 as int) <= (cb as int) * (ck1 as int))
                                            by (nonlinear_arith)
                                            requires
                                                0 <= (vy as int) <= (cb as int),
                                                0 <= (ck1 as int);
                                        lemma_no_overflow_u64_mul_mono(vy, cb, ck1);
                                        lemma_no_overflow_u64_mul_mono(vx, vy, ck1);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                }
            }
        }
        // `MulTwoBounds`: `Ule(x, Const(cx)) && Ule(y, Const(cy)) ==> Ule(MulLo(s, W64, x, y), Const(cr))`
        // when `(cx as u128) * (cy as u128) <= (cr as u128)`.
        if check_mul_two_bounds_exec(nodes, num_vars, steps, step_idx, i1, i2, out) {
            return true;
        }
    }
    false
}

/// `MulTwoBounds`: `Ule(x, Const(cx)) && Ule(y, Const(cy)) ==> Ule(MulLo(s, W64, x, y), Const(cr))`
/// when `(cx as u128) * (cy as u128) <= (cr as u128)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_mul_two_bounds_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    i2: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        (i1 as int) < step_idx,
        (i2 as int) < step_idx,
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    proof {
        assert(spec_constraint_wf(steps@[i1 as int].out, nodes@.len() as int));
        assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int));
    }
    if let (
        Constraint::Ule { a: x, b: cx_n },
        Constraint::Ule { a: y, b: cy_n },
        Constraint::Ule { a: lhs, b: rhs },
    ) = (steps[i1 as usize].out, steps[i2 as usize].out, out) {
        proof {
            assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
            assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
        }
        if let (
            SymNode::Const(cx),
            SymNode::Const(cy),
            SymNode::MulLo { signed, w: Width::W64, a: ma, b: mb },
            SymNode::Const(cr),
        ) = (nodes[cx_n as usize], nodes[cy_n as usize], nodes[lhs as usize], nodes[rhs as usize]) {
            if (ma == x && mb == y) || (ma == y && mb == x) {
                proof {
                    assert((cx as u128) * (cy as u128) <= 0xffff_ffff_ffff_ffffu128 * 0xffff_ffff_ffff_ffffu128)
                        by (nonlinear_arith)
                        requires
                            cx <= 0xffff_ffff_ffff_ffffu64,
                            cy <= 0xffff_ffff_ffff_ffffu64;
                }
                let prod128 = (cx as u128) * (cy as u128);
                if prod128 <= (cr as u128) {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            lemma_eval_const_node(nodes@, cx_n as nat, cx, env);
                            lemma_eval_const_node(nodes@, cy_n as nat, cy, env);
                            lemma_eval_const_node(nodes@, rhs as nat, cr, env);
                            lemma_eval_mul_lo_node(nodes@, num_vars as int, lhs as nat, signed, Width::W64, ma, mb, env);
                            let vma = spec_eval_node(nodes@, ma as nat, env);
                            let vmb = spec_eval_node(nodes@, mb as nat, env);
                            lemma_mul128_w64_lo(signed, vma, vmb);
                            assert((vma as int) * (vmb as int) <= (cr as int)) by (nonlinear_arith)
                                requires
                                    (ma == x && mb == y) || (ma == y && mb == x),
                                    0 <= (vma as int),
                                    0 <= (vmb as int),
                                    (ma == x && mb == y) ==> ((vma as int) <= (cx as int) && (vmb as int) <= (cy as int)),
                                    (ma == y && mb == x) ==> ((vma as int) <= (cy as int) && (vmb as int) <= (cx as int)),
                                    (cx as int) * (cy as int) <= (cr as int);
                            assert(vma.wrapping_mul(vmb) == ((vma as int) * (vmb as int)) as u64) by (nonlinear_arith)
                                requires
                                    0 <= (vma as int) * (vmb as int) <= (cr as int) <= (u64::MAX as int);
                        };
                    }
                    return true;
                }
            }
        }
    }
    false
}

/// `AddrMaskUle`: `Ule(AddrVal { base, index, scale, disp, mask }, AddrVal { base, index, scale, disp, mask: u64::MAX })`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_ite_bool_comb_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    out: Constraint,
    is_ne: bool,
    lhs: u16,
    z: u16,
    flag_node: u16,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        (i1 as int) < step_idx,
        (lhs as int) < nodes@.len(),
        (z as int) < nodes@.len(),
        (flag_node as int) < nodes@.len(),
        is_ne ==> (steps@[i1 as int].out == (Constraint::Ne { a: lhs, b: z })
            && out == (Constraint::FlagEq { flag_node, val: true })),
        !is_ne ==> (steps@[i1 as int].out == (Constraint::Eq { a: lhs, b: z })
            && out == (Constraint::FlagEq { flag_node, val: false })),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if !is_const_node_exec(nodes, z, 0u64) {
        return false;
    }
    proof {
        assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
    }
    // Extract candidate operand(s) `(cand_a, cand_b_opt, comb_w_opt)` where:
    // - `Ne(AluVal(And, w, xa, xb), 0)`: either `xa` or `xb` being `Ite(fn, 1, 0)` implies `fn == true`
    // - `Eq(AluVal(Or, w, xa, xb), 0)`: either `xa` or `xb` being `Ite(fn, 1, 0)` implies `fn == false`
    // - `Ne(ite, 0)` / `Eq(ite, 0)`: `ite == Ite(fn, 1, 0)` implies `fn == is_ne`
    let mut cands: [u16; 2] = [lhs, lhs];
    let mut n_cands: usize = 1;
    let mut is_bin_comb = false;
    let mut comb_op = AluOp::And;
    let mut comb_w = Width::W64;
    let mut comb_a: u16 = 0;
    let mut comb_b: u16 = 0;
    if let SymNode::AluVal { bin_op, w, a: xa, b: xb, cf_in: AbsFlagPub::Const(false) } = nodes[lhs as usize] {
        let op_ok = (is_ne && matches!(bin_op, AluOp::And)) || (!is_ne && matches!(bin_op, AluOp::Or));
        if op_ok {
            cands = [xa, xb];
            n_cands = 2;
            is_bin_comb = true;
            comb_op = bin_op;
            comb_w = w;
            comb_a = xa;
            comb_b = xb;
        }
    }
    let mut ci: usize = 0;
    while ci < n_cands
        invariant
            ci <= n_cands,
            n_cands <= 2,
            is_bin_comb ==> (
                n_cands == 2
                && cands[0] == comb_a
                && cands[1] == comb_b
                && nodes@[lhs as int] == (SymNode::AluVal {
                    bin_op: comb_op,
                    w: comb_w,
                    a: comb_a,
                    b: comb_b,
                    cf_in: AbsFlagPub::Const(false),
                })
                && ((is_ne && comb_op == AluOp::And) || (!is_ne && comb_op == AluOp::Or))
                && (comb_a as int) < nodes@.len()
                && (comb_b as int) < nodes@.len()
            ),
            !is_bin_comb ==> (n_cands == 1 && cands[0] == lhs),
            spec_nodes_wf(nodes@, num_vars as int),
            step_idx <= steps@.len(),
            spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
            spec_constraint_wf(out, nodes@.len() as int),
            (i1 as int) < step_idx,
            (lhs as int) < nodes@.len(),
            (z as int) < nodes@.len(),
            (flag_node as int) < nodes@.len(),
            nodes@[z as int] == SymNode::Const(0u64),
            is_ne ==> (steps@[i1 as int].out == (Constraint::Ne { a: lhs, b: z })
                && out == (Constraint::FlagEq { flag_node, val: true })),
            !is_ne ==> (steps@[i1 as int].out == (Constraint::Eq { a: lhs, b: z })
                && out == (Constraint::FlagEq { flag_node, val: false })),
        decreases n_cands - ci,
    {
        let cand = cands[ci];
        proof {
            assert(spec_node_wf(nodes@[cand as int], cand as int, num_vars as int));
        }
        let mut ite_n = cand;
        let mut wrapped_pack = false;
        if let SymNode::PackBytes {
            b0: AbsBytePub::SymByte { node: inner, byte_idx: 0 },
            b1: AbsBytePub::Const(0),
            b2: AbsBytePub::Const(0),
            b3: AbsBytePub::Const(0),
            b4: AbsBytePub::Const(0),
            b5: AbsBytePub::Const(0),
            b6: AbsBytePub::Const(0),
            b7: AbsBytePub::Const(0),
        } = nodes[cand as usize] {
            ite_n = inner;
            wrapped_pack = true;
            proof {
                assert(spec_node_wf(nodes@[ite_n as int], ite_n as int, num_vars as int));
            }
        }
        let mut matched_flag = false;
        let mut is_setcc = false;
        let mut ite_t: u16 = 0;
        let mut ite_f: u16 = 0;
        match nodes[ite_n as usize] {
            SymNode::Ite { cond: AbsFlagPub::Sym(fn_c), t_val, f_val } => {
                if fn_c == flag_node
                    && is_const_node_exec(nodes, t_val, 1u64)
                    && is_const_node_exec(nodes, f_val, 0u64)
                {
                    matched_flag = true;
                    ite_t = t_val;
                    ite_f = f_val;
                }
            }
            SymNode::SetccVal { cond: AbsFlagPub::Sym(fn_c) } => {
                if fn_c == flag_node {
                    matched_flag = true;
                    is_setcc = true;
                }
            }
            _ => {}
        }
        if matched_flag {
            proof {
                reveal(spec_eval_alu_val);
                reveal(spec_compute_alu);
                reveal(spec_eval_node);
                reveal(spec_eval_pack_bytes_u64);
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                    lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                    if !is_setcc {
                        lemma_eval_const_node(nodes@, ite_t as nat, 1u64, env);
                        lemma_eval_const_node(nodes@, ite_f as nat, 0u64, env);
                        lemma_eval_ite_sym_node(nodes@, num_vars as int, ite_n as nat, flag_node, ite_t, ite_f, env);
                    }
                    let vite = spec_eval_node(nodes@, ite_n as nat, env);
                    assert(vite == 0u64 || vite == 1u64);
                    if wrapped_pack {
                        assert((vite & 0xffu64) == vite) by (bit_vector)
                            requires vite == 0u64 || vite == 1u64;
                        let b0v = spec_extract_byte(vite, 0);
                        assert(spec_pack_u64(b0v, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8) == vite) by (bit_vector)
                            requires b0v == (vite & 0xffu64) as u8, vite == 0u64 || vite == 1u64;
                    }
                    let vcand = spec_eval_node(nodes@, cand as nat, env);
                    assert(vcand == vite);
                    if is_bin_comb {
                        lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, comb_op, comb_w, comb_a, comb_b, false, env);
                        let va = spec_eval_node(nodes@, comb_a as nat, env);
                        let vb = spec_eval_node(nodes@, comb_b as nat, env);
                        let m = spec_width_mask(comb_w);
                        assert(m == 0xffu64 || m == 0xffffu64 || m == 0xffff_ffffu64 || m == 0xffff_ffff_ffff_ffffu64);
                        if is_ne {
                            assert(((va & m) & (vb & m)) != 0u64);
                            assert(vcand != 0u64) by (bit_vector)
                                requires
                                    m == 0xffu64 || m == 0xffffu64 || m == 0xffff_ffffu64 || m == 0xffff_ffff_ffff_ffffu64,
                                    ((va & m) & (vb & m)) != 0u64,
                                    vcand == va || vcand == vb;
                        } else {
                            assert(((va & m) | (vb & m)) == 0u64);
                            assert(vcand == 0u64) by (bit_vector)
                                requires
                                    m == 0xffu64 || m == 0xffffu64 || m == 0xffff_ffffu64 || m == 0xffff_ffff_ffff_ffffu64,
                                    ((va & m) | (vb & m)) == 0u64,
                                    vcand == va || vcand == vb,
                                    vcand == 0u64 || vcand == 1u64;
                        }
                    }
                };
            }
            return true;
        }
        ci += 1;
    }
    false
}

#[verifier::rlimit(20)]
fn check_shr_scaled_ult_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    x: u16,
    shr_n: u16,
    lhs: u16,
    rhs: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        (i1 as int) < step_idx,
        steps@[i1 as int].out == (Constraint::Ult { a: x, b: shr_n }),
        out == (Constraint::Ult { a: lhs, b: rhs }),
        (x as int) < nodes@.len(),
        (shr_n as int) < nodes@.len(),
        (lhs as int) < nodes@.len(),
        (rhs as int) < nodes@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    proof {
        assert(spec_node_wf(nodes@[shr_n as int], shr_n as int, num_vars as int));
        assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
    }
    if let SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: n, cnt: cnt_shr } = nodes[shr_n as usize] {
        if n == rhs {
            if let SymNode::Const(ck) = nodes[cnt_shr as usize] {
                if ck >= 1u64 && ck <= 3u64 {
                    let s: u64 = 1u64 << ck;
                    let ok_addr = match nodes[lhs as usize] {
                        SymNode::AddrVal { base: None, index: Some(ix), scale, disp, mask } =>
                            ix == x && (scale as u64) == s && disp < s && mask == u64::MAX,
                        _ => false,
                    };
                    if ok_addr {
                        if let SymNode::AddrVal { base: None, index: Some(ix), scale, disp, mask } = nodes[lhs as usize] {
                            proof {
                                reveal(spec_eval_shift_val);
                                reveal(spec_compute_shift);
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                    lemma_eval_const_node(nodes@, cnt_shr as nat, ck, env);
                                    lemma_eval_shift_val_node(nodes@, num_vars as int, shr_n as nat, ShiftOp::Shr, Width::W64, n, cnt_shr, env);
                                    lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, None, Some(ix), scale, disp, mask, env);
                                    let vx = spec_eval_node(nodes@, x as nat, env);
                                    let vn = spec_eval_node(nodes@, rhs as nat, env);
                                    assert((spec_extract_byte(ck, 0) & 63u8) as u64 == ck) by (bit_vector)
                                        requires ck == 1u64 || ck == 2u64 || ck == 3u64;
                                    let vs = spec_eval_node(nodes@, shr_n as nat, env);
                                    assert(vs == (vn >> ck)) by (bit_vector)
                                        requires
                                            vs == ((vn & 0xffff_ffff_ffff_ffffu64) >> ck) & 0xffff_ffff_ffff_ffffu64,
                                            ck == 1u64 || ck == 2u64 || ck == 3u64;
                                    assert(vx < (vn >> ck));
                                    let sc64 = scale as u64;
                                    let vprod = vx.wrapping_mul(sc64);
                                    let vsum = 0u64.wrapping_add(vprod);
                                    let vaddr = spec_eval_node(nodes@, lhs as nat, env);
                                    lemma_u64_mul_eq_wrapping(vx, sc64);
                                    lemma_u64_add_sub_eq_wrapping(0u64, vprod);
                                    lemma_u64_add_sub_eq_wrapping(vsum, disp);
                                    assert(vaddr == (add(vsum, disp) & 0xffff_ffff_ffff_ffffu64));
                                    assert(vaddr < vn) by (bit_vector)
                                        requires
                                            ck == 1u64 || ck == 2u64 || ck == 3u64,
                                            sc64 == (1u64 << ck),
                                            disp < sc64,
                                            vx < (vn >> ck),
                                            vprod == mul(vx, sc64),
                                            vsum == add(0u64, vprod),
                                            vaddr == (add(vsum, disp) & 0xffff_ffff_ffff_ffffu64);
                                };
                            }
                            return true;
                        }
                    }
                    if let SymNode::ShiftVal { sh_op: ShiftOp::Shl, w: Width::W64, a: ix, cnt: cnt_shl } = nodes[lhs as usize] {
                        if ix == x {
                            if let SymNode::Const(ck2) = nodes[cnt_shl as usize] {
                                if ck2 == ck {
                                    proof {
                                        reveal(spec_eval_shift_val);
                                        reveal(spec_compute_shift);
                                        assert forall|env: PubEnv|
                                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                        by {
                                            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                            lemma_eval_const_node(nodes@, cnt_shr as nat, ck, env);
                                            lemma_eval_const_node(nodes@, cnt_shl as nat, ck2, env);
                                            lemma_eval_shift_val_node(nodes@, num_vars as int, shr_n as nat, ShiftOp::Shr, Width::W64, n, cnt_shr, env);
                                            lemma_eval_shift_val_node(nodes@, num_vars as int, lhs as nat, ShiftOp::Shl, Width::W64, ix, cnt_shl, env);
                                            let vx = spec_eval_node(nodes@, x as nat, env);
                                            let vn = spec_eval_node(nodes@, rhs as nat, env);
                                            assert((spec_extract_byte(ck, 0) & 63u8) as u64 == ck) by (bit_vector)
                                                requires ck == 1u64 || ck == 2u64 || ck == 3u64;
                                            let vs = spec_eval_node(nodes@, shr_n as nat, env);
                                            let vl = spec_eval_node(nodes@, lhs as nat, env);
                                            assert(vl < vn) by (bit_vector)
                                                requires
                                                    ck == 1u64 || ck == 2u64 || ck == 3u64,
                                                    vs == ((vn & 0xffff_ffff_ffff_ffffu64) >> ck) & 0xffff_ffff_ffff_ffffu64,
                                                    vl == ((vx & 0xffff_ffff_ffff_ffffu64) << ck) & 0xffff_ffff_ffff_ffffu64,
                                                    vx < vs;
                                        };
                                    }
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

#[verifier::rlimit(20)]
fn check_shr_mono_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    x: u16,
    y: u16,
    lhs: u16,
    rhs: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        (i1 as int) < step_idx,
        steps@[i1 as int].out == (Constraint::Ule { a: x, b: y }),
        out == (Constraint::Ule { a: lhs, b: rhs }),
        (x as int) < nodes@.len(),
        (y as int) < nodes@.len(),
        (lhs as int) < nodes@.len(),
        (rhs as int) < nodes@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    proof {
        assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
        assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
    }
    if let (
        SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: x1, cnt: c1 },
        SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: y1, cnt: c2 },
    ) = (nodes[lhs as usize], nodes[rhs as usize]) {
        if x1 == x && y1 == y {
            if let (SymNode::Const(k1), SymNode::Const(k2)) = (nodes[c1 as usize], nodes[c2 as usize]) {
                if k1 == k2 && k1 > 0u64 && k1 < 64u64 {
                    proof {
                        reveal(spec_eval_shift_val);
                        reveal(spec_compute_shift);
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                            lemma_eval_const_node(nodes@, c1 as nat, k1, env);
                            lemma_eval_const_node(nodes@, c2 as nat, k2, env);
                            lemma_eval_shift_val_node(nodes@, num_vars as int, lhs as nat, ShiftOp::Shr, Width::W64, x1, c1, env);
                            lemma_eval_shift_val_node(nodes@, num_vars as int, rhs as nat, ShiftOp::Shr, Width::W64, y1, c2, env);
                            let vx = spec_eval_node(nodes@, x as nat, env);
                            let vy = spec_eval_node(nodes@, y as nat, env);
                            assert((spec_extract_byte(k1, 0) & 63u8) as u64 == k1) by (bit_vector)
                                requires k1 < 64u64;
                            lemma_bv_ring_basic(vx, 0u64, 0u64);
                            lemma_bv_ring_basic(vy, 0u64, 0u64);
                            lemma_bv_ring_basic(vx >> k1, 0u64, 0u64);
                            lemma_bv_ring_basic(vy >> k1, 0u64, 0u64);
                            lemma_bv_shr_shl_mul(vx, vy, k1);
                        };
                    }
                    return true;
                }
            }
        }
    }
    false
}

#[verifier::rlimit(20)]
fn check_min_idiom_w32_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    a: u16,
    b: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        out == (Constraint::Ule { a, b }),
        (a as int) < nodes@.len(),
        (b as int) < nodes@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if let SymNode::AluVal {
        bin_op: AluOp::And,
        w: Width::W64,
        a: ite_n,
        b: mask_n,
        cf_in: AbsFlagPub::Const(false),
    } = nodes[a as usize] {
        proof {
            assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int));
            assert(spec_node_wf(nodes@[ite_n as int], ite_n as int, num_vars as int));
        }
        if let SymNode::Const(cm) = nodes[mask_n as usize] {
            if cm == 0xffff_ffffu64 {
                if let SymNode::Ite { cond: AbsFlagPub::Sym(fn_idx), t_val, f_val } = nodes[ite_n as usize] {
                    if b == t_val || b == f_val {
                        proof { assert(spec_node_wf(nodes@[fn_idx as int], fn_idx as int, num_vars as int)); }
                        if let SymNode::CondCode { cc, cf: AbsFlag::Sym(cfn), pf, zf, sf, of } = nodes[fn_idx as usize] {
                            let cc_low = cc & 0xf;
                            if cc_low == 0x2 || cc_low == 0x3 {
                                proof { assert(spec_node_wf(nodes@[cfn as int], cfn as int, num_vars as int)); }
                                if let SymNode::AluFlag { bin_op: AluOp::Cmp, w: Width::W32, a: x, b: y, cf_in, which: FlagId::Cf } = nodes[cfn as usize] {
                                    let matched = (cc_low == 0x2 && x == t_val && y == f_val)
                                        || (cc_low == 0x3 && x == f_val && y == t_val);
                                    if matched {
                                        proof {
                                            assert forall|env: PubEnv|
                                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                            by {
                                                lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::And, Width::W64, ite_n, mask_n, false, env);
                                                lemma_eval_const_node(nodes@, mask_n as nat, cm, env);
                                                lemma_eval_ite_sym_node(nodes@, num_vars as int, ite_n as nat, fn_idx, t_val, f_val, env);
                                                if cc_low == 0x2 {
                                                    lemma_eval_cond_code_cf_0x2_node(nodes@, num_vars as int, fn_idx as nat, cc, cfn, pf, zf, sf, of, env);
                                                } else {
                                                    lemma_eval_cond_code_cf_0x3_node(nodes@, num_vars as int, fn_idx as nat, cc, cfn, pf, zf, sf, of, env);
                                                }
                                                lemma_eval_alu_flag_node(nodes@, num_vars as int, cfn as nat, AluOp::Cmp, Width::W32, x, y, cf_in, FlagId::Cf, env);
                                                let vx = spec_eval_node(nodes@, x as nat, env);
                                                let vy = spec_eval_node(nodes@, y as nat, env);
                                                let vite = spec_eval_node(nodes@, ite_n as nat, env);
                                                let cfb = spec_eval_abs_flag_pub(nodes@, cf_in, env);
                                                lemma_alu_w64_val_props(vite, cm);
                                                lemma_flag_bridge_cmp_sub(AluOp::Cmp, Width::W32, vx, vy, cfb);
                                                assert((vx & 0xffff_ffffu64) <= vx && (vy & 0xffff_ffffu64) <= vy) by (bit_vector);
                                            };
                                        }
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

#[verifier::rlimit(20)]
fn check_addr_mask_ule_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    a: u16,
    b: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        out == (Constraint::Ule { a, b }),
        (a as int) < nodes@.len(),
        (b as int) < nodes@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if let (
        SymNode::AddrVal { base: b1, index: i1, scale: s1, disp: d1, mask: m1 },
        SymNode::AddrVal { base: b2, index: i2, scale: s2, disp: d2, mask: m2 },
    ) = (nodes[a as usize], nodes[b as usize]) {
        let b_eq = match (b1, b2) {
            (None, None) => true,
            (Some(x), Some(y)) => x == y,
            _ => false,
        };
        let i_eq = match (i1, i2) {
            (None, None) => true,
            (Some(x), Some(y)) => x == y,
            _ => false,
        };
        if m2 == u64::MAX && b_eq && i_eq && s1 == s2 && d1 == d2 {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    lemma_eval_addr_val_node(nodes@, num_vars as int, a as nat, b1, i1, s1, d1, m1, env);
                    lemma_eval_addr_val_node(nodes@, num_vars as int, b as nat, b2, i2, s2, d2, m2, env);
                    let bv = match b1 {
                        None => 0u64,
                        Some(bn) => spec_eval_node(nodes@, bn as nat, env),
                    };
                    let iv = match i1 {
                        None => 0u64,
                        Some(ixn) => spec_eval_node(nodes@, ixn as nat, env).wrapping_mul(s1 as u64),
                    };
                    let raw = bv.wrapping_add(iv).wrapping_add(d1);
                    assert((raw & m1) <= (raw & 0xffff_ffff_ffff_ffffu64)) by (bit_vector);
                };
            }
            return true;
        }
    }
    false
}

/// `ShlW32Bound`: `Ule(x, Const(cb)) ==> Ule(ShiftVal(Shl, W32, x, Const(ck)), Const(cr))`
/// when `ck < 32 && cb <= (0xffff_ffffu64 >> ck) && (cb << ck) <= cr`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_shl_w32_bound_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    x: u16,
    bnd: u16,
    lhs: u16,
    rhs: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        (i1 as int) < step_idx,
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        steps@[i1 as int].out == (Constraint::Ule { a: x, b: bnd }),
        out == (Constraint::Ule { a: lhs, b: rhs }),
        (x as int) < nodes@.len(),
        (bnd as int) < nodes@.len(),
        (lhs as int) < nodes@.len(),
        (rhs as int) < nodes@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if let (SymNode::Const(cb), SymNode::Const(cr)) = (nodes[bnd as usize], nodes[rhs as usize]) {
        if let SymNode::ShiftVal { sh_op: ShiftOp::Shl, w: Width::W32, a: x1, cnt } = nodes[lhs as usize] {
            if x1 == x {
                proof { assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int)); }
                if let SymNode::Const(ck) = nodes[cnt as usize] {
                    if ck > 0u64 && ck < 32u64 && cb <= (0xffff_ffffu64 >> ck) && (cb << ck) <= cr {
                        proof {
                            reveal(spec_eval_shift_val);
                            reveal(spec_compute_shift);
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                lemma_eval_const_node(nodes@, bnd as nat, cb, env);
                                lemma_eval_const_node(nodes@, rhs as nat, cr, env);
                                lemma_eval_const_node(nodes@, cnt as nat, ck, env);
                                lemma_eval_shift_val_node(nodes@, num_vars as int, lhs as nat, ShiftOp::Shl, Width::W32, x1, cnt, env);
                                let vx = spec_eval_node(nodes@, x as nat, env);
                                assert(spec_width_mask(Width::W32) == 0xffff_ffffu64);
                                assert(spec_shift_mask(Width::W32) == 31u8);
                                assert((spec_extract_byte(ck, 0) & 31u8) as u64 == ck) by (bit_vector)
                                    requires ck < 32u64;
                                assert(
                                    (((vx & 0xffff_ffffu64) << ck) & 0xffff_ffffu64) <= cr
                                ) by (bit_vector)
                                    requires
                                        vx <= cb,
                                        ck < 32u64,
                                        cb <= (0xffff_ffffu64 >> ck),
                                        (cb << ck) <= cr;
                            };
                        }
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// `AndW32ToW64`: `Ule(x, Const(cb))` with `cb <= 0xffff_ffff` ==>
/// `And(W32, x, Const(cm32)) == And(W64, x, Const(cm64))` whenever `(cm32 & 0xffff_ffff) == (cm64 & 0xffff_ffff)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_and_w32_to_w64_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    ux: u16,
    ubnd: u16,
    lhs: u16,
    rhs: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        (i1 as usize) < step_idx,
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        steps@[i1 as int].out == (Constraint::Ule { a: ux, b: ubnd }),
        out == (Constraint::Eq { a: lhs, b: rhs }),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    proof {
        assert(spec_constraint_wf(steps@[i1 as int].out, nodes@.len() as int));
        assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
        assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
    }
    if let (
        SymNode::Const(cb),
        SymNode::AluVal { bin_op: AluOp::And, w: w1, a: x1, b: m32, cf_in: AbsFlagPub::Const(false) },
        SymNode::AluVal { bin_op: AluOp::And, w: Width::W64, a: x2, b: m64, cf_in: AbsFlagPub::Const(false) },
    ) = (nodes[ubnd as usize], nodes[lhs as usize], nodes[rhs as usize]) {
        if matches!(w1, Width::W32 | Width::W64) && cb <= 0xffff_ffffu64 && x1 == ux && x2 == ux {
            if let (SymNode::Const(cm32), SymNode::Const(cm64)) = (nodes[m32 as usize], nodes[m64 as usize]) {
                let hi: u64 = if cb <= 0xfffu64 {
                    0xfffu64
                } else if cb <= 0xffffu64 {
                    0xffffu64
                } else {
                    0xffff_ffffu64
                };
                if (cm32 & hi) == (cm64 & hi) {
                    proof {
                        reveal(spec_eval_alu_val);
                        reveal(spec_compute_alu);
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                            lemma_eval_const_node(nodes@, ubnd as nat, cb, env);
                            lemma_eval_const_node(nodes@, m32 as nat, cm32, env);
                            lemma_eval_const_node(nodes@, m64 as nat, cm64, env);
                            lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::And, w1, x1, m32, false, env);
                            lemma_eval_alu_val_node(nodes@, num_vars as int, rhs as nat, AluOp::And, Width::W64, x2, m64, false, env);
                            let vx = spec_eval_node(nodes@, ux as nat, env);
                            assert(spec_width_mask(Width::W64) == u64::MAX);
                            if w1 == Width::W32 {
                                assert(spec_width_mask(Width::W32) == 0xffff_ffffu64);
                                assert(((vx & 0xffff_ffffu64) & (cm32 & 0xffff_ffffu64))
                                    == ((vx & u64::MAX) & (cm64 & u64::MAX))) by (bit_vector)
                                    requires
                                        vx <= cb,
                                        cb <= hi,
                                        hi == 0xfffu64 || hi == 0xffffu64 || hi == 0xffff_ffffu64,
                                        (cm32 & hi) == (cm64 & hi);
                            } else {
                                assert(((vx & u64::MAX) & (cm32 & u64::MAX))
                                    == ((vx & u64::MAX) & (cm64 & u64::MAX))) by (bit_vector)
                                    requires
                                        vx <= cb,
                                        cb <= hi,
                                        hi == 0xfffu64 || hi == 0xffffu64 || hi == 0xffff_ffffu64,
                                        (cm32 & hi) == (cm64 & hi);
                            }
                        };
                    }
                    return true;
                }
            }
        }
    }
    false
}

} // verus!
