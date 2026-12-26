//! Proof-step rule checkers: division, ring identities, disjointness, flag bridges, and drivers.

use super::dag::*;
use super::proof_lemmas::*;
use super::proof_rules_basic::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use vstd::prelude::*;

verus! {

fn extract_div_quot_w64_const_exec(nodes: &[SymNode], dq: u16) -> (out: Option<(u16, u16, u16, u64)>)
    requires
        (dq as int) < nodes@.len(),
    ensures
        match out {
            None => true,
            Some((x, z, d_n, cd)) =>
                cd > 0u64
                && nodes@[dq as int] == (SymNode::DivQuot { signed: false, w: Width::W64, lo: x, hi: z, div: d_n })
                && (z as int) < nodes@.len()
                && nodes@[z as int] == SymNode::Const(0u64)
                && (d_n as int) < nodes@.len()
                && nodes@[d_n as int] == SymNode::Const(cd),
        },
{
    if let SymNode::DivQuot { signed: false, w: Width::W64, lo: x, hi: z, div: d_n } = nodes[dq as usize] {
        if (z as usize) < nodes.len() && (d_n as usize) < nodes.len() {
            if let (SymNode::Const(0), SymNode::Const(cd)) = (nodes[z as usize], nodes[d_n as usize]) {
                if cd > 0 {
                    return Some((x, z, d_n, cd));
                }
            }
        }
    }
    None
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn check_rule_div_quot_no_premise(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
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
        Constraint::Eq { a: lhs, b: rhs } => {
            proof {
                assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
                assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
            }
            if let Some((x, z, d_n, 3u64)) = extract_div_quot_w64_const_exec(nodes, rhs) {
                if let SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: mh, cnt } = nodes[lhs as usize] {
                    proof { assert(spec_node_wf(nodes@[mh as int], mh as int, num_vars as int)); }
                    if is_const_node_exec(nodes, cnt, 1u64) {
                        if let SymNode::MulHi { signed: false, w: Width::W64, a: ma, b: mb } = nodes[mh as usize] {
                            let m64 = 0xaaaa_aaaa_aaaa_aaabu64;
                            let m_match = (ma == x && is_const_node_exec(nodes, mb, m64))
                                || (mb == x && is_const_node_exec(nodes, ma, m64));
                            if m_match {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        lemma_eval_shift_val_node(nodes@, num_vars as int, lhs as nat, ShiftOp::Shr, Width::W64, mh, cnt, env);
                                        lemma_eval_mul_hi_node(nodes@, num_vars as int, mh as nat, false, Width::W64, ma, mb, env);
                                        lemma_eval_const_node(nodes@, cnt as nat, 1u64, env);
                                        lemma_eval_div_quot_node(nodes@, num_vars as int, rhs as nat, false, Width::W64, x, z, d_n, env);
                                        lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                                        lemma_eval_const_node(nodes@, d_n as nat, 3u64, env);
                                        let vx = spec_eval_node(nodes@, x as nat, env);
                                        if ma == x {
                                            lemma_eval_const_node(nodes@, mb as nat, m64, env);
                                        } else {
                                            lemma_eval_const_node(nodes@, ma as nat, m64, env);
                                        }
                                        lemma_div_quot_w64_eval(vx, 3u64);
                                        lemma_magic_div3_u64_mul_hi(vx);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                }
            }
        }
        Constraint::Ule { a: lhs, b: x } => {
            proof { assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int)); }
            if let SymNode::MulLo { signed, w: Width::W64, a: m1, b: m2 } = nodes[lhs as usize] {
                let pair_opt: Option<(u16, u16, u16, u16, u64)> =
                    if let Some((x1, z, d_n, cd)) = extract_div_quot_w64_const_exec(nodes, m1) {
                        if x1 == x && is_const_node_exec(nodes, m2, cd) {
                            Some((m1, m2, z, d_n, cd))
                        } else {
                            None
                        }
                    } else if let Some((x1, z, d_n, cd)) = extract_div_quot_w64_const_exec(nodes, m2) {
                        if x1 == x && is_const_node_exec(nodes, m1, cd) {
                            Some((m2, m1, z, d_n, cd))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                if let Some((dq, dk, z, d_n, cd)) = pair_opt {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_mul_lo_node(nodes@, num_vars as int, lhs as nat, signed, Width::W64, m1, m2, env);
                            lemma_eval_div_quot_node(nodes@, num_vars as int, dq as nat, false, Width::W64, x, z, d_n, env);
                            lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                            lemma_eval_const_node(nodes@, d_n as nat, cd, env);
                            lemma_eval_const_node(nodes@, dk as nat, cd, env);
                            let vx = spec_eval_node(nodes@, x as nat, env);
                            lemma_div_quot_w64_eval(vx, cd);
                            lemma_mul128_w64_lo(signed, vx / cd, cd);
                            lemma_mul128_w64_lo(signed, cd, vx / cd);
                            lemma_div_quot_w64_bounds(vx, vx, cd);
                        };
                    }
                    return true;
                }
            }
            if check_adc_const_bounds_exec(nodes, num_vars, steps, step_idx, lhs, x, out) {
                return true;
            }
        }
        _ => {}
    }
    false
}

/// `AdcConstBounds`: for `Adc(W64, Const(ca), Const(cb), _)` with `(ca as u128) + (cb as u128) + 1 <= u64::MAX`:
/// - `Ule(Adc(Const(ca), Const(cb), _), Const(hi))` whenever `ca + cb + 1 <= hi`
/// - `Ule(Const(lo), Adc(Const(ca), Const(cb), _))` whenever `lo <= ca + cb`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_adc_const_bounds_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    lhs: u16,
    rhs: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_constraint_wf(out, nodes@.len() as int),
        out == (Constraint::Ule { a: lhs, b: rhs }),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    proof {
        assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
        assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
    }
    match (nodes[lhs as usize], nodes[rhs as usize]) {
        (SymNode::AluVal { bin_op: AluOp::Adc, w: Width::W64, a: aa, b: ab, cf_in }, SymNode::Const(hi)) => {
            if let (SymNode::Const(ca), SymNode::Const(cb)) = (nodes[aa as usize], nodes[ab as usize]) {
                if (ca as u128) + (cb as u128) + 1u128 <= (hi as u128) {
                    proof {
                        reveal(spec_eval_node);
                        reveal(spec_eval_alu_val);
                        reveal(spec_compute_alu);
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_const_node(nodes@, aa as nat, ca, env);
                            lemma_eval_const_node(nodes@, ab as nat, cb, env);
                            lemma_eval_const_node(nodes@, rhs as nat, hi, env);
                            let cf_b = match cf_in {
                                AbsFlagPub::Const(b) => b,
                                AbsFlagPub::Sym(cn) => spec_eval_node(nodes@, cn as nat, env) != 0,
                            };
                            let cin: u64 = if cf_b { 1u64 } else { 0u64 };
                            let mask = spec_width_mask(Width::W64);
                            assert(mask == u64::MAX);
                            assert(spec_eval_node(nodes@, lhs as nat, env) == spec_eval_alu_val(AluOp::Adc, Width::W64, ca, cb, cf_b));
                            assert((((ca & u64::MAX).wrapping_add(cb & u64::MAX) & u64::MAX).wrapping_add(cin) & u64::MAX) <= hi) by (bit_vector)
                                requires
                                    (ca as u128) + (cb as u128) + 1u128 <= (hi as u128),
                                    cin == 0u64 || cin == 1u64;
                        };
                    }
                    return true;
                }
            }
        }
        (SymNode::Const(lo), SymNode::AluVal { bin_op: AluOp::Adc, w: Width::W64, a: aa, b: ab, cf_in }) => {
            if let (SymNode::Const(ca), SymNode::Const(cb)) = (nodes[aa as usize], nodes[ab as usize]) {
                if (ca as u128) + (cb as u128) + 1u128 <= (u64::MAX as u128)
                    && (lo as u128) <= (ca as u128) + (cb as u128)
                {
                    proof {
                        reveal(spec_eval_node);
                        reveal(spec_eval_alu_val);
                        reveal(spec_compute_alu);
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_const_node(nodes@, aa as nat, ca, env);
                            lemma_eval_const_node(nodes@, ab as nat, cb, env);
                            lemma_eval_const_node(nodes@, lhs as nat, lo, env);
                            let cf_b = match cf_in {
                                AbsFlagPub::Const(b) => b,
                                AbsFlagPub::Sym(cn) => spec_eval_node(nodes@, cn as nat, env) != 0,
                            };
                            let cin: u64 = if cf_b { 1u64 } else { 0u64 };
                            let mask = spec_width_mask(Width::W64);
                            assert(mask == u64::MAX);
                            assert(spec_eval_node(nodes@, rhs as nat, env) == spec_eval_alu_val(AluOp::Adc, Width::W64, ca, cb, cf_b));
                            assert(lo <= (((ca & u64::MAX).wrapping_add(cb & u64::MAX) & u64::MAX).wrapping_add(cin) & u64::MAX)) by (bit_vector)
                                requires
                                    (ca as u128) + (cb as u128) + 1u128 <= (u64::MAX as u128),
                                    (lo as u128) <= (ca as u128) + (cb as u128),
                                    cin == 0u64 || cin == 1u64;
                        };
                    }
                    return true;
                }
            }
        }
        _ => {}
    }
    false
}

proof fn lemma_sub_ne_contrapos(vx: u64, vy: u64, d: u64, w: Width)
    ensures
        vx == vy.wrapping_add(d) ==>
            spec_eval_alu_val(AluOp::Sub, w, vx, vy, false) == (d & spec_width_mask(w)),
        vx == vy ==>
            spec_eval_alu_val(AluOp::Sub, w, vx, vy, false) == 0u64,
{
    reveal(spec_eval_alu_val);
    reveal(spec_compute_alu);
    let mask = spec_width_mask(w);
    assert(mask == 0xffu64 || mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == u64::MAX);
    assert(
        (mask == 0xffu64 || mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == u64::MAX) ==> (
            ((((vy.wrapping_add(d)) & mask).wrapping_sub(vy & mask)) & mask) == (d & mask)
            && (((vy & mask).wrapping_sub(vy & mask)) & mask) == 0u64
        )
    ) by (bit_vector);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_sub_ne_contrapos_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    eq_l: u16,
    eq_r: u16,
    oa: u16,
    ob: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        (i1 as int) < step_idx,
        steps@[i1 as int].out == (Constraint::Eq { a: eq_l, b: eq_r }),
        out == (Constraint::Ne { a: oa, b: ob }),
        spec_constraint_wf(steps@[i1 as int].out, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    proof {
        assert(spec_node_wf(nodes@[eq_l as int], eq_l as int, num_vars as int));
        assert(spec_node_wf(nodes@[eq_r as int], eq_r as int, num_vars as int));
        assert(spec_node_wf(nodes@[oa as int], oa as int, num_vars as int));
        assert(spec_node_wf(nodes@[ob as int], ob as int, num_vars as int));
    }
    let sub_const_opt: Option<(u16, u16, Width, u16, u16, u64)> = match (nodes[eq_l as usize], nodes[eq_r as usize]) {
        (SymNode::AluVal { bin_op: AluOp::Sub, w, a: sx, b: sy, cf_in: AbsFlagPub::Const(false) }, SymNode::Const(c)) =>
            Some((eq_l, eq_r, w, sx, sy, c)),
        (SymNode::Const(c), SymNode::AluVal { bin_op: AluOp::Sub, w, a: sx, b: sy, cf_in: AbsFlagPub::Const(false) }) =>
            Some((eq_r, eq_l, w, sx, sy, c)),
        _ => None,
    };
    if let Some((sub_n, const_n, w, sx, sy, c)) = sub_const_opt {
        if ((oa == sx && ob == sy) || (oa == sy && ob == sx)) && c != 0u64 {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                    lemma_eval_alu_val_node(nodes@, num_vars as int, sub_n as nat, AluOp::Sub, w, sx, sy, false, env);
                    lemma_eval_const_node(nodes@, const_n as nat, c, env);
                    let vx = spec_eval_node(nodes@, sx as nat, env);
                    let vy = spec_eval_node(nodes@, sy as nat, env);
                    lemma_sub_ne_contrapos(vx, vy, 0u64, w);
                };
            }
            return true;
        }
        let yd_opt: Option<u16> = if oa == sx {
            Some(ob)
        } else if ob == sx {
            Some(oa)
        } else {
            None
        };
        if let Some(yd) = yd_opt {
            match nodes[yd as usize] {
                SymNode::AddrVal { base: Some(yb), index: None, scale: sc, disp: d, mask: u64::MAX } => {
                    if yb == sy && c != (d & width_mask(w)) {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                lemma_eval_alu_val_node(nodes@, num_vars as int, sub_n as nat, AluOp::Sub, w, sx, sy, false, env);
                                lemma_eval_const_node(nodes@, const_n as nat, c, env);
                                lemma_eval_addr_val_node(nodes@, num_vars as int, yd as nat, Some(yb), None, sc, d, u64::MAX, env);
                                let vx = spec_eval_node(nodes@, sx as nat, env);
                                let vy = spec_eval_node(nodes@, sy as nat, env);
                                lemma_bv_ring_basic(vy, 0u64, d);
                                lemma_bv_ring_basic(vy.wrapping_add(d), 0u64, 0u64);
                                lemma_sub_ne_contrapos(vx, vy, d, w);
                            };
                        }
                        return true;
                    }
                }
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: ya, b: dn, cf_in: AbsFlagPub::Const(false) } => {
                    let d_opt: Option<(u16, u64)> = if ya == sy {
                        match nodes[dn as usize] {
                            SymNode::Const(d) => Some((dn, d)),
                            _ => None,
                        }
                    } else if dn == sy {
                        match nodes[ya as usize] {
                            SymNode::Const(d) => Some((ya, d)),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some((d_node, d)) = d_opt {
                        if c != (d & width_mask(w)) {
                            proof {
                                reveal(spec_eval_alu_val);
                                reveal(spec_compute_alu);
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                    lemma_eval_alu_val_node(nodes@, num_vars as int, sub_n as nat, AluOp::Sub, w, sx, sy, false, env);
                                    lemma_eval_const_node(nodes@, const_n as nat, c, env);
                                    lemma_eval_alu_val_node(nodes@, num_vars as int, yd as nat, AluOp::Add, Width::W64, ya, dn, false, env);
                                    lemma_eval_const_node(nodes@, d_node as nat, d, env);
                                    let vx = spec_eval_node(nodes@, sx as nat, env);
                                    let vy = spec_eval_node(nodes@, sy as nat, env);
                                    lemma_bv_ring_basic(vy, d, 0u64);
                                    lemma_bv_ring_basic(d, vy, 0u64);
                                    lemma_bv_ring_basic(vy.wrapping_add(d), 0u64, 0u64);
                                    lemma_sub_ne_contrapos(vx, vy, d, w);
                                };
                            }
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    false
}

/// `DivQuotRemAdd1`: `Ult(MulLo(DivQuot(x, cd), cd), x) && Ule(x, Const(cb))` (`cd >= 2`, `cb <= u64::MAX - (cd - 1)`)
/// `==> Ule(AddrVal(Some(DivQuot(x, cd)), None, _, 1, MAX), DivQuot(AddrVal(Some(x), None, _, cd - 1, MAX), cd))`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_div_quot_rem_add1_exec(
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
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        (i1 as int) < step_idx,
        (i2 as int) < step_idx,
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
    let (mul_n, x, u_x, u_cb, lhs, rhs) = match (steps[i1 as usize].out, steps[i2 as usize].out, out) {
        (Constraint::Ult { a: m, b: x }, Constraint::Ule { a: ux, b: ucb }, Constraint::Ule { a: l, b: r }) =>
            (m, x, ux, ucb, l, r),
        _ => return false,
    };
    if u_x != x {
        return false;
    }
    proof {
        assert(spec_node_wf(nodes@[mul_n as int], mul_n as int, num_vars as int));
        assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
        assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
    }
    let cb = match nodes[u_cb as usize] {
        SymNode::Const(c) => c,
        _ => return false,
    };
    let (q_n, sc_l) = match nodes[lhs as usize] {
        SymNode::AddrVal { base: Some(q), index: None, scale: sc, disp: 1u64, mask: u64::MAX } => (q, sc),
        _ => return false,
    };
    let (qx, qz, qd_n, cd) = match extract_div_quot_w64_const_exec(nodes, q_n) {
        Some(t) => t,
        None => return false,
    };
    if qx != x || cd < 2u64 || cb > u64::MAX - (cd - 1u64) {
        return false;
    }
    let (signed_m, m1, m2) = match nodes[mul_n as usize] {
        SymNode::MulLo { signed, w: Width::W64, a, b } => (signed, a, b),
        _ => return false,
    };
    let mul_ok = (m1 == q_n && is_const_node_exec(nodes, m2, cd))
        || (m2 == q_n && is_const_node_exec(nodes, m1, cd));
    if !mul_ok {
        return false;
    }
    let (rx, rz, rd_n, cd2) = match extract_div_quot_w64_const_exec(nodes, rhs) {
        Some(t) => t,
        None => return false,
    };
    if cd2 != cd {
        return false;
    }
    let (rxb, sc_r) = match nodes[rx as usize] {
        SymNode::AddrVal { base: Some(xb), index: None, scale: sc, disp, mask: u64::MAX } => {
            if disp == cd - 1u64 { (xb, sc) } else { return false; }
        }
        _ => return false,
    };
    if rxb != x {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
            implies #[trigger] spec_eval_constraint(nodes@, out, env)
        by {
            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
            lemma_eval_const_node(nodes@, u_cb as nat, cb, env);
            lemma_eval_mul_lo_node(nodes@, num_vars as int, mul_n as nat, signed_m, Width::W64, m1, m2, env);
            lemma_eval_div_quot_node(nodes@, num_vars as int, q_n as nat, false, Width::W64, qx, qz, qd_n, env);
            lemma_eval_const_node(nodes@, qz as nat, 0u64, env);
            lemma_eval_const_node(nodes@, qd_n as nat, cd, env);
            lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, Some(q_n), None, sc_l, 1u64, u64::MAX, env);
            lemma_eval_div_quot_node(nodes@, num_vars as int, rhs as nat, false, Width::W64, rx, rz, rd_n, env);
            lemma_eval_const_node(nodes@, rz as nat, 0u64, env);
            lemma_eval_const_node(nodes@, rd_n as nat, cd, env);
            lemma_eval_addr_val_node(nodes@, num_vars as int, rx as nat, Some(x), None, sc_r, (cd - 1u64) as u64, u64::MAX, env);
            if m1 == q_n {
                lemma_eval_const_node(nodes@, m2 as nat, cd, env);
            } else {
                lemma_eval_const_node(nodes@, m1 as nat, cd, env);
            }
            let vx = spec_eval_node(nodes@, x as nat, env);
            lemma_div_quot_w64_eval(vx, cd);
            let vq = vx / cd;
            lemma_mul128_w64_lo(signed_m, vq, cd);
            lemma_mul128_w64_lo(signed_m, cd, vq);
            lemma_bv_ring_basic(vq, 0u64, 1u64);
            lemma_bv_ring_basic(vq.wrapping_add(1u64), 0u64, 0u64);
            lemma_bv_ring_basic(vx, 0u64, (cd - 1u64) as u64);
            lemma_bv_ring_basic(vx.wrapping_add((cd - 1u64) as u64), 0u64, 0u64);
            let vrx = vx.wrapping_add((cd - 1u64) as u64);
            lemma_div_quot_w64_eval(vrx, cd);
            assert(vrx == (vx + cd - 1) as u64);
            assert((vq as int) * (cd as int) <= (vx as int)) by (nonlinear_arith)
                requires vq == vx / cd, cd >= 2u64;
            assert(vq.wrapping_mul(cd) == ((vq as int) * (cd as int)) as u64);
            assert((vq as int) * (cd as int) < (vx as int));
            assert((vq as int + 1) * (cd as int) <= (vrx as int)) by (nonlinear_arith)
                requires
                    (vq as int) * (cd as int) < (vx as int),
                    (vrx as int) == (vx as int) + (cd as int) - 1,
                    cd >= 2u64;
            assert((vq as int) + 1 <= (vrx / cd) as int) by (nonlinear_arith)
                requires
                    (vq as int + 1) * (cd as int) <= (vrx as int),
                    cd >= 2u64,
                    vrx / cd == ((vrx as int) / (cd as int)) as u64;
            assert(vq < u64::MAX) by (nonlinear_arith)
                requires vq == vx / cd, cd >= 2u64;
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn check_rule_div_quot_with_premises(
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
    if let (Some(i1), None) = (p1, p2) {
        proof { assert(spec_constraint_wf(steps@[i1 as int].out, nodes@.len() as int)); }
        let c1 = steps[i1 as usize].out;
        match (c1, out) {
            (Constraint::Ule { a: u1, b: u2 }, Constraint::Eq { a: lhs, b: rhs }) => {
                if check_xor_mask_sub_exec(nodes, num_vars, steps, step_idx, i1, u1, u2, lhs, rhs, out) {
                    return true;
                }
                proof {
                    assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
                    assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
                }
                if let SymNode::Const(cb) = nodes[u2 as usize] {
                    if cb <= 0xffff_ffffu64 {
                        if let Some((x, z, d_n, 3u64)) = extract_div_quot_w64_const_exec(nodes, rhs) {
                            if x == u1 {
                                if let SymNode::ShiftVal { sh_op: ShiftOp::Shr, w: Width::W64, a: ml, cnt } = nodes[lhs as usize] {
                                    proof { assert(spec_node_wf(nodes@[ml as int], ml as int, num_vars as int)); }
                                    if is_const_node_exec(nodes, cnt, 33u64) {
                                        if let SymNode::MulLo { signed, w: Width::W64, a: ma, b: mb } = nodes[ml as usize] {
                                            let m32 = 0xaaaa_aaabu64;
                                            let m_match = (ma == x && is_const_node_exec(nodes, mb, m32))
                                                || (mb == x && is_const_node_exec(nodes, ma, m32));
                                            if m_match {
                                                proof {
                                                    assert forall|env: PubEnv|
                                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                                    by {
                                                        assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                                        lemma_eval_const_node(nodes@, u2 as nat, cb, env);
                                                        lemma_eval_shift_val_node(nodes@, num_vars as int, lhs as nat, ShiftOp::Shr, Width::W64, ml, cnt, env);
                                                        lemma_eval_mul_lo_node(nodes@, num_vars as int, ml as nat, signed, Width::W64, ma, mb, env);
                                                        lemma_eval_const_node(nodes@, cnt as nat, 33u64, env);
                                                        lemma_eval_div_quot_node(nodes@, num_vars as int, rhs as nat, false, Width::W64, x, z, d_n, env);
                                                        lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                                                        lemma_eval_const_node(nodes@, d_n as nat, 3u64, env);
                                                        let vx = spec_eval_node(nodes@, x as nat, env);
                                                        if ma == x {
                                                            lemma_eval_const_node(nodes@, mb as nat, m32, env);
                                                        } else {
                                                            lemma_eval_const_node(nodes@, ma as nat, m32, env);
                                                        }
                                                        lemma_div_quot_w64_eval(vx, 3u64);
                                                        lemma_magic_div3_u32_mul_lo(signed, vx);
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
            (Constraint::Ule { a: u1, b: u2 }, Constraint::Ule { a: lhs, b: rhs }) => {
                proof {
                    assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
                    assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
                }
                // 1) `DivQuotUpperConst`: `Ule(x, Const(cb)) ==> Ule(DivQuot(x, cd), Const(cr))` (`cr >= cb / cd`)
                if let Some((x, z, d_n, cd)) = extract_div_quot_w64_const_exec(nodes, lhs) {
                    if x == u1 {
                        if let (SymNode::Const(cb), SymNode::Const(cr)) = (nodes[u2 as usize], nodes[rhs as usize]) {
                            if cr >= cb / cd {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                        lemma_eval_const_node(nodes@, u2 as nat, cb, env);
                                        lemma_eval_const_node(nodes@, rhs as nat, cr, env);
                                        lemma_eval_div_quot_node(nodes@, num_vars as int, lhs as nat, false, Width::W64, x, z, d_n, env);
                                        lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                                        lemma_eval_const_node(nodes@, d_n as nat, cd, env);
                                        let vx = spec_eval_node(nodes@, x as nat, env);
                                        lemma_div_quot_w64_eval(vx, cd);
                                        lemma_div_quot_w64_bounds(vx, cb, cd);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                    // 2) `DivQuotMono`: `Ule(x, y) ==> Ule(DivQuot(x, cd), DivQuot(y, cd))`
                    if let Some((y, z2, d_n2, cd2)) = extract_div_quot_w64_const_exec(nodes, rhs) {
                        if x == u1 && y == u2 && cd == cd2 {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                    lemma_eval_div_quot_node(nodes@, num_vars as int, lhs as nat, false, Width::W64, x, z, d_n, env);
                                    lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                                    lemma_eval_const_node(nodes@, d_n as nat, cd, env);
                                    lemma_eval_div_quot_node(nodes@, num_vars as int, rhs as nat, false, Width::W64, y, z2, d_n2, env);
                                    lemma_eval_const_node(nodes@, z2 as nat, 0u64, env);
                                    lemma_eval_const_node(nodes@, d_n2 as nat, cd2, env);
                                    let vx = spec_eval_node(nodes@, x as nat, env);
                                    let vy = spec_eval_node(nodes@, y as nat, env);
                                    lemma_div_quot_w64_eval(vx, cd);
                                    lemma_div_quot_w64_eval(vy, cd);
                                    lemma_div_quot_w64_bounds(vx, vy, cd);
                                };
                            }
                            return true;
                        }
                    }
                    // 3) `DivQuotPredStep`: `Ule(Const(clo), x)` (`clo >= 1`) `==> Ule(DivQuot(x, cd), DivQuot(x - 1, cd) + 1)`
                    if x == u2 {
                        if let SymNode::Const(clo) = nodes[u1 as usize] {
                            if clo >= 1 {
                                if let SymNode::AddrVal { base: Some(dq_m1), index: None, scale: sc, disp: 1, mask: u64::MAX } = nodes[rhs as usize] {
                                    proof { assert(spec_node_wf(nodes@[dq_m1 as int], dq_m1 as int, num_vars as int)); }
                                    if let Some((xm1, z2, d_n2, cd2)) = extract_div_quot_w64_const_exec(nodes, dq_m1) {
                                        proof { assert(spec_node_wf(nodes@[xm1 as int], xm1 as int, num_vars as int)); }
                                        if cd == cd2 {
                                            if let SymNode::AddrVal { base: Some(x2), index: None, scale: sc2, disp: u64::MAX, mask: u64::MAX } = nodes[xm1 as usize] {
                                                if x2 == x {
                                                    proof {
                                                        assert forall|env: PubEnv|
                                                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                                        by {
                                                            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                                            lemma_eval_const_node(nodes@, u1 as nat, clo, env);
                                                            lemma_eval_div_quot_node(nodes@, num_vars as int, lhs as nat, false, Width::W64, x, z, d_n, env);
                                                            lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                                                            lemma_eval_const_node(nodes@, d_n as nat, cd, env);
                                                            lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, Some(dq_m1), None, sc, 1u64, u64::MAX, env);
                                                            lemma_eval_div_quot_node(nodes@, num_vars as int, dq_m1 as nat, false, Width::W64, xm1, z2, d_n2, env);
                                                            lemma_eval_const_node(nodes@, z2 as nat, 0u64, env);
                                                            lemma_eval_const_node(nodes@, d_n2 as nat, cd2, env);
                                                            lemma_eval_addr_val_node(nodes@, num_vars as int, xm1 as nat, Some(x2), None, sc2, u64::MAX, u64::MAX, env);
                                                            let vx = spec_eval_node(nodes@, x as nat, env);
                                                            lemma_bv_ring_basic(vx, 0u64, u64::MAX);
                                                            lemma_bv_ring_basic(vx.wrapping_add(u64::MAX), 0u64, 0u64);
                                                            let vxm1 = spec_eval_node(nodes@, xm1 as nat, env);
                                                            assert(vxm1 == vx.wrapping_add(u64::MAX));
                                                            lemma_div_quot_w64_eval(vx, cd);
                                                            lemma_div_quot_w64_eval(vxm1, cd);
                                                            lemma_bv_ring_basic(vxm1 / cd, 0u64, 1u64);
                                                            lemma_bv_ring_basic((vxm1 / cd).wrapping_add(1u64), 0u64, 0u64);
                                                            lemma_div_quot_w64_bounds(vx, vx, cd);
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
                // 4) `DivQuotLowerConst`: `Ule(Const(clo), x) ==> Ule(Const(cl), DivQuot(x, cd))` (`cl <= clo / cd`)
                if let Some((x, z, d_n, cd)) = extract_div_quot_w64_const_exec(nodes, rhs) {
                    if x == u2 {
                        if let (SymNode::Const(clo), SymNode::Const(cl)) = (nodes[u1 as usize], nodes[lhs as usize]) {
                            if cl <= clo / cd {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                        lemma_eval_const_node(nodes@, u1 as nat, clo, env);
                                        lemma_eval_const_node(nodes@, lhs as nat, cl, env);
                                        lemma_eval_div_quot_node(nodes@, num_vars as int, rhs as nat, false, Width::W64, x, z, d_n, env);
                                        lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                                        lemma_eval_const_node(nodes@, d_n as nat, cd, env);
                                        let vx = spec_eval_node(nodes@, x as nat, env);
                                        lemma_div_quot_w64_eval(vx, cd);
                                        lemma_div_quot_w64_bounds(clo, vx, cd);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                }
                // 5) `DivQuotEuclideanUpper`: `Ule(x, Const(cb)) ==> Ule(x, (x / cd) * cd + (cd - 1))` (`cb <= u64::MAX - (cd - 1)`)
                if lhs == u1 {
                    if let SymNode::Const(cb) = nodes[u2 as usize] {
                        if let SymNode::AddrVal { base: Some(ml), index: None, scale: sc, disp, mask: u64::MAX } = nodes[rhs as usize] {
                            proof { assert(spec_node_wf(nodes@[ml as int], ml as int, num_vars as int)); }
                            if let SymNode::MulLo { signed, w: Width::W64, a: m1, b: m2 } = nodes[ml as usize] {
                                let pair_opt: Option<(u16, u16, u16, u16, u64)> =
                                    if let Some((x1, z, d_n, cd)) = extract_div_quot_w64_const_exec(nodes, m1) {
                                        if x1 == lhs && is_const_node_exec(nodes, m2, cd) {
                                            Some((m1, m2, z, d_n, cd))
                                        } else {
                                            None
                                        }
                                    } else if let Some((x1, z, d_n, cd)) = extract_div_quot_w64_const_exec(nodes, m2) {
                                        if x1 == lhs && is_const_node_exec(nodes, m1, cd) {
                                            Some((m2, m1, z, d_n, cd))
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    };
                                if let Some((dq, dk, z, d_n, cd)) = pair_opt {
                                    if disp == cd - 1 && cb <= u64::MAX - (cd - 1) {
                                        proof {
                                            assert forall|env: PubEnv|
                                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                            by {
                                                assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                                lemma_eval_const_node(nodes@, u2 as nat, cb, env);
                                                lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, Some(ml), None, sc, disp, u64::MAX, env);
                                                lemma_eval_mul_lo_node(nodes@, num_vars as int, ml as nat, signed, Width::W64, m1, m2, env);
                                                lemma_eval_div_quot_node(nodes@, num_vars as int, dq as nat, false, Width::W64, lhs, z, d_n, env);
                                                lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                                                lemma_eval_const_node(nodes@, d_n as nat, cd, env);
                                                lemma_eval_const_node(nodes@, dk as nat, cd, env);
                                                let vx = spec_eval_node(nodes@, lhs as nat, env);
                                                lemma_div_quot_w64_eval(vx, cd);
                                                lemma_mul128_w64_lo(signed, vx / cd, cd);
                                                lemma_mul128_w64_lo(signed, cd, vx / cd);
                                                let vmul = (vx / cd).wrapping_mul(cd);
                                                lemma_bv_ring_basic(vmul, 0u64, disp);
                                                lemma_bv_ring_basic(vmul.wrapping_add(disp), 0u64, 0u64);
                                                lemma_div_quot_w64_bounds(vx, vx, cd);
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
            (Constraint::Ne { a: m_lhs, b: m_rhs }, Constraint::Ne { a: oa, b: ob }) => {
                proof {
                    assert(spec_node_wf(nodes@[m_lhs as int], m_lhs as int, num_vars as int));
                    assert(spec_node_wf(nodes@[m_rhs as int], m_rhs as int, num_vars as int));
                }
                if let (
                    SymNode::MulLo { signed: s1, w: Width::W64, a: a1, b: b1 },
                    SymNode::MulLo { signed: s2, w: Width::W64, a: a2, b: b2 },
                ) = (nodes[m_lhs as usize], nodes[m_rhs as usize]) {
                    let same_b = b1 == b2 || match (nodes[b1 as usize], nodes[b2 as usize]) {
                        (SymNode::Const(c1), SymNode::Const(c2)) => c1 == c2,
                        _ => false,
                    };
                    if same_b && ((oa == a1 && ob == a2) || (oa == a2 && ob == a1)) {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                                lemma_eval_mul_lo_node(nodes@, num_vars as int, m_lhs as nat, s1, Width::W64, a1, b1, env);
                                lemma_eval_mul_lo_node(nodes@, num_vars as int, m_rhs as nat, s2, Width::W64, a2, b2, env);
                                let va1 = spec_eval_node(nodes@, a1 as nat, env);
                                let vb1 = spec_eval_node(nodes@, b1 as nat, env);
                                let va2 = spec_eval_node(nodes@, a2 as nat, env);
                                let vb2 = spec_eval_node(nodes@, b2 as nat, env);
                                lemma_mul128_w64_lo(s1, va1, vb1);
                                lemma_mul128_w64_lo(s2, va2, vb2);
                                if b1 != b2 {
                                    if let (SymNode::Const(ck1), SymNode::Const(ck2)) = (nodes@[b1 as int], nodes@[b2 as int]) {
                                        lemma_eval_const_node(nodes@, b1 as nat, ck1, env);
                                        lemma_eval_const_node(nodes@, b2 as nat, ck2, env);
                                    }
                                }
                            };
                        }
                        return true;
                    }
                }
            }
            (Constraint::Eq { a: eq_l, b: eq_r }, Constraint::Ne { a: oa, b: ob }) => {
                if check_sub_ne_contrapos_exec(nodes, num_vars, steps, step_idx, i1, eq_l, eq_r, oa, ob, out) {
                    return true;
                }
            }
            (Constraint::Ult { a: z, b: d_prem }, Constraint::Ult { a: rem_n, b: d_out }) => {
                if check_div_rem_bound_exec(nodes, num_vars, steps, step_idx, i1, z, d_prem, rem_n, d_out, out) {
                    return true;
                }
            }
            (Constraint::Ult { a: z, b: d_prem }, Constraint::DivValid { signed: false, w: Width::W64, lo, hi, div }) => {
                if check_div_valid_zero_hi_exec(nodes, num_vars, steps, step_idx, i1, None, z, d_prem, Width::W64, lo, hi, div, out) {
                    return true;
                }
            }
            _ => {}
        }
    } else if let (Some(i1), Some(i2)) = (p1, p2) {
        if check_div_quot_rem_add1_exec(nodes, num_vars, steps, step_idx, i1, i2, out) {
            return true;
        }
        proof { assert(spec_constraint_wf(steps@[i1 as int].out, nodes@.len() as int)); }
        if let (
            Constraint::Ult { a: z, b: d_prem },
            Constraint::DivValid { signed: false, w, lo, hi, div },
        ) = (steps[i1 as usize].out, out) {
            if check_div_valid_zero_hi_exec(nodes, num_vars, steps, step_idx, i1, Some(i2), z, d_prem, w, lo, hi, div, out) {
                return true;
            }
        }
    }
    false
}

/// `UnsignedDivValidZeroHi`: `hi == Const(0)` + `Ult(Const(0), div)` (+ `Ule(div, Const(cb))` with
/// `cb <= width_mask(w)` for `W16`/`W32`) ==> `DivValid { signed: false, w, lo, hi, div }`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_div_valid_zero_hi_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    i2_opt: Option<u16>,
    z: u16,
    d_prem: u16,
    w: Width,
    lo: u16,
    hi: u16,
    div: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        (i1 as int) < step_idx,
        i2_opt.is_none() || (i2_opt.unwrap() as int) < step_idx,
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(steps@[i1 as int].out, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        steps@[i1 as int].out == (Constraint::Ult { a: z, b: d_prem }),
        out == (Constraint::DivValid { signed: false, w, lo, hi, div }),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if d_prem != div || !is_const_node_exec(nodes, z, 0u64) || !is_const_node_exec(nodes, hi, 0u64) {
        return false;
    }
    let w_mask: u64 = match w {
        Width::W64 => u64::MAX,
        Width::W32 => 0xffff_ffffu64,
        Width::W16 => 0xffffu64,
        Width::W8 => return false,
    };
    let bound_ok = match (w, i2_opt) {
        (Width::W64, None) => true,
        (Width::W32 | Width::W16, Some(i2)) => {
            proof { assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int)); }
            if let Constraint::Ule { a: u_d, b: u_cb } = steps[i2 as usize].out {
                if u_d == div {
                    if let SymNode::Const(cb) = nodes[u_cb as usize] {
                        cb <= w_mask
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else {
                false
            }
        }
        _ => false,
    };
    if !bound_ok {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
            implies #[trigger] spec_eval_constraint(nodes@, out, env)
        by {
            assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
            reveal(spec_compute_div);
            lemma_eval_const_node(nodes@, z as nat, 0u64, env);
            lemma_eval_const_node(nodes@, hi as nat, 0u64, env);
            let vlo = spec_eval_node(nodes@, lo as nat, env);
            let vd = spec_eval_node(nodes@, div as nat, env);
            if let Some(i2) = i2_opt {
                assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                if let Constraint::Ule { b: u_cb, .. } = steps@[i2 as int].out {
                    if let SymNode::Const(cb) = nodes@[u_cb as int] {
                        lemma_eval_const_node(nodes@, u_cb as nat, cb, env);
                    }
                }
            }
            assert(vd <= w_mask);
            assert((vd & w_mask) == vd) by (bit_vector)
                requires
                    vd <= w_mask,
                    w_mask == 0xffffu64 || w_mask == 0xffff_ffffu64 || w_mask == 0xffff_ffff_ffff_ffffu64;
            let num: u128 = match w {
                Width::W16 => {
                    let n = ((vlo & 0xffffu64) as u128) | (((0u64 & 0xffffu64) as u128) << 16u128);
                    assert(n <= 0xffffu128) by (bit_vector)
                        requires n == (((vlo & 0xffffu64) as u128) | (((0u64 & 0xffffu64) as u128) << 16u128));
                    n
                }
                Width::W32 => {
                    let n = ((vlo & 0xffff_ffffu64) as u128) | (((0u64 & 0xffff_ffffu64) as u128) << 32u128);
                    assert(n <= 0xffff_ffffu128) by (bit_vector)
                        requires n == (((vlo & 0xffff_ffffu64) as u128) | (((0u64 & 0xffff_ffffu64) as u128) << 32u128));
                    n
                }
                Width::W64 => {
                    let n = (vlo as u128) | ((0u64 as u128) << 64u128);
                    assert(n <= 0xffff_ffff_ffff_ffffu128) by (bit_vector)
                        requires n == ((vlo as u128) | ((0u64 as u128) << 64u128));
                    n
                }
                Width::W8 => 0u128,
            };
            assert(num <= (w_mask as u128));
            let q: u128 = num / (vd as u128);
            assert(q <= num) by (nonlinear_arith)
                requires vd >= 1u64, q == num / (vd as u128);
            assert(q <= (w_mask as u128));
        };
    }
    true
}

/// `DivRemBound`: `Ult(Const(0), d) ==> Ult(DivRem(false, w, lo, hi, d), d)` for any width `w`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
fn check_div_rem_bound_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    z: u16,
    d_prem: u16,
    rem_n: u16,
    d_out: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        (i1 as int) < step_idx,
        spec_constraint_wf(steps@[i1 as int].out, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        steps@[i1 as int].out == (Constraint::Ult { a: z, b: d_prem }),
        out == (Constraint::Ult { a: rem_n, b: d_out }),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if d_prem != d_out || !is_const_node_exec(nodes, z, 0u64) {
        return false;
    }
    proof {
        assert(spec_node_wf(nodes@[rem_n as int], rem_n as int, num_vars as int));
    }
    if let SymNode::DivRem { signed: false, w, lo, hi, div } = nodes[rem_n as usize] {
        if div == d_out {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                    reveal(spec_compute_div);
                    lemma_eval_const_node(nodes@, z as nat, 0u64, env);
                    lemma_eval_div_rem_node(nodes@, num_vars as int, rem_n as nat, false, w, lo, hi, div, env);
                    let vlo = spec_eval_node(nodes@, lo as nat, env);
                    let vhi = spec_eval_node(nodes@, hi as nat, env);
                    let vd = spec_eval_node(nodes@, div as nat, env);
                    let mask = spec_width_mask(w);
                    assert((vd & mask) <= vd) by (bit_vector);
                    match spec_compute_div(false, w, vlo, vhi, vd) {
                        Some((_, r)) => {
                            let d = vd & mask;
                            let num: u128 = match w {
                                Width::W8 => (vlo & 0xffffu64) as u128,
                                Width::W16 => ((vlo & 0xffffu64) as u128) | (((vhi & 0xffffu64) as u128) << 16u128),
                                Width::W32 => ((vlo & 0xffff_ffffu64) as u128) | (((vhi & 0xffff_ffffu64) as u128) << 32u128),
                                Width::W64 => (vlo as u128) | ((vhi as u128) << 64u128),
                            };
                            assert(d != 0u64);
                            assert((num % (d as u128)) < (d as u128)) by (nonlinear_arith)
                                requires d > 0u64;
                            assert(r == (num % (d as u128)) as u64);
                            assert(r < d);
                        }
                        None => {}
                    }
                };
            }
            return true;
        }
    }
    false
}

/// `XorMaskSub`: `Ule(x, Const(m))` with `m = 2^k - 1 < u64::MAX` ==> `Xor(W64, x, Const(m)) == Sub(W64, Const(m), x)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
fn check_xor_mask_sub_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    i1: u16,
    ux: u16,
    um: u16,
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
        steps@[i1 as int].out == (Constraint::Ule { a: ux, b: um }),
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
        SymNode::Const(m),
        SymNode::AluVal { bin_op: AluOp::Xor, w: Width::W64, a: xa, b: xb, cf_in: AbsFlagPub::Const(false) },
        SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: sa, b: sb, cf_in: AbsFlagPub::Const(false) },
    ) = (nodes[um as usize], nodes[lhs as usize], nodes[rhs as usize]) {
        let mask_ok = m != u64::MAX && (m & m.wrapping_add(1u64)) == 0u64;
        let xor_matches = (xa == ux && xb == um) || (xa == um && xb == ux);
        if mask_ok && xor_matches && sa == um && sb == ux {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[i1 as int].out, env));
                    lemma_eval_const_node(nodes@, um as nat, m, env);
                    lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Xor, Width::W64, xa, xb, false, env);
                    lemma_eval_alu_val_node(nodes@, num_vars as int, rhs as nat, AluOp::Sub, Width::W64, sa, sb, false, env);
                    let vx = spec_eval_node(nodes@, ux as nat, env);
                    lemma_alu_w64_val_props(vx, m);
                    lemma_alu_w64_val_props(m, vx);
                    assert(((vx ^ m) == sub(m, vx)) && ((m ^ vx) == sub(m, vx))) by (bit_vector)
                        requires
                            m != 0xffff_ffff_ffff_ffffu64,
                            (m & add(m, 1u64)) == 0u64,
                            vx <= m;
                };
            }
            return true;
        }
    }
    false
}

fn check_rule_bitwise_shift_mul(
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
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if let Some(i) = p1 { if (i as usize) >= step_idx { return false; } }
    if let Some(i) = p2 { if (i as usize) >= step_idx { return false; } }
    if p1.is_none() && p2.is_none() {
        check_rule_bitwise_no_premise(nodes, num_vars, steps, step_idx, out)
            || check_rule_div_quot_no_premise(nodes, num_vars, steps, step_idx, out)
    } else {
        check_rule_bitwise_with_premises(nodes, num_vars, steps, step_idx, out, p1, p2)
            || check_rule_div_quot_with_premises(nodes, num_vars, steps, step_idx, out, p1, p2)
    }
}

/// `MulDistribConst`: `MulLo(s, W64, y, Const(k)) == AddrVal(Some(MulLo(s2, W64, x, Const(k))), None, _, dq * k, MAX)`
/// where `y == x + dq` (`AddrVal(Some(x), None, _, dq, MAX)`) or `y == x - c` (`Sub(W64, x, Const(c))`, `dq == -c`).
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_mul_distrib_const_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    lhs: u16,
    rhs: u16,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_constraint_wf(out, nodes@.len() as int),
        out == (Constraint::Eq { a: lhs, b: rhs }),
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
        SymNode::MulLo { signed: s1, w: Width::W64, a: y, b: k1 },
        SymNode::AddrVal { base: Some(m2), index: None, scale: rsc, disp: rd, mask: u64::MAX },
    ) = (nodes[lhs as usize], nodes[rhs as usize]) {
        proof {
            assert(spec_node_wf(nodes@[y as int], y as int, num_vars as int));
            assert(spec_node_wf(nodes@[m2 as int], m2 as int, num_vars as int));
        }
        if let (SymNode::Const(k), SymNode::MulLo { signed: s2, w: Width::W64, a: x2, b: k2 }) =
            (nodes[k1 as usize], nodes[m2 as usize])
        {
            if is_const_node_exec(nodes, k2, k) {
                match nodes[y as usize] {
                    SymNode::AddrVal { base: Some(yb), index: None, scale: ysc, disp: dq, mask: u64::MAX } => {
                        if yb == x2 && rd == dq.wrapping_mul(k) {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    lemma_eval_mul_lo_node(nodes@, num_vars as int, lhs as nat, s1, Width::W64, y, k1, env);
                                    lemma_eval_const_node(nodes@, k1 as nat, k, env);
                                    lemma_eval_mul_lo_node(nodes@, num_vars as int, m2 as nat, s2, Width::W64, x2, k2, env);
                                    lemma_eval_const_node(nodes@, k2 as nat, k, env);
                                    lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, Some(m2), None, rsc, rd, u64::MAX, env);
                                    lemma_eval_addr_val_node(nodes@, num_vars as int, y as nat, Some(x2), None, ysc, dq, u64::MAX, env);
                                    let vx = spec_eval_node(nodes@, x2 as nat, env);
                                    lemma_bv_ring_basic(vx, 0u64, dq);
                                    let vy = vx.wrapping_add(dq);
                                    lemma_bv_ring_basic(vy, 0u64, 0u64);
                                    lemma_bv_ring_basic(vx, dq, k);
                                    lemma_mul128_w64_lo(s1, vy, k);
                                    lemma_mul128_w64_lo(s2, vx, k);
                                    let mk = vx.wrapping_mul(k);
                                    lemma_bv_ring_basic(mk, 0u64, rd);
                                    lemma_bv_ring_basic(mk.wrapping_add(rd), 0u64, 0u64);
                                };
                            }
                            return true;
                        }
                    }
                    SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: ya, b: cn, cf_in: AbsFlagPub::Const(false) } => {
                        if let SymNode::Const(c) = nodes[cn as usize] {
                            let ck = c.wrapping_mul(k);
                            if ya == x2 && rd == 0u64.wrapping_sub(ck) {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        lemma_eval_mul_lo_node(nodes@, num_vars as int, lhs as nat, s1, Width::W64, y, k1, env);
                                        lemma_eval_const_node(nodes@, k1 as nat, k, env);
                                        lemma_eval_mul_lo_node(nodes@, num_vars as int, m2 as nat, s2, Width::W64, x2, k2, env);
                                        lemma_eval_const_node(nodes@, k2 as nat, k, env);
                                        lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, Some(m2), None, rsc, rd, u64::MAX, env);
                                        lemma_eval_alu_val_node(nodes@, num_vars as int, y as nat, AluOp::Sub, Width::W64, x2, cn, false, env);
                                        lemma_eval_const_node(nodes@, cn as nat, c, env);
                                        let vx = spec_eval_node(nodes@, x2 as nat, env);
                                        lemma_alu_w64_val_props(vx, c);
                                        let vy = vx.wrapping_sub(c);
                                        lemma_bv_ring_basic(vx, c, k);
                                        lemma_mul128_w64_lo(s1, vy, k);
                                        lemma_mul128_w64_lo(s2, vx, k);
                                        let mk = vx.wrapping_mul(k);
                                        lemma_bv_ring_basic(mk, ck, 0u64);
                                        lemma_bv_ring_basic(mk, 0u64, rd);
                                        lemma_bv_ring_basic(mk.wrapping_add(rd), 0u64, 0u64);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

#[verifier::rlimit(20)]
fn check_addr_scale_comb_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    lhs: u16,
    rhs: u16,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_constraint_wf(out, nodes@.len() as int),
        out == (Constraint::Eq { a: lhs, b: rhs }),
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
    if let SymNode::AddrVal { base: None, index: Some(ix), scale: s1, disp: d1, mask: u64::MAX } = nodes[lhs as usize] {
        proof { assert(spec_node_wf(nodes@[ix as int], ix as int, num_vars as int)); }
        // 1) Nested scale: `AddrVal(None, Some(AddrVal(None, Some(x), s2, 0, MAX)), s1, d1, MAX) == AddrVal(None, Some(x), s1*s2, d1, MAX)`
        if let (
            SymNode::AddrVal { base: None, index: Some(x), scale: s2, disp: 0, mask: u64::MAX },
            SymNode::AddrVal { base: None, index: Some(xr), scale: sr, disp: dr, mask: u64::MAX },
        ) = (nodes[ix as usize], nodes[rhs as usize]) {
            if x == xr && dr == d1 && (sr as u64) == (s1 as u64) * (s2 as u64) {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, None, Some(ix), s1, d1, u64::MAX, env);
                        lemma_eval_addr_val_node(nodes@, num_vars as int, ix as nat, None, Some(x), s2, 0u64, u64::MAX, env);
                        lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, None, Some(xr), sr, dr, u64::MAX, env);
                        let vx = spec_eval_node(nodes@, x as nat, env);
                        let c1 = s1 as u64;
                        let c2 = s2 as u64;
                        let cr = sr as u64;
                        let v1 = vx.wrapping_mul(c2);
                        let v2 = 0u64.wrapping_add(v1).wrapping_add(0u64) & u64::MAX;
                        let v3 = v2.wrapping_mul(c1);
                        let vr = vx.wrapping_mul(cr);
                        lemma_u64_mul_eq_wrapping(vx, c2);
                        lemma_u64_add_sub_eq_wrapping(0u64, v1);
                        lemma_u64_add_sub_eq_wrapping(0u64.wrapping_add(v1), 0u64);
                        lemma_u64_mul_eq_wrapping(v2, c1);
                        lemma_u64_mul_eq_wrapping(vx, cr);
                        assert(v3 == vr) by (bit_vector)
                            requires
                                c1 == 1u64 || c1 == 2u64 || c1 == 4u64 || c1 == 8u64,
                                c2 == 1u64 || c2 == 2u64 || c2 == 4u64 || c2 == 8u64,
                                cr == mul(c1, c2),
                                v1 == mul(vx, c2),
                                v2 == (add(add(0u64, v1), 0u64) & 0xffff_ffff_ffff_ffffu64),
                                v3 == mul(v2, c1),
                                vr == mul(vx, cr);
                    };
                }
                return true;
            }
        }
        // 2) Scale over Add: `AddrVal(None, Some(Add(a, b)), s1, d1, MAX) == Add(AddrVal(None, Some(a), s1, 0, MAX), AddrVal(None, Some(b), s1, d1, MAX))`
        //    or `== AddrVal(Some(AddrVal(None, Some(a), s1, 0, MAX)), Some(b), s1, d1, MAX)`.
        if let SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } = nodes[ix as usize] {
            let match_kind: u8 = match nodes[rhs as usize] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: ra, b: rb, cf_in: AbsFlagPub::Const(false) } => {
                    if let (
                        SymNode::AddrVal { base: None, index: Some(ixa), scale: sa, disp: 0, mask: u64::MAX },
                        SymNode::AddrVal { base: None, index: Some(ixb), scale: sb, disp: db, mask: u64::MAX },
                    ) = (nodes[ra as usize], nodes[rb as usize]) {
                        if ixa == a && ixb == b && sa == s1 && sb == s1 && db == d1 { 1u8 } else { 0u8 }
                    } else {
                        0u8
                    }
                }
                SymNode::AddrVal { base: Some(ra), index: Some(ixb), scale: sb, disp: db, mask: u64::MAX } => {
                    if let SymNode::AddrVal { base: None, index: Some(ixa), scale: sa, disp: 0, mask: u64::MAX } = nodes[ra as usize] {
                        if ixa == a && ixb == b && sa == s1 && sb == s1 && db == d1 { 2u8 } else { 0u8 }
                    } else {
                        0u8
                    }
                }
                _ => 0u8,
            };
            if match_kind != 0u8 {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, None, Some(ix), s1, d1, u64::MAX, env);
                        lemma_eval_alu_val_node(nodes@, num_vars as int, ix as nat, AluOp::Add, Width::W64, a, b, false, env);
                        let va = spec_eval_node(nodes@, a as nat, env);
                        let vb = spec_eval_node(nodes@, b as nat, env);
                        let cs = s1 as u64;
                        lemma_alu_w64_val_props(va, vb);
                        lemma_bv_ring_basic(va, vb, cs);
                        let vsum = va.wrapping_add(vb);
                        let vprod = vsum.wrapping_mul(cs);
                        let pa = va.wrapping_mul(cs);
                        let pb = vb.wrapping_mul(cs);
                        lemma_bv_ring_basic(0u64, vprod, d1);
                        lemma_bv_ring_basic(0u64, pa, 0u64);
                        lemma_bv_ring_basic(0u64, pb, d1);
                        lemma_bv_ring_basic(pa, pb, d1);
                        lemma_bv_ring_basic(pa, 0u64, 0u64);
                        lemma_bv_ring_basic(pb.wrapping_add(d1), 0u64, 0u64);
                        lemma_bv_ring_basic(vprod.wrapping_add(d1), 0u64, 0u64);
                        if match_kind == 1u8 {
                            if let SymNode::AluVal { a: ra, b: rb, .. } = nodes@[rhs as int] {
                                lemma_eval_alu_val_node(nodes@, num_vars as int, rhs as nat, AluOp::Add, Width::W64, ra, rb, false, env);
                                lemma_eval_addr_val_node(nodes@, num_vars as int, ra as nat, None, Some(a), s1, 0u64, u64::MAX, env);
                                lemma_eval_addr_val_node(nodes@, num_vars as int, rb as nat, None, Some(b), s1, d1, u64::MAX, env);
                                lemma_alu_w64_val_props(pa, pb.wrapping_add(d1));
                            }
                        } else {
                            if let SymNode::AddrVal { base: Some(ra), .. } = nodes@[rhs as int] {
                                lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, Some(ra), Some(b), s1, d1, u64::MAX, env);
                                lemma_eval_addr_val_node(nodes@, num_vars as int, ra as nat, None, Some(a), s1, 0u64, u64::MAX, env);
                            }
                        }
                    };
                }
                return true;
            }
        }
    }
    false
}

#[verifier::rlimit(80)]
fn check_rule_ring_addr_id(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    _aux_node: Option<u16>,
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
    let (lhs, rhs) = match out {
        Constraint::Eq { a, b } => (a, b),
        _ => return false,
    };
    proof {
        assert(spec_node_wf(nodes@[lhs as int], lhs as int, num_vars as int));
        assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int));
    }

    if check_mul_distrib_const_exec(nodes, num_vars, steps, step_idx, out, lhs, rhs) {
        return true;
    }
    if check_addr_scale_comb_exec(nodes, num_vars, steps, step_idx, out, lhs, rhs) {
        return true;
    }

    // 1) Check `AddrVal` flattenings first:
    if let SymNode::AddrVal { base, index, scale, disp, mask: u64::MAX } = nodes[lhs as usize] {
        // `AddrVal(None, None, _, d, MAX) == Const(d)`
        if base.is_none() && index.is_none() {
            if let SymNode::Const(cr) = nodes[rhs as usize] {
                if cr == disp {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, base, index, scale, disp, u64::MAX, env);
                            lemma_eval_const_node(nodes@, rhs as nat, cr, env);
                            lemma_bv_ring_basic(0u64, disp, 0u64);
                            lemma_bv_ring_basic(disp, 0u64, 0u64);
                        };
                    }
                    return true;
                }
            }
        }
        // `AddrVal(Some(b), None, _, 0, MAX) == b`
        if let (Some(bn), None, 0) = (base, index, disp) {
            if bn == rhs {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, base, index, scale, disp, u64::MAX, env);
                        lemma_bv_ring_basic(spec_eval_node(nodes@, bn as nat, env), 0u64, 0u64);
                    };
                }
                return true;
            }
        }
        // Nested `AddrVal`: `AddrVal(Some(n1), None, _, d2, MAX)` where `n1 = AddrVal(b0, ix0, sc0, d1, MAX)`
        // equals `AddrVal(b0, ix0, sc0, d1.wrapping_add(d2), MAX)`!
        if let (Some(n1), None) = (base, index) {
            proof { assert(spec_node_wf(nodes@[n1 as int], n1 as int, num_vars as int)); }
            if let (
                SymNode::AddrVal { base: b0, index: ix0, scale: sc0, disp: d1, mask: u64::MAX },
                SymNode::AddrVal { base: br, index: ixr, scale: scr, disp: dr, mask: u64::MAX },
            ) = (nodes[n1 as usize], nodes[rhs as usize]) {
                if opt_u16_eq_exec(b0, br)
                    && opt_u16_eq_exec(ix0, ixr)
                    && (ix0.is_none() || sc0 == scr)
                    && dr == d1.wrapping_add(disp)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, base, index, scale, disp, u64::MAX, env);
                            lemma_eval_addr_val_node(nodes@, num_vars as int, n1 as nat, b0, ix0, sc0, d1, u64::MAX, env);
                            lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, br, ixr, scr, dr, u64::MAX, env);
                            let bv = match b0 { None => 0u64, Some(b) => spec_eval_node(nodes@, b as nat, env) };
                            let iv = match ix0 { None => 0u64, Some(ix) => spec_eval_node(nodes@, ix as nat, env).wrapping_mul(sc0 as u64) };
                            lemma_bv_ring_basic(bv.wrapping_add(iv).wrapping_add(d1), 0u64, 0u64);
                            lemma_bv_ring_basic(bv.wrapping_add(iv), d1, disp);
                            lemma_bv_ring_basic(bv.wrapping_add(iv).wrapping_add(dr), 0u64, 0u64);
                        };
                    }
                    return true;
                }
            }
        }
        // Scaled index step: `AddrVal(b0, Some(ix2), sc, d, MAX)` where `ix2 = AddrVal(Some(ix1), None, _, c, MAX)`
        // equals `AddrVal(b0, Some(ix1), sc, d.wrapping_add(c.wrapping_mul(sc as u64)), MAX)`!
        if let Some(ix2) = index {
            proof { assert(spec_node_wf(nodes@[ix2 as int], ix2 as int, num_vars as int)); }
            if let (
                SymNode::AddrVal { base: Some(ix1), index: None, scale: sc2, disp: c, mask: u64::MAX },
                SymNode::AddrVal { base: br, index: Some(ixr), scale: scr, disp: dr, mask: u64::MAX },
            ) = (nodes[ix2 as usize], nodes[rhs as usize]) {
                if opt_u16_eq_exec(base, br)
                    && ix1 == ixr
                    && scale == scr
                    && dr == disp.wrapping_add(c.wrapping_mul(scale as u64))
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, base, index, scale, disp, u64::MAX, env);
                            lemma_eval_addr_val_node(nodes@, num_vars as int, ix2 as nat, Some(ix1), None, sc2, c, u64::MAX, env);
                            lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, br, Some(ixr), scr, dr, u64::MAX, env);
                            let bv = match base { None => 0u64, Some(b) => spec_eval_node(nodes@, b as nat, env) };
                            let vix = spec_eval_node(nodes@, ix1 as nat, env);
                            let sc64 = scale as u64;
                            lemma_bv_ring_basic(vix, 0u64, 0u64);
                            lemma_bv_ring_basic(vix.wrapping_add(c), 0u64, 0u64);
                            lemma_bv_ring_basic(vix, c, sc64);
                            let p1v = vix.wrapping_mul(sc64);
                            let p2v = c.wrapping_mul(sc64);
                            lemma_bv_ring_basic(bv, p1v, p2v);
                            lemma_bv_ring_basic(bv.wrapping_add(p1v), p2v, disp);
                            lemma_bv_ring_basic(p2v, disp, 0u64);
                            lemma_bv_ring_basic(bv.wrapping_add(p1v).wrapping_add(dr), 0u64, 0u64);
                            lemma_bv_ring_basic(bv.wrapping_add(p1v.wrapping_add(p2v)).wrapping_add(disp), 0u64, 0u64);
                        };
                    }
                    return true;
                }
            }
            // Constant index folding: `AddrVal(b0, Some(Const(c)), sc, d, MAX) == AddrVal(b0, None, _, d + c*sc, MAX)`
            if let (
                SymNode::Const(c),
                SymNode::AddrVal { base: br, index: None, scale: scr, disp: dr, mask: u64::MAX },
            ) = (nodes[ix2 as usize], nodes[rhs as usize]) {
                if opt_u16_eq_exec(base, br) && dr == disp.wrapping_add(c.wrapping_mul(scale as u64)) {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, base, index, scale, disp, u64::MAX, env);
                            lemma_eval_const_node(nodes@, ix2 as nat, c, env);
                            lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, br, None, scr, dr, u64::MAX, env);
                            let bv = match base { None => 0u64, Some(b) => spec_eval_node(nodes@, b as nat, env) };
                            let iv = c.wrapping_mul(scale as u64);
                            lemma_bv_ring_basic(bv, iv, disp);
                            lemma_bv_ring_basic(bv.wrapping_add(dr), 0u64, 0u64);
                            lemma_bv_ring_basic(bv.wrapping_add(iv).wrapping_add(disp), 0u64, 0u64);
                        };
                    }
                    return true;
                }
            }
            // `AddrVal(Some(b0), Some(ix2), sc, d, MAX) == b0 + AddrVal(None, Some(ix2), sc, d, MAX)`
            if let Some(b0) = base {
                proof { assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int)); }
                let off_opt: Option<u16> = match nodes[rhs as usize] {
                    SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: ra, b: rb, cf_in: AbsFlagPub::Const(false) } => {
                        if ra == b0 { Some(rb) } else if rb == b0 { Some(ra) } else { None }
                    }
                    SymNode::AddrVal { base: Some(ra), index: Some(rb), scale: 1, disp: 0, mask: u64::MAX } => {
                        if ra == b0 { Some(rb) } else if rb == b0 { Some(ra) } else { None }
                    }
                    _ => None,
                };
                if let Some(off) = off_opt {
                    if (off as usize) < (rhs as usize) && (b0 as usize) < (rhs as usize) {
                        if let SymNode::AddrVal { base: None, index: Some(oix), scale: osc, disp: od, mask: u64::MAX } = nodes[off as usize] {
                            if oix == ix2 && osc == scale && od == disp && is_add64_node_exec(nodes, rhs, b0, off) {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                    by {
                                        lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, base, index, scale, disp, u64::MAX, env);
                                        lemma_eval_addr_val_node(nodes@, num_vars as int, off as nat, None, Some(oix), osc, od, u64::MAX, env);
                                        let bv = spec_eval_node(nodes@, b0 as nat, env);
                                        let iv = spec_eval_node(nodes@, ix2 as nat, env).wrapping_mul(scale as u64);
                                        lemma_bv_ring_basic(bv, iv, disp);
                                        lemma_bv_ring_basic(0u64, iv, disp);
                                        lemma_bv_ring_basic(iv, 0u64, 0u64);
                                        lemma_bv_ring_basic(iv.wrapping_add(disp), 0u64, 0u64);
                                        lemma_bv_ring_basic(bv.wrapping_add(iv).wrapping_add(disp), 0u64, 0u64);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                }
            }
            // `AddrVal` <-> `MulLo` displaced bridge:
            // - `AddrVal(None, Some(ix2), sc, dq * sc, MAX) == MulLo(s, W64, AddrVal(Some(ix2), None, _, dq, MAX), Const(sc))`
            // - `AddrVal(None, Some(ix2), sc, dq * sc + r, MAX) == Add(W64, MulLo(..), Const(r))`
            if base.is_none() {
                proof { assert(spec_node_wf(nodes@[rhs as int], rhs as int, num_vars as int)); }
                let mr_opt: Option<(u16, Option<u16>, u64)> = match nodes[rhs as usize] {
                    SymNode::MulLo { .. } => Some((rhs, None, 0u64)),
                    SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: ra, b: rb, cf_in: AbsFlagPub::Const(false) } => {
                        match (nodes[ra as usize], nodes[rb as usize]) {
                            (SymNode::MulLo { .. }, SymNode::Const(r)) => Some((ra, Some(rb), r)),
                            (SymNode::Const(r), SymNode::MulLo { .. }) => Some((rb, Some(ra), r)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some((mul_n, r_opt, r)) = mr_opt {
                    proof { assert(spec_node_wf(nodes@[mul_n as int], mul_n as int, num_vars as int)); }
                    if let SymNode::MulLo { signed, w: Width::W64, a: mx, b: mk } = nodes[mul_n as usize] {
                        proof { assert(spec_node_wf(nodes@[mx as int], mx as int, num_vars as int)); }
                        if is_const_node_exec(nodes, mk, scale as u64) {
                            if let SymNode::AddrVal { base: Some(yb), index: None, scale: ysc, disp: dq, mask: u64::MAX } = nodes[mx as usize] {
                                let add_ok = match r_opt {
                                    None => true,
                                    Some(r_n) => (mul_n as usize) < (rhs as usize)
                                        && (r_n as usize) < (rhs as usize)
                                        && is_add64_node_exec(nodes, rhs, mul_n, r_n),
                                };
                                if yb == ix2 && add_ok && disp == dq.wrapping_mul(scale as u64).wrapping_add(r) {
                                    proof {
                                        assert forall|env: PubEnv|
                                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                        by {
                                            lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, None, index, scale, disp, u64::MAX, env);
                                            lemma_eval_mul_lo_node(nodes@, num_vars as int, mul_n as nat, signed, Width::W64, mx, mk, env);
                                            lemma_eval_const_node(nodes@, mk as nat, scale as u64, env);
                                            lemma_eval_addr_val_node(nodes@, num_vars as int, mx as nat, Some(yb), None, ysc, dq, u64::MAX, env);
                                            if let Some(r_n) = r_opt {
                                                lemma_eval_const_node(nodes@, r_n as nat, r, env);
                                            }
                                            let vix = spec_eval_node(nodes@, ix2 as nat, env);
                                            let sc64 = scale as u64;
                                            let vy = vix.wrapping_add(dq);
                                            lemma_bv_ring_basic(vix, 0u64, dq);
                                            lemma_bv_ring_basic(vy, 0u64, 0u64);
                                            lemma_mul128_w64_lo(signed, vy, sc64);
                                            lemma_bv_ring_basic(vix, dq, sc64);
                                            let iv = vix.wrapping_mul(sc64);
                                            let pq = dq.wrapping_mul(sc64);
                                            lemma_bv_ring_basic(iv, pq, r);
                                            lemma_bv_ring_basic(0u64, iv, disp);
                                            lemma_bv_ring_basic(iv.wrapping_add(disp), 0u64, 0u64);
                                            lemma_bv_ring_basic(iv.wrapping_add(pq), 0u64, 0u64);
                                        };
                                    }
                                    return true;
                                }
                            } else if mx == ix2 && disp == r {
                                if let Some(r_n) = r_opt {
                                    if (mul_n as usize) < (rhs as usize)
                                        && (r_n as usize) < (rhs as usize)
                                        && is_add64_node_exec(nodes, rhs, mul_n, r_n)
                                    {
                                        proof {
                                            assert forall|env: PubEnv|
                                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                            by {
                                                lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, None, index, scale, disp, u64::MAX, env);
                                                lemma_eval_mul_lo_node(nodes@, num_vars as int, mul_n as nat, signed, Width::W64, mx, mk, env);
                                                lemma_eval_const_node(nodes@, mk as nat, scale as u64, env);
                                                lemma_eval_const_node(nodes@, r_n as nat, r, env);
                                                let vix = spec_eval_node(nodes@, ix2 as nat, env);
                                                let sc64 = scale as u64;
                                                lemma_mul128_w64_lo(signed, vix, sc64);
                                                let iv = vix.wrapping_mul(sc64);
                                                lemma_bv_ring_basic(0u64, iv, disp);
                                                lemma_bv_ring_basic(iv.wrapping_add(disp), 0u64, 0u64);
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
            // `AddrVal` <-> `MulLo` bridge:
            // - `AddrVal(None, Some(ix2), sc, 0, MAX) == MulLo(s, W64, ix2, Const(sc))`
            // - `AddrVal(Some(b0), Some(ix2), sc, 0, MAX) == Add(W64, b0, MulLo(s, W64, ix2, Const(sc)))`
            if disp == 0 {
                match (base, nodes[rhs as usize]) {
                    (None, SymNode::MulLo { signed, w: Width::W64, a: mx, b: mk }) => {
                        let m_ok = (mx == ix2 && is_const_node_exec(nodes, mk, scale as u64))
                            || (mk == ix2 && is_const_node_exec(nodes, mx, scale as u64));
                        if m_ok {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, None, index, scale, 0u64, u64::MAX, env);
                                    lemma_eval_mul_lo_node(nodes@, num_vars as int, rhs as nat, signed, Width::W64, mx, mk, env);
                                    let vix = spec_eval_node(nodes@, ix2 as nat, env);
                                    let sc64 = scale as u64;
                                    if mx == ix2 {
                                        lemma_eval_const_node(nodes@, mk as nat, sc64, env);
                                    } else {
                                        lemma_eval_const_node(nodes@, mx as nat, sc64, env);
                                    }
                                    lemma_mul128_w64_lo(signed, vix, sc64);
                                    lemma_mul128_w64_lo(signed, sc64, vix);
                                    lemma_bv_add_scaled_self(vix, sc64);
                                    let pv = vix.wrapping_mul(sc64);
                                    lemma_bv_ring_basic(pv, 0u64, 0u64);
                                };
                            }
                            return true;
                        }
                    }
                    (Some(b0), SymNode::MulLo { signed, w: Width::W64, a: mx, b: mk }) => {
                        let k1 = (scale as u64).wrapping_add(1u64);
                        let m_ok = b0 == ix2
                            && ((mx == b0 && is_const_node_exec(nodes, mk, k1))
                                || (mk == b0 && is_const_node_exec(nodes, mx, k1)));
                        if m_ok {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, base, index, scale, 0u64, u64::MAX, env);
                                    lemma_eval_mul_lo_node(nodes@, num_vars as int, rhs as nat, signed, Width::W64, mx, mk, env);
                                    let vix = spec_eval_node(nodes@, ix2 as nat, env);
                                    let sc64 = scale as u64;
                                    if mx == b0 {
                                        lemma_eval_const_node(nodes@, mk as nat, k1, env);
                                    } else {
                                        lemma_eval_const_node(nodes@, mx as nat, k1, env);
                                    }
                                    lemma_mul128_w64_lo(signed, vix, k1);
                                    lemma_mul128_w64_lo(signed, k1, vix);
                                    lemma_bv_add_scaled_self(vix, sc64);
                                    lemma_bv_add_scaled_self(vix, k1);
                                    lemma_bv_ring_basic(vix.wrapping_mul(k1), 0u64, 0u64);
                                };
                            }
                            return true;
                        }
                    }
                    (Some(b0), SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: ab, b: am, cf_in: AbsFlagPub::Const(false) }) => {
                        if ab == b0 {
                            proof { assert(spec_node_wf(nodes@[am as int], am as int, num_vars as int)); }
                            if let SymNode::MulLo { signed, w: Width::W64, a: mx, b: mk } = nodes[am as usize] {
                                if mx == ix2 && is_const_node_exec(nodes, mk, scale as u64) {
                                    proof {
                                        assert forall|env: PubEnv|
                                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                        by {
                                            lemma_eval_addr_val_node(nodes@, num_vars as int, lhs as nat, base, index, scale, 0u64, u64::MAX, env);
                                            lemma_eval_alu_val_node(nodes@, num_vars as int, rhs as nat, AluOp::Add, Width::W64, ab, am, false, env);
                                            lemma_eval_mul_lo_node(nodes@, num_vars as int, am as nat, signed, Width::W64, mx, mk, env);
                                            let bv = spec_eval_node(nodes@, b0 as nat, env);
                                            let vix = spec_eval_node(nodes@, ix2 as nat, env);
                                            let _ = spec_eval_node(nodes@, mk as nat, env);
                                            let sc64 = scale as u64;
                                            lemma_mul128_w64_lo(signed, vix, sc64);
                                            let pv = vix.wrapping_mul(sc64);
                                            lemma_alu_w64_val_props(bv, pv);
                                            lemma_bv_ring_basic(bv.wrapping_add(pv), 0u64, 0u64);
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
    }

    // 2) Equivalence between two `Add` / `Sub` / `AddrVal` nodes (`a + b == rhs` or `a - b == rhs`)
    if let SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } = nodes[lhs as usize] {
        // `a + 0 == a` / `0 + b == b`
        if b == rhs && is_const_node_exec(nodes, a, 0) {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Add, Width::W64, a, b, false, env);
                    let _ = spec_eval_node(nodes@, a as nat, env);
                    let vb = spec_eval_node(nodes@, b as nat, env);
                    lemma_alu_w64_val_props(0u64, vb);
                    lemma_bv_ring_basic(vb, 0u64, 0u64);
                };
            }
            return true;
        }
        if a == rhs && is_const_node_exec(nodes, b, 0) {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Add, Width::W64, a, b, false, env);
                    let va = spec_eval_node(nodes@, a as nat, env);
                    let _ = spec_eval_node(nodes@, b as nat, env);
                    lemma_alu_w64_val_props(va, 0u64);
                    lemma_bv_ring_basic(va, 0u64, 0u64);
                };
            }
            return true;
        }
        // `(x - y) + y == x`
        proof { assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int)); }
        if (rhs as usize) < (a as usize) && (b as usize) < (a as usize) && is_sub64_node_exec(nodes, a, rhs, b) {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Add, Width::W64, a, b, false, env);
                    let vx = spec_eval_node(nodes@, rhs as nat, env);
                    let vy = spec_eval_node(nodes@, b as nat, env);
                    lemma_alu_w64_val_props(vx.wrapping_sub(vy), vy);
                    lemma_bv_ring_basic(vx, vy, 0u64);
                };
            }
            return true;
        }
        // `lhs` and `rhs` both represent `a + b`
        if (a as usize) < (rhs as usize) && (b as usize) < (rhs as usize) && is_add64_node_exec(nodes, rhs, a, b) {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Add, Width::W64, a, b, false, env);
                    lemma_alu_w64_val_props(spec_eval_node(nodes@, a as nat, env), spec_eval_node(nodes@, b as nat, env));
                };
            }
            return true;
        }
        // Associativity: `(x + y) + z == x + (y + z)`
        if let SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: x, b: yz, cf_in: AbsFlagPub::Const(false) } = nodes[rhs as usize] {
            proof { assert(spec_node_wf(nodes@[yz as int], yz as int, num_vars as int)); }
            if let SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: x1, b: y1, cf_in: AbsFlagPub::Const(false) } = nodes[a as usize] {
                if x1 == x && (y1 as usize) < (yz as usize) && (b as usize) < (yz as usize) && is_add64_node_exec(nodes, yz, y1, b) {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Add, Width::W64, a, b, false, env);
                            lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::Add, Width::W64, x1, y1, false, env);
                            lemma_eval_alu_val_node(nodes@, num_vars as int, rhs as nat, AluOp::Add, Width::W64, x, yz, false, env);
                            let vx = spec_eval_node(nodes@, x as nat, env);
                            let vy = spec_eval_node(nodes@, y1 as nat, env);
                            let vz = spec_eval_node(nodes@, b as nat, env);
                            lemma_alu_w64_val_props(vx, vy);
                            lemma_alu_w64_val_props(vx.wrapping_add(vy), vz);
                            lemma_alu_w64_val_props(vx, vy.wrapping_add(vz));
                            lemma_bv_ring_basic(vx, vy, vz);
                        };
                    }
                    return true;
                }
            }
        }
    }

    if let SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } = nodes[lhs as usize] {
        // `(x + y) - y == x` or `(y + x) - y == x`
        proof { assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int)); }
        if (rhs as usize) < (a as usize)
            && (b as usize) < (a as usize)
            && (is_add64_node_exec(nodes, a, rhs, b) || is_add64_node_exec(nodes, a, b, rhs))
        {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Sub, Width::W64, a, b, false, env);
                    let vx = spec_eval_node(nodes@, rhs as nat, env);
                    let vy = spec_eval_node(nodes@, b as nat, env);
                    lemma_alu_w64_val_props(vx.wrapping_add(vy), vy);
                    lemma_alu_w64_val_props(vy.wrapping_add(vx), vy);
                    lemma_bv_ring_basic(vx, vy, 0u64);
                };
            }
            return true;
        }
        // `lhs` and `rhs` both represent `a - b`
        if (a as usize) < (rhs as usize) && (b as usize) < (rhs as usize) && is_sub64_node_exec(nodes, rhs, a, b) {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Sub, Width::W64, a, b, false, env);
                    lemma_alu_w64_val_props(spec_eval_node(nodes@, a as nat, env), spec_eval_node(nodes@, b as nat, env));
                };
            }
            return true;
        }
        // `(x - y) - z == x - (y + z)`
        if let SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: x, b: yz, cf_in: AbsFlagPub::Const(false) } = nodes[rhs as usize] {
            if (x as usize) < (a as usize) && (yz as usize) < nodes.len() {
                if let SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: x1, b: y1, cf_in: AbsFlagPub::Const(false) } = nodes[a as usize] {
                    if x1 == x && (y1 as usize) < (yz as usize) && (b as usize) < (yz as usize) && is_add64_node_exec(nodes, yz, y1, b) {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Sub, Width::W64, a, b, false, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::Sub, Width::W64, x1, y1, false, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, rhs as nat, AluOp::Sub, Width::W64, x, yz, false, env);
                                let vx = spec_eval_node(nodes@, x as nat, env);
                                let vy = spec_eval_node(nodes@, y1 as nat, env);
                                let vz = spec_eval_node(nodes@, b as nat, env);
                                lemma_alu_w64_val_props(vx, vy);
                                lemma_alu_w64_val_props(vx.wrapping_sub(vy), vz);
                                lemma_alu_w64_val_props(vx, vy.wrapping_add(vz));
                                lemma_bv_ring_basic(vx, vy, vz);
                            };
                        }
                        return true;
                    }
                }
            }
        }
        // `(x + y) - z == x + (y - z)`
        if let SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: x, b: ymz, cf_in: AbsFlagPub::Const(false) } = nodes[rhs as usize] {
            if (x as usize) < (a as usize) && (ymz as usize) < nodes.len() {
                if let SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: x1, b: y1, cf_in: AbsFlagPub::Const(false) } = nodes[a as usize] {
                    if x1 == x && (y1 as usize) < (ymz as usize) && (b as usize) < (ymz as usize) && is_sub64_node_exec(nodes, ymz, y1, b) {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Sub, Width::W64, a, b, false, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::Add, Width::W64, x1, y1, false, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, rhs as nat, AluOp::Add, Width::W64, x, ymz, false, env);
                                let vx = spec_eval_node(nodes@, x as nat, env);
                                let vy = spec_eval_node(nodes@, y1 as nat, env);
                                let vz = spec_eval_node(nodes@, b as nat, env);
                                lemma_alu_w64_val_props(vx, vy);
                                lemma_alu_w64_val_props(vx.wrapping_add(vy), vz);
                                lemma_alu_w64_val_props(vx, vy.wrapping_sub(vz));
                                assert(vx.wrapping_add(vy).wrapping_sub(vz) == vx.wrapping_add(vy.wrapping_sub(vz))) by (bit_vector);
                            };
                        }
                        return true;
                    }
                }
            }
        }
    }
    check_rule_ring_lsr_sub(nodes, num_vars, steps, step_idx, out, lhs, rhs, _aux_node)
}

#[verifier::rlimit(25)]
fn check_rule_ring_lsr_sub(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    lhs: u16,
    rhs: u16,
    aux_node: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        out == (Constraint::Eq { a: lhs, b: rhs }),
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
    // 1) `UnaryVal(Neg, W64, Const(0)) == Const(0)`
    if let SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: z1 } = nodes[lhs as usize] {
        if is_const_node_exec(nodes, z1, 0) && is_const_node_exec(nodes, rhs, 0) {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    lemma_eval_unary_val_node(nodes@, num_vars as int, lhs as nat, UnaryOp::Neg, Width::W64, z1, env);
                    let _ = spec_eval_node(nodes@, z1 as nat, env);
                    let _ = spec_eval_node(nodes@, rhs as nat, env);
                    lemma_alu_w64_val_props(0u64, 0u64);
                    lemma_bv_lsr_neg_props(0u64, 0u64);
                };
            }
            return true;
        }
    }
    // 2) `UnaryVal(Dec, W64, UnaryVal(Neg, W64, k)) == UnaryVal(Neg, W64, k + 1)` (with `aux_node = Some(Const(1))`)
    if let (
        SymNode::UnaryVal { un_op: UnaryOp::Not, w: Width::W64, a: x },
        SymNode::AddrVal { base: Some(neg_x), index: None, scale: sc, disp: u64::MAX, mask: u64::MAX },
    ) = (nodes[lhs as usize], nodes[rhs as usize]) {
        proof { assert(spec_node_wf(nodes@[neg_x as int], neg_x as int, num_vars as int)); }
        if let SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: x2 } = nodes[neg_x as usize] {
            if x == x2 {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        lemma_eval_unary_val_node(nodes@, num_vars as int, lhs as nat, UnaryOp::Not, Width::W64, x, env);
                        lemma_eval_unary_val_node(nodes@, num_vars as int, neg_x as nat, UnaryOp::Neg, Width::W64, x, env);
                        lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, Some(neg_x), None, sc, u64::MAX, u64::MAX, env);
                        let vx = spec_eval_node(nodes@, x as nat, env);
                        lemma_alu_w64_val_props(vx, 0u64);
                        assert((!vx) == (0u64.wrapping_sub(vx).wrapping_add(u64::MAX) & u64::MAX)) by (bit_vector);
                    };
                }
                return true;
            }
        }
    }
    if let (
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: aa, b: ab, cf_in: AbsFlagPub::Const(false) },
        SymNode::AddrVal { base: Some(sub_n), index: None, scale: sc, disp: u64::MAX, mask: u64::MAX },
    ) = (nodes[lhs as usize], nodes[rhs as usize]) {
        proof { assert(spec_node_wf(nodes@[sub_n as int], sub_n as int, num_vars as int)); }
        if let SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: sx, b: sy, cf_in: AbsFlagPub::Const(false) } = nodes[sub_n as usize] {
            let mut order: u8 = 0;
            if ab == sx {
                proof { assert(spec_node_wf(nodes@[aa as int], aa as int, num_vars as int)); }
                if let SymNode::UnaryVal { un_op: UnaryOp::Not, w: Width::W64, a: ny } = nodes[aa as usize] {
                    if ny == sy {
                        order = 1;
                    }
                }
            }
            if order == 0 && aa == sx {
                proof { assert(spec_node_wf(nodes@[ab as int], ab as int, num_vars as int)); }
                if let SymNode::UnaryVal { un_op: UnaryOp::Not, w: Width::W64, a: ny } = nodes[ab as usize] {
                    if ny == sy {
                        order = 2;
                    }
                }
            }
            if order != 0 {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Add, Width::W64, aa, ab, false, env);
                        lemma_eval_alu_val_node(nodes@, num_vars as int, sub_n as nat, AluOp::Sub, Width::W64, sx, sy, false, env);
                        lemma_eval_addr_val_node(nodes@, num_vars as int, rhs as nat, Some(sub_n), None, sc, u64::MAX, u64::MAX, env);
                        let vx = spec_eval_node(nodes@, sx as nat, env);
                        let vy = spec_eval_node(nodes@, sy as nat, env);
                        if order == 1 {
                            lemma_eval_unary_val_node(nodes@, num_vars as int, aa as nat, UnaryOp::Not, Width::W64, sy, env);
                            lemma_alu_w64_val_props(vy, 0u64);
                            lemma_alu_w64_val_props(!vy, vx);
                            lemma_alu_w64_val_props(vx, vy);
                            assert(((!vy).wrapping_add(vx)) == (vx.wrapping_sub(vy).wrapping_add(u64::MAX) & u64::MAX)) by (bit_vector);
                        } else {
                            lemma_eval_unary_val_node(nodes@, num_vars as int, ab as nat, UnaryOp::Not, Width::W64, sy, env);
                            lemma_alu_w64_val_props(vy, 0u64);
                            lemma_alu_w64_val_props(vx, !vy);
                            lemma_alu_w64_val_props(vx, vy);
                            assert((vx.wrapping_add(!vy)) == (vx.wrapping_sub(vy).wrapping_add(u64::MAX) & u64::MAX)) by (bit_vector);
                        }
                    };
                }
                return true;
            }
        }
    }
    if let (
        SymNode::UnaryVal { un_op: UnaryOp::Dec, w: Width::W64, a: neg_k },
        SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: kp1 },
        Some(one_n),
    ) = (nodes[lhs as usize], nodes[rhs as usize], aux_node) {
        if (one_n as usize) < (kp1 as usize) && is_const_node_exec(nodes, one_n, 1) {
            proof { assert(spec_node_wf(nodes@[neg_k as int], neg_k as int, num_vars as int)); }
            if let SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: k } = nodes[neg_k as usize] {
                if (k as usize) < (kp1 as usize) && is_add64_node_exec(nodes, kp1, k, one_n) {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_unary_val_node(nodes@, num_vars as int, lhs as nat, UnaryOp::Dec, Width::W64, neg_k, env);
                            lemma_eval_unary_val_node(nodes@, num_vars as int, neg_k as nat, UnaryOp::Neg, Width::W64, k, env);
                            lemma_eval_unary_val_node(nodes@, num_vars as int, rhs as nat, UnaryOp::Neg, Width::W64, kp1, env);
                            let vk = spec_eval_node(nodes@, k as nat, env);
                            let _ = spec_eval_node(nodes@, one_n as nat, env);
                            lemma_alu_w64_val_props(vk, 0u64);
                            lemma_alu_w64_val_props(0u64.wrapping_sub(vk), 0u64);
                            lemma_alu_w64_val_props(vk.wrapping_add(1u64), 0u64);
                            lemma_bv_lsr_neg_props(vk, 0u64);
                        };
                    }
                    return true;
                }
            }
        }
    }
    // 3) `x - y == -(y - x)` / `x + (-y) == -(y - x)` (with `aux_node = Some(x)`, `rhs = Neg(ymx)`)
    if let (
        SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: ymx },
        Some(x_n),
    ) = (nodes[rhs as usize], aux_node) {
        if (x_n as usize) < nodes.len() {
            proof { assert(spec_node_wf(nodes@[ymx as int], ymx as int, num_vars as int)); }
            let y_opt: Option<u16> = match nodes[ymx as usize] {
                SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: y_c, b: x_c, cf_in: AbsFlagPub::Const(false) } =>
                    if x_c == x_n { Some(y_c) } else { None },
                _ => None,
            };
            if let Some(y_n) = y_opt {
                if is_diff_or_neg_add_exec(nodes, num_vars, lhs, x_n, y_n)
                    && is_diff_or_neg_add_exec(nodes, num_vars, ymx, y_n, x_n)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            lemma_eval_unary_val_node(nodes@, num_vars as int, rhs as nat, UnaryOp::Neg, Width::W64, ymx, env);
                            let vx = spec_eval_node(nodes@, x_n as nat, env);
                            let vy = spec_eval_node(nodes@, y_n as nat, env);
                            lemma_alu_w64_val_props(vy.wrapping_sub(vx), 0u64);
                            lemma_bv_lsr_neg_props(vx, vy);
                        };
                    }
                    return true;
                }
            }
        }
    }
    // 4) Generalized `(x - y) - z == x - (y + z)` where `lhs` uses `is_sub64_node_exec(lhs, a, z)` (e.g. `addq $-0x10, %r8`)
    // and `aux_node = Some(z)`.
    if let (
        SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: x, b: yz, cf_in: AbsFlagPub::Const(false) },
        Some(z),
    ) = (nodes[rhs as usize], aux_node) {
        let a_opt: Option<u16> = match nodes[lhs as usize] {
            SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, .. } => Some(a),
            SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a, .. } => Some(a),
            SymNode::AddrVal { base: Some(a), index: None, .. } => Some(a),
            SymNode::UnaryVal { un_op: UnaryOp::Dec, w: Width::W64, a } => Some(a),
            _ => None,
        };
        if let Some(a) = a_opt {
            if (a as usize) < (lhs as usize)
                && (z as usize) < (lhs as usize)
                && (z as usize) < (yz as usize)
                && is_sub64_node_exec(nodes, lhs, a, z)
            {
                proof { assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int)); }
                if let SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: x1, b: y1, cf_in: AbsFlagPub::Const(false) } = nodes[a as usize] {
                    if x1 == x && (y1 as usize) < (yz as usize) && is_add64_node_exec(nodes, yz, y1, z) {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                lemma_eval_alu_val_node(nodes@, num_vars as int, a as nat, AluOp::Sub, Width::W64, x1, y1, false, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, rhs as nat, AluOp::Sub, Width::W64, x, yz, false, env);
                                let vx = spec_eval_node(nodes@, x as nat, env);
                                let vy = spec_eval_node(nodes@, y1 as nat, env);
                                let vz = spec_eval_node(nodes@, z as nat, env);
                                lemma_alu_w64_val_props(vx, vy);
                                lemma_alu_w64_val_props(vx, vy.wrapping_add(vz));
                                lemma_bv_ring_basic(vx, vy, vz);
                            };
                        }
                        return true;
                    }
                }
            }
        }
    }
    // 5) Generalized `(x + y) + z == x + (y + z)` when `lhs` / `a` / `rhs` use `is_add64_node_exec` (e.g. `AddrVal` `leaq (%rax,%rcx), %rdx`)
    let lhs_add_children: Option<(u16, u16)> = match nodes[lhs as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: u, b: v, cf_in: AbsFlagPub::Const(false) } => Some((u, v)),
        SymNode::AddrVal { base: Some(u), index: Some(v), scale: 1, disp: 0, mask: u64::MAX } => Some((u, v)),
        _ => None,
    };
    if let (Some((a, z)), Some(yz)) = (lhs_add_children, aux_node) {
        if (a as usize) < (lhs as usize) && (z as usize) < (lhs as usize) && (yz as usize) < (rhs as usize)
            && is_add64_node_exec(nodes, lhs, a, z)
        {
            proof { assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int)); }
            let a_children: Option<(u16, u16)> = match nodes[a as usize] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: x1, b: y1, cf_in: AbsFlagPub::Const(false) } => Some((x1, y1)),
                SymNode::AddrVal { base: Some(x1), index: Some(y1), scale: 1, disp: 0, mask: u64::MAX } => Some((x1, y1)),
                _ => None,
            };
            if let Some((x, y)) = a_children {
                if (x as usize) < (a as usize) && (y as usize) < (a as usize)
                    && (x as usize) < (rhs as usize)
                    && (y as usize) < (yz as usize) && (z as usize) < (yz as usize)
                    && is_add64_node_exec(nodes, a, x, y)
                    && is_add64_node_exec(nodes, yz, y, z)
                    && is_add64_node_exec(nodes, rhs, x, yz)
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            let vx = spec_eval_node(nodes@, x as nat, env);
                            let vy = spec_eval_node(nodes@, y as nat, env);
                            let vz = spec_eval_node(nodes@, z as nat, env);
                            lemma_bv_ring_basic(vx, vy, vz);
                        };
                    }
                    return true;
                }
            }
        }
    }
    // 6) `(x * ck) + ck == (x + 1) * ck` (with `aux_node = Some(Const(1))`)
    if let (
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: mul_x, b: k_add, cf_in: AbsFlagPub::Const(false) },
        SymNode::MulLo { signed: s2, w: Width::W64, a: xp1, b: k2 },
        Some(one_n),
    ) = (nodes[lhs as usize], nodes[rhs as usize], aux_node) {
        if (one_n as usize) < (xp1 as usize) && is_const_node_exec(nodes, one_n, 1) {
            proof { assert(spec_node_wf(nodes@[mul_x as int], mul_x as int, num_vars as int)); }
            if let SymNode::MulLo { signed: s1, w: Width::W64, a: x, b: k1 } = nodes[mul_x as usize] {
                if (x as usize) < (xp1 as usize) && is_add64_node_exec(nodes, xp1, x, one_n) {
                    if let (SymNode::Const(ck1), SymNode::Const(ck2), SymNode::Const(ck_add)) =
                        (nodes[k1 as usize], nodes[k2 as usize], nodes[k_add as usize])
                    {
                        if ck1 == ck2 && ck1 == ck_add {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    lemma_eval_alu_val_node(nodes@, num_vars as int, lhs as nat, AluOp::Add, Width::W64, mul_x, k_add, false, env);
                                    lemma_eval_mul_lo_node(nodes@, num_vars as int, mul_x as nat, s1, Width::W64, x, k1, env);
                                    lemma_eval_mul_lo_node(nodes@, num_vars as int, rhs as nat, s2, Width::W64, xp1, k2, env);
                                    lemma_eval_const_node(nodes@, k1 as nat, ck1, env);
                                    lemma_eval_const_node(nodes@, k2 as nat, ck2, env);
                                    lemma_eval_const_node(nodes@, k_add as nat, ck_add, env);
                                    let vx = spec_eval_node(nodes@, x as nat, env);
                                    let _ = spec_eval_node(nodes@, one_n as nat, env);
                                    lemma_mul128_w64_lo(s1, vx, ck1);
                                    lemma_mul128_w64_lo(s2, vx.wrapping_add(1u64), ck1);
                                    lemma_alu_w64_val_props(vx.wrapping_mul(ck1), ck1);
                                    lemma_bv_ring_basic(ck1, 0u64, 0u64);
                                    lemma_bv_ring_basic(vx, 1u64, ck1);
                                };
                            }
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

/// Recognizes `(-y) + x`, `x + (-y)`, or `x - y` at `idx` (via `AluVal` or `AddrVal`).
fn is_diff_or_neg_add_exec(nodes: &[SymNode], num_vars: u16, idx: u16, x: u16, y: u16) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (idx as int) < nodes@.len(),
        (x as int) < nodes@.len(),
        (y as int) < nodes@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            #[trigger] spec_eval_node(nodes@, idx as nat, env)
                == spec_eval_node(nodes@, x as nat, env).wrapping_sub(spec_eval_node(nodes@, y as nat, env))),
{
    proof { assert(spec_node_wf(nodes@[idx as int], idx as int, num_vars as int)); }
    if (x as usize) < (idx as usize) && (y as usize) < (idx as usize) && is_sub64_node_exec(nodes, idx, x, y) {
        return true;
    }
    let add_pair: Option<(u16, u16)> = match nodes[idx as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => Some((a, b)),
        SymNode::AddrVal { base: Some(a), index: Some(b), scale: 1, disp: 0, mask: u64::MAX } => Some((a, b)),
        _ => None,
    };
    if let Some((a, b)) = add_pair {
        if (a as usize) < (idx as usize) && (b as usize) < (idx as usize) && is_add64_node_exec(nodes, idx, a, b) {
            let neg_cand = if b == x { Some(a) } else if a == x { Some(b) } else { None };
            if let Some(nc) = neg_cand {
                proof { assert(spec_node_wf(nodes@[nc as int], nc as int, num_vars as int)); }
                if let SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: ny } = nodes[nc as usize] {
                    if ny == y {
                        proof {
                            assert forall|env: PubEnv|
                                #[trigger] spec_eval_node(nodes@, idx as nat, env)
                                    == spec_eval_node(nodes@, x as nat, env).wrapping_sub(spec_eval_node(nodes@, y as nat, env))
                            by {
                                lemma_eval_unary_val_node(nodes@, num_vars as int, nc as nat, UnaryOp::Neg, Width::W64, ny, env);
                                let vx = spec_eval_node(nodes@, x as nat, env);
                                let vy = spec_eval_node(nodes@, y as nat, env);
                                lemma_alu_w64_val_props(vy, 0u64);
                                lemma_bv_ring_basic(0u64.wrapping_sub(vy), vx, 0u64);
                                lemma_bv_ring_basic(vx, 0u64.wrapping_sub(vy), 0u64);
                                lemma_bv_ring_basic(vx, vy, 0u64);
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

fn check_rule_sub_eq_add_iff(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    p_idx: u16,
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
    if (p_idx as usize) >= step_idx {
        return false;
    }
    proof {
        assert(spec_constraint_wf(steps@[p_idx as int].out, nodes@.len() as int));
    }
    let c_in = steps[p_idx as usize].out;
    // Direction 1: `(x - y == k) ==> (x == y + k)` or `(x - y != k) ==> (x != y + k)`
    // Direction 2: `(x == y + k) ==> (x - y == k)` or `(x != y + k) ==> (x - y != k)`
    let (in_a, in_b, out_a, out_b, is_eq) = match (c_in, out) {
        (Constraint::Eq { a: a1, b: b1 }, Constraint::Eq { a: a2, b: b2 }) => (a1, b1, a2, b2, true),
        (Constraint::Ne { a: a1, b: b1 }, Constraint::Ne { a: a2, b: b2 }) => (a1, b1, a2, b2, false),
        _ => return false,
    };

    // Negation bijection (`Eq/Ne(Neg(x), Neg(y)) <==> Eq/Ne(x, y)` in either direction):
    proof {
        assert(spec_node_wf(nodes@[in_a as int], in_a as int, num_vars as int));
        assert(spec_node_wf(nodes@[in_b as int], in_b as int, num_vars as int));
        assert(spec_node_wf(nodes@[out_a as int], out_a as int, num_vars as int));
        assert(spec_node_wf(nodes@[out_b as int], out_b as int, num_vars as int));
    }
    if let (
        SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: nx },
        SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: ny },
    ) = (nodes[in_a as usize], nodes[in_b as usize]) {
        if nx == out_a && ny == out_b {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[p_idx as int].out, env));
                    lemma_eval_unary_val_node(nodes@, num_vars as int, in_a as nat, UnaryOp::Neg, Width::W64, nx, env);
                    lemma_eval_unary_val_node(nodes@, num_vars as int, in_b as nat, UnaryOp::Neg, Width::W64, ny, env);
                    let vx = spec_eval_node(nodes@, nx as nat, env);
                    let vy = spec_eval_node(nodes@, ny as nat, env);
                    lemma_alu_w64_val_props(vx, 0u64);
                    lemma_alu_w64_val_props(vy, 0u64);
                    lemma_bv_lsr_neg_props(vx, vy);
                };
            }
            return true;
        }
    }
    if let (
        SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: nx },
        SymNode::UnaryVal { un_op: UnaryOp::Neg, w: Width::W64, a: ny },
    ) = (nodes[out_a as usize], nodes[out_b as usize]) {
        if nx == in_a && ny == in_b {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[p_idx as int].out, env));
                    lemma_eval_unary_val_node(nodes@, num_vars as int, out_a as nat, UnaryOp::Neg, Width::W64, nx, env);
                    lemma_eval_unary_val_node(nodes@, num_vars as int, out_b as nat, UnaryOp::Neg, Width::W64, ny, env);
                    let vx = spec_eval_node(nodes@, nx as nat, env);
                    let vy = spec_eval_node(nodes@, ny as nat, env);
                    lemma_alu_w64_val_props(vx, 0u64);
                    lemma_alu_w64_val_props(vy, 0u64);
                    lemma_bv_lsr_neg_props(vx, vy);
                };
            }
            return true;
        }
    }

    // AddRightCancel (`Eq/Ne(x + k, y + k) ==> Eq/Ne(x, y)`):
    if let (
        SymNode::AddrVal { base: Some(u1), index: None, scale: sc1, disp: d1, mask: u64::MAX },
        SymNode::AddrVal { base: Some(u2), index: None, scale: sc2, disp: d2, mask: u64::MAX },
    ) = (nodes[in_a as usize], nodes[in_b as usize]) {
        if u1 == out_a && u2 == out_b && d1 == d2 {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[p_idx as int].out, env));
                    lemma_eval_addr_val_node(nodes@, num_vars as int, in_a as nat, Some(u1), None, sc1, d1, u64::MAX, env);
                    lemma_eval_addr_val_node(nodes@, num_vars as int, in_b as nat, Some(u2), None, sc2, d2, u64::MAX, env);
                    let vx = spec_eval_node(nodes@, u1 as nat, env);
                    let vy = spec_eval_node(nodes@, u2 as nat, env);
                    lemma_bv_ring_basic(0u64, sc1 as u64, 0u64);
                    lemma_bv_ring_basic(0u64, sc2 as u64, 0u64);
                    lemma_bv_ring_basic(vx, 0u64, d1);
                    lemma_bv_ring_basic(vy, 0u64, d1);
                    lemma_bv_ring_basic(vx.wrapping_add(d1), 0u64, 0u64);
                    lemma_bv_ring_basic(vy.wrapping_add(d1), 0u64, 0u64);
                    lemma_bv_sub_eq_add_iff(vx, vy, d1);
                };
            }
            return true;
        }
    }
    let k_cancel_opt: Option<u16> = match nodes[in_a as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: u, b: v, .. } => {
            if u == out_a { Some(v) } else if v == out_a { Some(u) } else { None }
        }
        _ => None,
    };
    if let Some(k_c) = k_cancel_opt {
        if (out_a as usize) < (in_a as usize)
            && (k_c as usize) < (in_a as usize)
            && (out_b as usize) < (in_b as usize)
            && (k_c as usize) < (in_b as usize)
            && is_add64_node_exec(nodes, in_a, out_a, k_c)
            && is_add64_node_exec(nodes, in_b, out_b, k_c)
        {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[p_idx as int].out, env));
                    let vx = spec_eval_node(nodes@, out_a as nat, env);
                    let vy = spec_eval_node(nodes@, out_b as nat, env);
                    let vk = spec_eval_node(nodes@, k_c as nat, env);
                    lemma_bv_sub_eq_add_iff(vx, vy, vk);
                };
            }
            return true;
        }
    }

    // Try Direction 1: `in_a` is `out_a - y`, `in_b` is `k`, `out_b` is `y + k`
    let y_cand_opt: Option<u16> = match nodes[out_b as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: u, b: v, .. } => {
            if v == in_b { Some(u) } else if u == in_b { Some(v) } else { None }
        }
        SymNode::AddrVal { base: Some(u), index: None, disp, mask: u64::MAX, .. } => {
            if is_const_node_exec(nodes, in_b, disp) { Some(u) } else { None }
        }
        _ => None,
    };
    if let Some(y) = y_cand_opt {
        if (y as usize) < (out_b as usize)
            && (in_b as usize) < (out_b as usize)
            && is_add64_node_exec(nodes, out_b, y, in_b)
            && is_diff_or_neg_add_exec(nodes, num_vars, in_a, out_a, y)
        {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[p_idx as int].out, env));
                    let vx = spec_eval_node(nodes@, out_a as nat, env);
                    let vy = spec_eval_node(nodes@, y as nat, env);
                    let vk = spec_eval_node(nodes@, in_b as nat, env);
                    lemma_bv_sub_eq_add_iff(vx, vy, vk);
                    let _ = is_eq;
                };
            }
            return true;
        }
    }

    // Try Direction 2: `in_a` is `x`, `in_b` is `y + out_b`, `out_a` is `x - y`
    let y_cand2_opt: Option<u16> = match nodes[in_b as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: u, b: v, .. } => {
            if v == out_b { Some(u) } else if u == out_b { Some(v) } else { None }
        }
        SymNode::AddrVal { base: Some(u), index: None, disp, mask: u64::MAX, .. } => {
            if is_const_node_exec(nodes, out_b, disp) { Some(u) } else { None }
        }
        _ => None,
    };
    if let Some(y) = y_cand2_opt {
        if (y as usize) < (in_b as usize)
            && (out_b as usize) < (in_b as usize)
            && is_add64_node_exec(nodes, in_b, y, out_b)
            && is_diff_or_neg_add_exec(nodes, num_vars, out_a, in_a, y)
        {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                by {
                    assert(spec_eval_constraint(nodes@, steps@[p_idx as int].out, env));
                    let vx = spec_eval_node(nodes@, in_a as nat, env);
                    let vy = spec_eval_node(nodes@, y as nat, env);
                    let vk = spec_eval_node(nodes@, out_b as nat, env);
                    lemma_bv_sub_eq_add_iff(vx, vy, vk);
                };
            }
            return true;
        }
    }
    false
}

fn check_rule_disjoint(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    p1: u16,
    p2: Option<u16>,
    p3: Option<u16>,
    p4: Option<u16>,
    p5: Option<u16>,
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
    if let Some(i) = p4 { if (i as usize) >= step_idx { return false; } }
    if let Some(i) = p5 { if (i as usize) >= step_idx { return false; } }

    proof {
        assert(spec_constraint_wf(steps@[p1 as int].out, nodes@.len() as int));
    }
    let c1 = steps[p1 as usize].out;

    // 0) `DisjointImpliesSubGeLen`:
    // `p1 = Disjoint(dst, len, src, len)` and `p2 = RegionValid(src, len)`
    // implies `Ule(len, dst -_{W64} src)` (hence `memmove` overlap test `(dst - src) < len` is false!).
    if let Constraint::Ule { a: out_len, b: out_diff } = out {
        if let (Some(i2), None, None, None) = (p2, p3, p4, p5) {
            proof {
                assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int));
                assert(spec_node_wf(nodes@[out_diff as int], out_diff as int, num_vars as int));
            }
            if let (
                Constraint::Disjoint { b1: dst, l1: l1a, b2: src, l2: l2a },
                Constraint::RegionValid { base: r_src, len: r_len },
                SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a: d_a, b: s_b, cf_in: AbsFlagPub::Const(false) },
            ) = (c1, steps[i2 as usize].out, nodes[out_diff as usize]) {
                if l1a == out_len && l2a == out_len && r_src == src && r_len == out_len && d_a == dst && s_b == src {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                            lemma_eval_alu_val_node(nodes@, num_vars as int, out_diff as nat, AluOp::Sub, Width::W64, dst, src, false, env);
                            let vdst = spec_eval_node(nodes@, dst as nat, env);
                            let vsrc = spec_eval_node(nodes@, src as nat, env);
                            let vlen = spec_eval_node(nodes@, out_len as nat, env);
                            lemma_alu_w64_val_props(vdst, vsrc);
                            if vlen == 0u64 {
                            } else if (vsrc as int) + (vlen as int) <= (vdst as int) {
                                assert(vdst >= vsrc);
                                assert(vdst.wrapping_sub(vsrc) == ((vdst as int) - (vsrc as int)) as u64);
                            } else {
                                assert((vdst as int) + (vlen as int) <= (vsrc as int));
                                assert(vdst < vsrc);
                                assert(vdst.wrapping_sub(vsrc) == ((vdst as int) + 0x1_0000_0000_0000_0000 - (vsrc as int)) as u64);
                            }
                        };
                    }
                    return true;
                }
            }
        }
        return false;
    }

    let (b1, l1, b2, l2) = match out {
        Constraint::Disjoint { b1, l1, b2, l2 } => (b1, l1, b2, l2),
        _ => return false,
    };
    // 1) Symmetry or ZeroLen (`p2 == None`)
    if p2.is_none() && p3.is_none() && p4.is_none() && p5.is_none() {
        match c1 {
            Constraint::Disjoint { b1: u1, l1: v1, b2: u2, l2: v2 } => {
                if u1 == b2 && v1 == l2 && u2 == b1 && v2 == l1 {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                        };
                    }
                    return true;
                }
            }
            Constraint::Eq { a, b: z } => {
                if (a == l1 || a == l2) && is_const_node_exec(nodes, z, 0) {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                            let _ = spec_eval_node(nodes@, z as nat, env);
                        };
                    }
                    return true;
                }
            }
            _ => {}
        }
        return false;
    }

    // 2) `DisjointFromOrder`: `NoOverflowAdd(b1, l1) && Ule(b1_plus_l1, b2)`
    if let (Some(i2), None, None, None) = (p2, p3, p4, p5) {
        proof {
            assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int));
        }
        if let (
            Constraint::NoOverflowAdd { a: oa, b: ol },
            Constraint::Ule { a: end1, b: ob2 },
        ) = (c1, steps[i2 as usize].out) {
            if oa == b1 && ol == l1 && ob2 == b2
                && (b1 as usize) < (end1 as usize) && (l1 as usize) < (end1 as usize)
                && is_add64_node_exec(nodes, end1, b1, l1)
            {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[p1 as int].out, env));
                        assert(spec_eval_constraint(nodes@, steps@[i2 as int].out, env));
                        let vb1 = spec_eval_node(nodes@, b1 as nat, env);
                        let vl1 = spec_eval_node(nodes@, l1 as nat, env);
                        assert(vb1.wrapping_add(vl1) == (vb1 + vl1) as u64);
                    };
                }
                return true;
            }
        }
        return false;
    }

    // 3) `DisjointSubrange`:
    // `p1 = Disjoint(sup_b, sup_l, b2, l2)`
    // `p2 = RegionValid(sup_b, sup_l)`
    // `p3 = Eq(b1, sup_b_plus_off)`
    // `p4 = NoOverflowAdd(off, l1)`
    // `p5 = Ule(off_plus_l1, sup_l)`
    if let (Some(i2), Some(i3), Some(i4), Some(i5)) = (p2, p3, p4, p5) {
        proof {
            assert(spec_constraint_wf(steps@[i2 as int].out, nodes@.len() as int));
            assert(spec_constraint_wf(steps@[i3 as int].out, nodes@.len() as int));
            assert(spec_constraint_wf(steps@[i4 as int].out, nodes@.len() as int));
            assert(spec_constraint_wf(steps@[i5 as int].out, nodes@.len() as int));
        }
        let (sup_b, sup_l) = match c1 {
            Constraint::Disjoint { b1: sb, l1: sl, b2: ob2, l2: ol2 } => {
                if ob2 == b2 && ol2 == l2 { (sb, sl) } else { return false; }
            }
            _ => return false,
        };
        if !constraint_eq_exec(steps[i2 as usize].out, Constraint::RegionValid { base: sup_b, len: sup_l }) {
            return false;
        }
        let sup_plus_off = match steps[i3 as usize].out {
            Constraint::Eq { a, b } => if a == b1 { b } else { return false; },
            _ => return false,
        };
        let off = match steps[i4 as usize].out {
            Constraint::NoOverflowAdd { a, b } => if b == l1 { a } else { return false; },
            _ => return false,
        };
        let off_plus_l1 = match steps[i5 as usize].out {
            Constraint::Ule { a, b } => if b == sup_l { a } else { return false; },
            _ => return false,
        };
        if (sup_b as usize) < (sup_plus_off as usize) && (off as usize) < (sup_plus_off as usize)
            && (off as usize) < (off_plus_l1 as usize) && (l1 as usize) < (off_plus_l1 as usize)
            && is_add64_node_exec(nodes, sup_plus_off, sup_b, off)
            && is_add64_node_exec(nodes, off_plus_l1, off, l1)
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
                    assert(spec_eval_constraint(nodes@, steps@[i5 as int].out, env));
                    let vsb = spec_eval_node(nodes@, sup_b as nat, env);
                    let vsl = spec_eval_node(nodes@, sup_l as nat, env);
                    let voff = spec_eval_node(nodes@, off as nat, env);
                    let vl1 = spec_eval_node(nodes@, l1 as nat, env);
                    assert(voff.wrapping_add(vl1) == (voff + vl1) as u64);
                    if vl1 > 0 {
                        assert((vsb as int) + (voff as int) <= (vsb as int) + (vsl as int) - 1);
                        assert(vsb.wrapping_add(voff) == (vsb + voff) as u64);
                    }
                };
            }
            return true;
        }
    }
    false
}

/// Checks whether `n` is proved `<= width_mask(w)` (either trivially for `W64` / `Const(c <= mask)`,
/// or via `ule_idx: Some(idx)` proving `Ule(n, mask_node)`).
fn check_masked_unchanged_exec(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    step_idx: usize,
    n: u16,
    w: Width,
    ule_idx: Option<u16>,
) -> (ok: bool)
    requires
        (n as int) < nodes@.len(),
        step_idx <= steps@.len(),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> (#[trigger] spec_eval_node(nodes@, n as nat, env) & spec_width_mask(w))
                    == spec_eval_node(nodes@, n as nat, env)),
{
    let mask = width_mask(w);
    if matches!(w, Width::W64) {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                implies (#[trigger] spec_eval_node(nodes@, n as nat, env) & spec_width_mask(w))
                    == spec_eval_node(nodes@, n as nat, env)
            by {
                lemma_bv_ring_basic(spec_eval_node(nodes@, n as nat, env), 0u64, 0u64);
            };
        }
        return true;
    }
    proof {
        assert((mask < u64::MAX && (mask & add(mask, 1u64)) == 0u64) || mask == u64::MAX) by (bit_vector)
            requires
                mask == 0xffu64 || mask == 0xffffu64 || mask == 0xffff_ffffu64 || mask == u64::MAX;
    }
    if let SymNode::Const(c) = nodes[n as usize] {
        if c <= mask {
            proof {
                reveal(spec_eval_node);
                lemma_bv_width_mask_bound(c, mask);
            }
            return true;
        }
    }
    if let Some(uidx) = ule_idx {
        if (uidx as usize) < step_idx {
            if let Constraint::Ule { a, b } = steps[uidx as usize].out {
                if a == n && (b as usize) < nodes.len() {
                    if let SymNode::Const(cb) = nodes[b as usize] {
                        if cb <= mask {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies (#[trigger] spec_eval_node(nodes@, n as nat, env) & spec_width_mask(w))
                                        == spec_eval_node(nodes@, n as nat, env)
                                by {
                                    assert(spec_eval_constraint(nodes@, steps@[uidx as int].out, env));
                                    lemma_eval_const_node(nodes@, b as nat, cb, env);
                                    lemma_bv_width_mask_bound(spec_eval_node(nodes@, n as nat, env), mask);
                                };
                            }
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

/// Decodes a flag/condition node into `(effective_cc, source_flag_node)`:
/// - Direct `AluFlag(..., Cf)` -> `(0x2, flag_node)`
/// - Direct `AluFlag(..., Zf)` or `UnaryFlag(..., Zf)` -> `(0x4, flag_node)`
/// - `CondCode { cc, cf, zf, .. }` for `cc & 0xf` in `0x2..=0x7`:
///   checks that `cf`/`zf` come from the same underlying ALU instruction!
fn unpack_cond_flag_exec(
    nodes: &[SymNode],
    num_vars: u16,
    flag_node: u16,
    val: bool,
) -> (res: Option<(u8, u16, Option<u16>)>)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (flag_node as int) < nodes@.len(),
    ensures
        res.is_some() ==> {
            let (eff_cc, f_primary, f_secondary) = res.unwrap();
            (f_primary as int) < nodes@.len()
                && (match f_secondary { None => true, Some(s) => (s as int) < nodes@.len() })
                && (forall|env: PubEnv|
                    #[trigger] spec_eval_flag_node(nodes@, flag_node as nat, env) == val
                    <==> match eff_cc {
                        0x2u8 => spec_eval_flag_node(nodes@, f_primary as nat, env),
                        0x3u8 => !spec_eval_flag_node(nodes@, f_primary as nat, env),
                        0x4u8 => spec_eval_flag_node(nodes@, f_primary as nat, env),
                        0x5u8 => !spec_eval_flag_node(nodes@, f_primary as nat, env),
                        0x6u8 => f_secondary.is_some() && (
                            spec_eval_flag_node(nodes@, f_primary as nat, env)
                            || spec_eval_flag_node(nodes@, f_secondary.unwrap() as nat, env)
                        ),
                        0x7u8 => f_secondary.is_some() && (
                            !spec_eval_flag_node(nodes@, f_primary as nat, env)
                            && !spec_eval_flag_node(nodes@, f_secondary.unwrap() as nat, env)
                        ),
                        _ => false,
                    })
        },
{
    proof { assert(spec_node_wf(nodes@[flag_node as int], flag_node as int, num_vars as int)); }
    match nodes[flag_node as usize] {
        SymNode::AluFlag { which: FlagId::Cf, .. } => {
            let eff_cc: u8 = if val { 0x2 } else { 0x3 };
            Some((eff_cc, flag_node, None))
        }
        SymNode::AluFlag { which: FlagId::Zf, .. } | SymNode::UnaryFlag { which: FlagId::Zf, .. } => {
            let eff_cc: u8 = if val { 0x4 } else { 0x5 };
            Some((eff_cc, flag_node, None))
        }
        SymNode::CondCode { cc, cf, zf, .. } => {
            let low = cc & 0xf;
            if low == 0x2 || low == 0x3 {
                let eff_cc: u8 = if low == 0x2 {
                    if val { 0x2 } else { 0x3 }
                } else {
                    if val { 0x3 } else { 0x2 }
                };
                if let AbsFlag::Sym(cfn) = cf {
                    proof {
                        reveal(spec_eval_node);
                        reveal(spec_eval_cond_node);
                    }
                    Some((eff_cc, cfn, None))
                } else {
                    None
                }
            } else if low == 0x4 || low == 0x5 {
                let eff_cc: u8 = if low == 0x4 {
                    if val { 0x4 } else { 0x5 }
                } else {
                    if val { 0x5 } else { 0x4 }
                };
                if let AbsFlag::Sym(zfn) = zf {
                    proof {
                        reveal(spec_eval_node);
                        reveal(spec_eval_cond_node);
                    }
                    Some((eff_cc, zfn, None))
                } else {
                    None
                }
            } else if low == 0x6 || low == 0x7 {
                let eff_cc: u8 = if low == 0x6 {
                    if val { 0x6 } else { 0x7 }
                } else {
                    if val { 0x7 } else { 0x6 }
                };
                if let (AbsFlag::Sym(cfn), AbsFlag::Sym(zfn)) = (cf, zf) {
                    proof {
                        reveal(spec_eval_node);
                        reveal(spec_eval_cond_node);
                    }
                    Some((eff_cc, cfn, Some(zfn)))
                } else {
                    None
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

#[verifier::rlimit(30)]
fn check_rule_adc_zero_no_carry(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    p_step: u16,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (p_step as usize) < step_idx,
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    let c_in = steps[p_step as usize].out;
    if let (Constraint::FlagEq { flag_node, val: false }, Constraint::Eq { a, b }) = (c_in, out) {
        proof { assert(spec_node_wf(nodes@[a as int], a as int, num_vars as int)); }
        if let SymNode::AluVal {
            bin_op: AluOp::Adc,
            w: Width::W64,
            a: ax,
            b: az,
            cf_in: AbsFlagPub::Sym(fn_c),
        } = nodes[a as usize] {
            if fn_c == flag_node && ax == b && matches!(nodes[az as usize], SymNode::Const(0)) {
                proof {
                    reveal(spec_eval_node);
                    reveal(spec_eval_alu_val);
                    reveal(spec_compute_alu);
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
                        assert(spec_eval_node(nodes@, fn_c as nat, env) == 0u64);
                        lemma_eval_const_node(nodes@, az as nat, 0u64, env);
                        assert(spec_width_mask(Width::W64) == u64::MAX);
                        let vx = spec_eval_node(nodes@, ax as nat, env);
                        assert(spec_eval_node(nodes@, a as nat, env) == spec_eval_alu_val(AluOp::Adc, Width::W64, vx, 0u64, false));
                        assert((((vx & u64::MAX).wrapping_add(0u64 & u64::MAX) & u64::MAX).wrapping_add(0u64) & u64::MAX) == vx) by (bit_vector);
                    };
                }
                return true;
            }
        }
    }
    false
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn check_rule_flag_bridge(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    p_idx: Option<u16>,
    ule_a: Option<u16>,
    ule_b: Option<u16>,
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
    let p_step = match p_idx {
        Some(i) => if (i as usize) < step_idx { i } else { return false; },
        None => return false,
    };
    proof {
        assert(spec_constraint_wf(steps@[p_step as int].out, nodes@.len() as int));
    }
    let c_in = steps[p_step as usize].out;
    // Bidirectional: either `c_in` is `FlagEq` and `out` is arithmetic, OR `c_in` is arithmetic and `out` is `FlagEq`!
    let (flag_node, flag_val, arith_c, to_arith) = match (c_in, out) {
        (Constraint::FlagEq { .. }, Constraint::FlagEq { .. }) => return false,
        (Constraint::FlagEq { flag_node, val }, _) => (flag_node, val, out, true),
        (_, Constraint::FlagEq { flag_node, val }) => (flag_node, val, c_in, false),
        _ => return false,
    };
    if (flag_node as usize) >= nodes.len() {
        return false;
    }
    // 0) `SetccVal(Sym(flag_node)) == 0/1` or `!= 0/1` <-> `FlagEq(flag_node, val)`
    let setcc_match: Option<(u16, u16, bool)> = match arith_c {
        Constraint::Eq { a, b } => {
            if (a as usize) < nodes.len() && (b as usize) < nodes.len() {
                if is_const_node_exec(nodes, b, 0) {
                    Some((a, b, !flag_val))
                } else if is_const_node_exec(nodes, b, 1) {
                    Some((a, b, flag_val))
                } else {
                    None
                }
            } else {
                None
            }
        }
        Constraint::Ne { a, b } => {
            if (a as usize) < nodes.len() && (b as usize) < nodes.len() {
                if is_const_node_exec(nodes, b, 0) {
                    Some((a, b, flag_val))
                } else if is_const_node_exec(nodes, b, 1) {
                    Some((a, b, !flag_val))
                } else {
                    None
                }
            } else {
                None
            }
        }
        _ => None,
    };
    if let Some((sa, sb, pol_ok)) = setcc_match {
        if pol_ok {
            if let SymNode::SetccVal { cond: AbsFlagPub::Sym(cn) } = nodes[sa as usize] {
                if cn == flag_node {
                    proof {
                        reveal(spec_eval_node);
                        assert(spec_node_wf(nodes@[sa as int], sa as int, num_vars as int));
                        assert((cn as nat) < (sa as nat));
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
                            let vsa = spec_eval_node(nodes@, sa as nat, env);
                            let vsb = spec_eval_node(nodes@, sb as nat, env);
                            let vf = spec_eval_flag_node(nodes@, flag_node as nat, env);
                            assert(vsa == if vf { 1u64 } else { 0u64 });
                            assert(vsb == 0u64 || vsb == 1u64);
                        };
                    }
                    return true;
                }
            }
        }
    }
    let (eff_cc, f_pri, f_sec) = match unpack_cond_flag_exec(nodes, num_vars, flag_node, flag_val) {
        Some(t) => t,
        None => return false,
    };
    proof { assert(spec_node_wf(nodes@[f_pri as int], f_pri as int, num_vars as int)); }

    match nodes[f_pri as usize] {
        SymNode::AluFlag { bin_op, w, a: xa, b: xb, cf_in, which: w_pri } => {
            if matches!(bin_op, AluOp::Cmp | AluOp::Sub) {
                if !check_masked_unchanged_exec(nodes, steps, step_idx, xa, w, ule_a)
                    || !check_masked_unchanged_exec(nodes, steps, step_idx, xb, w, ule_b)
                {
                    return false;
                }
                let shape_ok = if eff_cc == 0x2 || eff_cc == 0x3 {
                    matches!(w_pri, FlagId::Cf)
                } else if eff_cc == 0x4 || eff_cc == 0x5 {
                    matches!(w_pri, FlagId::Zf)
                } else {
                    matches!(w_pri, FlagId::Cf) && match f_sec {
                        Some(sec_n) => {
                            proof { assert(spec_node_wf(nodes@[sec_n as int], sec_n as int, num_vars as int)); }
                            sym_node_eq(
                                nodes[sec_n as usize],
                                SymNode::AluFlag { bin_op, w, a: xa, b: xb, cf_in, which: FlagId::Zf },
                            )
                        }
                        None => false,
                    }
                };
                if !shape_ok {
                    return false;
                }
                let expected = match eff_cc {
                    0x2 => Constraint::Ult { a: xa, b: xb },
                    0x3 => Constraint::Ule { a: xb, b: xa },
                    0x4 => Constraint::Eq { a: xa, b: xb },
                    0x5 => Constraint::Ne { a: xa, b: xb },
                    0x6 => Constraint::Ule { a: xa, b: xb },
                    0x7 => Constraint::Ult { a: xb, b: xa },
                    _ => return false,
                };
                if constraint_eq_exec(arith_c, expected) {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
                            let _ = spec_eval_flag_node(nodes@, flag_node as nat, env);
                            lemma_eval_alu_flag_node(nodes@, num_vars as int, f_pri as nat, bin_op, w, xa, xb, cf_in, w_pri, env);
                            let va = spec_eval_node(nodes@, xa as nat, env);
                            let vb = spec_eval_node(nodes@, xb as nat, env);
                            let cfb = spec_eval_abs_flag_pub(nodes@, cf_in, env);
                            lemma_flag_bridge_cmp_sub(bin_op, w, va, vb, cfb);
                            if eff_cc >= 0x6u8 {
                                if let Some(sec_n) = f_sec {
                                    lemma_eval_alu_flag_node(nodes@, num_vars as int, sec_n as nat, bin_op, w, xa, xb, cf_in, FlagId::Zf, env);
                                }
                            }
                            let _ = to_arith;
                        };
                    }
                    return true;
                }
                return false;
            }
            if matches!(bin_op, AluOp::Test | AluOp::And) && matches!(w_pri, FlagId::Zf) && (eff_cc == 0x4 || eff_cc == 0x5) {
                // 2a) `test reg, reg` (`xa == xb` and `xa <= mask`): `Eq(xa, 0)` / `Ne(xa, 0)`
                if xa == xb && check_masked_unchanged_exec(nodes, steps, step_idx, xa, w, ule_a) {
                    let ok_match = match arith_c {
                        Constraint::Eq { a: oa, b: z } =>
                            eff_cc == 0x4 && oa == xa && (z as usize) < nodes.len() && is_const_node_exec(nodes, z, 0),
                        Constraint::Ne { a: oa, b: z } =>
                            eff_cc == 0x5 && oa == xa && (z as usize) < nodes.len() && is_const_node_exec(nodes, z, 0),
                        _ => false,
                    };
                    if ok_match {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
                                let _ = spec_eval_flag_node(nodes@, flag_node as nat, env);
                                lemma_eval_alu_flag_node(nodes@, num_vars as int, f_pri as nat, bin_op, w, xa, xb, cf_in, w_pri, env);
                                match arith_c {
                                    Constraint::Eq { b: z, .. } | Constraint::Ne { b: z, .. } => {
                                        let _ = spec_eval_node(nodes@, z as nat, env);
                                    }
                                    _ => {}
                                }
                                let va = spec_eval_node(nodes@, xa as nat, env);
                                let cfb = spec_eval_abs_flag_pub(nodes@, cf_in, env);
                                lemma_flag_bridge_test_and(bin_op, w, va, va, cfb);
                                assert((va & va) == va) by (bit_vector);
                            };
                        }
                        return true;
                    }
                }
                // 2b) General `test a, b`: `Eq(and_node, 0)` / `Ne(and_node, 0)` where `and_node == AluVal(And, w, xa, xb)`
                let (and_n, z_n, want_zero) = match arith_c {
                    Constraint::Eq { a: an, b: zn } => if eff_cc == 0x4 { (an, zn, true) } else { return false; },
                    Constraint::Ne { a: an, b: zn } => if eff_cc == 0x5 { (an, zn, false) } else { return false; },
                    _ => return false,
                };
                if (z_n as usize) < nodes.len()
                    && (and_n as usize) < nodes.len()
                    && is_const_node_exec(nodes, z_n, 0)
                    && sym_node_eq(
                        nodes[and_n as usize],
                        SymNode::AluVal { bin_op: AluOp::And, w, a: xa, b: xb, cf_in: AbsFlagPub::Const(false) },
                    )
                {
                    proof {
                        reveal(spec_eval_alu_val);
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
                            let _ = spec_eval_flag_node(nodes@, flag_node as nat, env);
                            lemma_eval_alu_flag_node(nodes@, num_vars as int, f_pri as nat, bin_op, w, xa, xb, cf_in, w_pri, env);
                            lemma_eval_alu_val_node(nodes@, num_vars as int, and_n as nat, AluOp::And, w, xa, xb, false, env);
                            let _ = spec_eval_node(nodes@, z_n as nat, env);
                            let va = spec_eval_node(nodes@, xa as nat, env);
                            let vb = spec_eval_node(nodes@, xb as nat, env);
                            let cfb = spec_eval_abs_flag_pub(nodes@, cf_in, env);
                            lemma_flag_bridge_test_and(bin_op, w, va, vb, cfb);
                            lemma_compute_alu_props(AluOp::And, w, va, vb, false, false, false, false);
                            let _ = want_zero;
                        };
                    }
                    return true;
                }
                return false;
            }
            if matches!(bin_op, AluOp::Or) && matches!(w_pri, FlagId::Zf) && eff_cc == 0x4 && to_arith {
                // `or a, b` with `ZF == true` (`(a | b) & mask == 0`): implies `a == 0` (if `a <= mask`) and `b == 0` (if `b <= mask`).
                if let Constraint::Eq { a: oa, b: z } = arith_c {
                    if (z as usize) < nodes.len() && is_const_node_exec(nodes, z, 0) {
                        let ok_or = if oa == xa && check_masked_unchanged_exec(nodes, steps, step_idx, xa, w, ule_a) {
                            true
                        } else if oa == xb && check_masked_unchanged_exec(nodes, steps, step_idx, xb, w, ule_b) {
                            true
                        } else {
                            false
                        };
                        if ok_or {
                            proof {
                                assert forall|env: PubEnv|
                                    spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                    implies #[trigger] spec_eval_constraint(nodes@, out, env)
                                by {
                                    assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
                                    let _ = spec_eval_flag_node(nodes@, flag_node as nat, env);
                                    lemma_eval_alu_flag_node(nodes@, num_vars as int, f_pri as nat, AluOp::Or, w, xa, xb, cf_in, FlagId::Zf, env);
                                    let _ = spec_eval_node(nodes@, z as nat, env);
                                    let va = spec_eval_node(nodes@, xa as nat, env);
                                    let vb = spec_eval_node(nodes@, xb as nat, env);
                                    let cfb = spec_eval_abs_flag_pub(nodes@, cf_in, env);
                                    lemma_flag_bridge_or_zf(w, va, vb, cfb);
                                };
                            }
                            return true;
                        }
                    }
                }
                return false;
            }
            if matches!(bin_op, AluOp::Add) && matches!(w, Width::W64) && matches!(cf_in, AbsFlagPub::Const(false)) {
                let which = w_pri;
                if is_const_node_exec(nodes, xb, u64::MAX) {
                    let ok_m1 = match (which, eff_cc, arith_c) {
                        (FlagId::Cf, 0x2, Constraint::Ult { a: z, b: oa }) =>
                            oa == xa && (z as usize) < nodes.len() && is_const_node_exec(nodes, z, 0),
                        (FlagId::Cf, 0x3, Constraint::Eq { a: oa, b: z }) =>
                            oa == xa && (z as usize) < nodes.len() && is_const_node_exec(nodes, z, 0),
                        (FlagId::Zf, 0x4, Constraint::Eq { a: oa, b: one }) =>
                            oa == xa && (one as usize) < nodes.len() && is_const_node_exec(nodes, one, 1),
                        (FlagId::Zf, 0x5, Constraint::Ne { a: oa, b: one }) =>
                            oa == xa && (one as usize) < nodes.len() && is_const_node_exec(nodes, one, 1),
                        _ => false,
                    };
                    if ok_m1 {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
                                let _ = spec_eval_flag_node(nodes@, flag_node as nat, env);
                                lemma_eval_alu_flag_node(nodes@, num_vars as int, f_pri as nat, AluOp::Add, Width::W64, xa, xb, AbsFlagPub::Const(false), which, env);
                                let _ = spec_eval_node(nodes@, xb as nat, env);
                                match arith_c {
                                    Constraint::Ult { a: c_n, .. }
                                    | Constraint::Eq { b: c_n, .. }
                                    | Constraint::Ne { b: c_n, .. } => {
                                        let _ = spec_eval_node(nodes@, c_n as nat, env);
                                    }
                                    _ => {}
                                }
                                lemma_flag_bridge_add_minus1(spec_eval_node(nodes@, xa as nat, env));
                            };
                        }
                        return true;
                    }
                }
                // General `Add(W64, xa, xb)` `Zf` <-> `sum_node == 0` / `sum_node != 0`
                if matches!(which, FlagId::Zf) && (eff_cc == 0x4 || eff_cc == 0x5) {
                    let (sum_n, z_n) = match arith_c {
                        Constraint::Eq { a: sn, b: zn } => if eff_cc == 0x4 { (sn, zn) } else { return false; },
                        Constraint::Ne { a: sn, b: zn } => if eff_cc == 0x5 { (sn, zn) } else { return false; },
                        _ => return false,
                    };
                    if (z_n as usize) < nodes.len()
                        && (sum_n as usize) < nodes.len()
                        && is_const_node_exec(nodes, z_n, 0)
                        && sym_node_eq(
                            nodes[sum_n as usize],
                            SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: xa, b: xb, cf_in: AbsFlagPub::Const(false) },
                        )
                    {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
                                let _ = spec_eval_flag_node(nodes@, flag_node as nat, env);
                                lemma_eval_alu_flag_node(nodes@, num_vars as int, f_pri as nat, AluOp::Add, Width::W64, xa, xb, AbsFlagPub::Const(false), FlagId::Zf, env);
                                lemma_eval_alu_val_node(nodes@, num_vars as int, sum_n as nat, AluOp::Add, Width::W64, xa, xb, false, env);
                                let _ = spec_eval_node(nodes@, z_n as nat, env);
                                lemma_flag_bridge_add_zf(
                                    spec_eval_node(nodes@, xa as nat, env),
                                    spec_eval_node(nodes@, xb as nat, env),
                                );
                            };
                        }
                        return true;
                    }
                }
            }
        }
        // 4) `UnaryFlag(Dec, w, xa, Zf)` <-> `xa == 1` / `xa != 1`
        SymNode::UnaryFlag { un_op: UnaryOp::Dec, w, a: xa, which: FlagId::Zf } => {
            if (eff_cc == 0x4 || eff_cc == 0x5) && check_masked_unchanged_exec(nodes, steps, step_idx, xa, w, ule_a) {
                let ok_dec = match arith_c {
                    Constraint::Eq { a: oa, b: one } =>
                        eff_cc == 0x4 && oa == xa && (one as usize) < nodes.len() && is_const_node_exec(nodes, one, 1),
                    Constraint::Ne { a: oa, b: one } =>
                        eff_cc == 0x5 && oa == xa && (one as usize) < nodes.len() && is_const_node_exec(nodes, one, 1),
                    _ => false,
                };
                if ok_dec {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                            implies #[trigger] spec_eval_constraint(nodes@, out, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
                            let _ = spec_eval_flag_node(nodes@, flag_node as nat, env);
                            lemma_eval_unary_flag_node(nodes@, num_vars as int, f_pri as nat, UnaryOp::Dec, w, xa, FlagId::Zf, env);
                            match arith_c {
                                Constraint::Eq { b: one, .. } | Constraint::Ne { b: one, .. } => {
                                    let _ = spec_eval_node(nodes@, one as nat, env);
                                }
                                _ => {}
                            }
                            lemma_flag_bridge_dec_zf(w, spec_eval_node(nodes@, xa as nat, env));
                        };
                    }
                    return true;
                }
            }
        }
        // 5) `ShiftFlag(Shl|Shr|Sar, w, xa, cnt, Zf)` <-> `ShiftVal(sh_op, w, xa, cnt) == 0` / `!= 0`
        SymNode::ShiftFlag { sh_op, w, a: xa, cnt, which: FlagId::Zf } => {
            if check_shift_flag_zf_exec(
                nodes, num_vars, steps, step_idx, p_step, flag_node, flag_val,
                eff_cc, f_pri, sh_op, w, xa, cnt, arith_c, out,
            ) {
                return true;
            }
        }
        _ => {}
    }
    false
}

#[verifier::rlimit(20)]
fn check_shift_flag_zf_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    p_step: u16,
    flag_node: u16,
    flag_val: bool,
    eff_cc: u8,
    f_pri: u16,
    sh_op: ShiftOp,
    w: Width,
    xa: u16,
    cnt: u16,
    arith_c: Constraint,
    out: Constraint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        (p_step as int) < step_idx,
        (flag_node as int) < nodes@.len(),
        (f_pri as int) < nodes@.len(),
        (xa as int) < nodes@.len(),
        (cnt as int) < nodes@.len(),
        nodes@[f_pri as int] == (SymNode::ShiftFlag { sh_op, w, a: xa, cnt, which: FlagId::Zf }),
        (steps@[p_step as int].out == (Constraint::FlagEq { flag_node, val: flag_val }) && out == arith_c)
            || (steps@[p_step as int].out == arith_c && out == (Constraint::FlagEq { flag_node, val: flag_val })),
        (eff_cc == 0x4u8 || eff_cc == 0x5u8) ==> (forall|env: PubEnv|
            spec_eval_flag_node(nodes@, flag_node as nat, env) == flag_val
                <==> if eff_cc == 0x4u8 {
                    spec_eval_flag_node(nodes@, f_pri as nat, env)
                } else {
                    !spec_eval_flag_node(nodes@, f_pri as nat, env)
                }),
    ensures
        ok ==> (forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if !(eff_cc == 0x4 || eff_cc == 0x5) {
        return false;
    }
    if !matches!(sh_op, ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar) {
        return false;
    }
    let ck = match nodes[cnt as usize] {
        SymNode::Const(c) => c,
        _ => return false,
    };
    let sm: u8 = match w {
        Width::W64 => 63u8,
        _ => 31u8,
    };
    if ((ck & 0xffu64) as u8 & sm) == 0u8 {
        return false;
    }
    let (sv_n, z_n) = match arith_c {
        Constraint::Eq { a: an, b: zn } => if eff_cc == 0x4 { (an, zn) } else { return false; },
        Constraint::Ne { a: an, b: zn } => if eff_cc == 0x5 { (an, zn) } else { return false; },
        _ => return false,
    };
    if (sv_n as usize) >= nodes.len() || (z_n as usize) >= nodes.len() {
        return false;
    }
    if !is_const_node_exec(nodes, z_n, 0u64) {
        return false;
    }
    if !sym_node_eq(nodes[sv_n as usize], SymNode::ShiftVal { sh_op, w, a: xa, cnt }) {
        return false;
    }
    proof {
        reveal(spec_eval_node);
        reveal(spec_eval_shift_flag);
        reveal(spec_eval_shift_val);
        reveal(spec_compute_shift);
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
            implies #[trigger] spec_eval_constraint(nodes@, out, env)
        by {
            assert(spec_eval_constraint(nodes@, steps@[p_step as int].out, env));
            lemma_eval_const_node(nodes@, cnt as nat, ck, env);
            lemma_eval_const_node(nodes@, z_n as nat, 0u64, env);
            assert(spec_node_wf(nodes@[f_pri as int], f_pri as int, num_vars as int));
            assert(spec_node_wf(nodes@[sv_n as int], sv_n as int, num_vars as int));
            let va = spec_eval_node(nodes@, xa as nat, env);
            assert(spec_eval_node(nodes@, cnt as nat, env) == ck);
            let raw_c = spec_extract_byte(ck, 0);
            assert(raw_c == (ck & 0xffu64) as u8);
            assert((raw_c & spec_shift_mask(w)) != 0u8);
            let sc = spec_compute_shift(sh_op, w, va, raw_c, spec_dummy_arch_flags());
            assert(sc.1.zf == (sc.0 == 0u64));
            assert(spec_eval_flag_node(nodes@, f_pri as nat, env) == (sc.0 == 0u64));
            assert(spec_eval_node(nodes@, sv_n as nat, env) == sc.0);
        };
    }
    true
}

pub fn check_single_proof_step(
    nodes: &[SymNode],
    num_vars: u16,
    assumptions: &[Constraint],
    steps: &[VerifiedStep],
    step_idx: usize,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx < steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
    ensures
        ok ==> (
            spec_constraint_wf(steps@[step_idx as int].out, nodes@.len() as int)
            && (forall|env: PubEnv|
                spec_all_constraints_hold(nodes@, assumptions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    ==> #[trigger] spec_eval_constraint(nodes@, steps@[step_idx as int].out, env))
        ),
{
    let step = steps[step_idx];
    let out = step.out;
    if !check_constraint_wf(out, nodes.len()) {
        return false;
    }
    match step.rule {
        ProofRule::Premise { idx } => {
            if (idx as usize) < assumptions.len() && constraint_eq_exec(assumptions[idx as usize], out) {
                proof {
                    assert forall|env: PubEnv|
                        spec_all_constraints_hold(nodes@, assumptions@, env)
                            && spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        assert(spec_eval_constraint(nodes@, assumptions@[idx as int], env));
                    };
                }
                true
            } else {
                false
            }
        }
        ProofRule::CopyStep { idx } => {
            if (idx as usize) < step_idx && constraint_eq_exec(steps[idx as usize].out, out) {
                proof {
                    assert forall|env: PubEnv|
                        spec_all_constraints_hold(nodes@, assumptions@, env)
                            && spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                        implies #[trigger] spec_eval_constraint(nodes@, out, env)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[idx as int].out, env));
                    };
                }
                true
            } else {
                false
            }
        }
        ProofRule::EqRefl => {
            match out {
                Constraint::Eq { a, b } => a == b,
                _ => false,
            }
        }
        ProofRule::EqSym { idx } => {
            if (idx as usize) >= step_idx {
                return false;
            }
            match (steps[idx as usize].out, out) {
                (Constraint::Eq { a: a1, b: b1 }, Constraint::Eq { a: a2, b: b2 }) => {
                    if a1 == b2 && b1 == a2 {
                        proof {
                            assert forall|env: PubEnv|
                                spec_all_constraints_hold(nodes@, assumptions@, env)
                                    && spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[idx as int].out, env));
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
        ProofRule::EqTrans { idx1, idx2 } => {
            if (idx1 as usize) >= step_idx || (idx2 as usize) >= step_idx {
                return false;
            }
            match (steps[idx1 as usize].out, steps[idx2 as usize].out, out) {
                (
                    Constraint::Eq { a: a1, b: b1 },
                    Constraint::Eq { a: b2, b: c2 },
                    Constraint::Eq { a: oa, b: oc },
                ) => {
                    if b1 == b2 && a1 == oa && c2 == oc {
                        proof {
                            assert forall|env: PubEnv|
                                spec_all_constraints_hold(nodes@, assumptions@, env)
                                    && spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[idx1 as int].out, env));
                                assert(spec_eval_constraint(nodes@, steps@[idx2 as int].out, env));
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
        ProofRule::NeSym { idx } => {
            if (idx as usize) >= step_idx {
                return false;
            }
            match (steps[idx as usize].out, out) {
                (Constraint::Ne { a: a1, b: b1 }, Constraint::Ne { a: a2, b: b2 }) => {
                    if a1 == b2 && b1 == a2 {
                        proof {
                            assert forall|env: PubEnv|
                                spec_all_constraints_hold(nodes@, assumptions@, env)
                                    && spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                                implies #[trigger] spec_eval_constraint(nodes@, out, env)
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[idx as int].out, env));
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
        ProofRule::SubstConstraint { c_idx, eq_idx } =>
            check_rule_subst(nodes, steps, step_idx, out, c_idx, eq_idx),
        ProofRule::Congruence { eq1, eq2, eq3, feq } =>
            check_rule_congruence(nodes, num_vars, steps, step_idx, out, eq1, eq2, eq3, feq),
        ProofRule::EvalConst { eq1, eq2, eq3 } =>
            check_rule_eval_const(nodes, num_vars, steps, step_idx, out, eq1, eq2, eq3),
        ProofRule::OrderBasic { p1, p2 } =>
            check_rule_order_basic(nodes, steps, step_idx, out, p1, p2),
        ProofRule::SuccPredOrder { p_idx, const_node } =>
            check_rule_succ_pred_order(nodes, num_vars, steps, step_idx, out, p_idx, const_node),
        ProofRule::OverflowAndRegion { p1, p2, p3, p4 } =>
            check_rule_overflow_and_region(nodes, steps, step_idx, out, p1, p2, p3, p4),
        ProofRule::AddSubOrder { p1, p2, p3 } =>
            check_rule_add_sub_order(nodes, num_vars, steps, step_idx, out, p1, p2, p3),
        ProofRule::BitwiseShiftMul { p1, p2 } =>
            check_rule_bitwise_shift_mul(nodes, num_vars, steps, step_idx, out, p1, p2),
        ProofRule::RingAddrId { aux_node } =>
            check_rule_ring_addr_id(nodes, num_vars, steps, step_idx, out, aux_node),
        ProofRule::SubEqAddIff { p_idx } =>
            check_rule_sub_eq_add_iff(nodes, num_vars, steps, step_idx, out, p_idx),
        ProofRule::DisjointRule { p1, p2, p3, p4, p5 } =>
            check_rule_disjoint(nodes, num_vars, steps, step_idx, out, p1, p2, p3, p4, p5),
        ProofRule::FlagBridge { p_idx, ule_a, ule_b } => {
            if let Some(ps) = p_idx {
                if (ps as usize) < step_idx
                    && check_rule_adc_zero_no_carry(nodes, num_vars, steps, step_idx, ps, out)
                {
                    return true;
                }
            }
            check_rule_flag_bridge(nodes, num_vars, steps, step_idx, out, p_idx, ule_a, ule_b)
        }
        ProofRule::RdataFiniteCheck { .. } => false,
    }
}

pub open spec fn spec_env_rdata_ok(rdata_base: u64, rdata: Seq<u8>, env: PubEnv) -> bool {
    forall|k: int| 0 <= k < rdata.len() ==> env.pub_mem[(rdata_base + k) as u64] == #[trigger] rdata[k]
}

pub open spec fn spec_eval_var_val(env: PubEnv, v: u16) -> u64 {
    if (v as int) < env.vars.len() { env.vars[v as int] } else { 0u64 }
}

fn eval_abs_byte_pub_with_vals(
    b: AbsBytePub,
    vals: &[u64; MAX_BLOCK_NODES],
    valid: &[bool; MAX_BLOCK_NODES],
    cur_idx: usize,
) -> (res: Option<u8>)
    requires
        cur_idx <= MAX_BLOCK_NODES,
        match b {
            AbsBytePub::Const(_) => true,
            AbsBytePub::SymByte { node, byte_idx } => (node as usize) < cur_idx && byte_idx < 8,
        },
    ensures
        res.is_some() ==> (match b {
            AbsBytePub::Const(c) => res.unwrap() == c,
            AbsBytePub::SymByte { node, byte_idx } =>
                valid@[node as int] && res.unwrap() == spec_extract_byte(vals@[node as int], byte_idx as int),
        }),
{
    match b {
        AbsBytePub::Const(c) => Some(c),
        AbsBytePub::SymByte { node, byte_idx } => {
            if valid[node as usize] {
                Some(extract_byte(vals[node as usize], byte_idx as usize))
            } else {
                None
            }
        }
    }
}

fn eval_nodes_with_var_and_rdata_exec(
    nodes: &[SymNode],
    num_vars: u16,
    limit_idx: usize,
    var_idx: u16,
    var_val: u64,
    rdata_base: u64,
    rdata: &[u8],
    vals: &mut [u64; MAX_BLOCK_NODES],
    valid: &mut [bool; MAX_BLOCK_NODES],
)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        limit_idx <= nodes@.len(),
        limit_idx <= MAX_BLOCK_NODES,
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        forall|env: PubEnv, i: nat|
            i < limit_idx
            && spec_eval_var_val(env, var_idx) == var_val
            && spec_env_rdata_ok(rdata_base, rdata@, env)
            && final(valid)@[i as int]
            ==> #[trigger] spec_eval_node(nodes@, i, env) == final(vals)@[i as int],
{
    let mut i: usize = 0;
    while i < limit_idx
        invariant
            0 <= i <= limit_idx,
            limit_idx <= nodes@.len(),
            limit_idx <= MAX_BLOCK_NODES,
            spec_nodes_wf(nodes@, num_vars as int),
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            forall|env: PubEnv, j: nat|
                j < i
                && spec_eval_var_val(env, var_idx) == var_val
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                && valid@[j as int]
                ==> #[trigger] spec_eval_node(nodes@, j, env) == vals@[j as int],
        decreases limit_idx - i,
    {
        proof {
            assert(spec_node_wf(nodes@[i as int], i as int, num_vars as int));
        }
        let mut ok_i = false;
        let mut v_i: u64 = 0u64;
        match nodes[i] {
            SymNode::Const(c) => {
                ok_i = true;
                v_i = c;
                proof {
                    assert forall|env: PubEnv|
                        spec_eval_var_val(env, var_idx) == var_val
                        && spec_env_rdata_ok(rdata_base, rdata@, env)
                    implies #[trigger] spec_eval_node(nodes@, i as nat, env) == c
                    by {
                        lemma_eval_const_node(nodes@, i as nat, c, env);
                    };
                }
            }
            SymNode::Var(v) => {
                if v == var_idx {
                    ok_i = true;
                    v_i = var_val;
                    proof {
                        reveal(spec_eval_node);
                    }
                }
            }
            SymNode::AddrVal { base, index, scale, disp, mask } => {
                let mut addr_ok = true;
                let mut bv: u64 = 0u64;
                let mut iv: u64 = 0u64;
                if let Some(bn) = base {
                    if valid[bn as usize] {
                        bv = vals[bn as usize];
                    } else {
                        addr_ok = false;
                    }
                }
                if let Some(ixn) = index {
                    if valid[ixn as usize] {
                        iv = vals[ixn as usize].wrapping_mul(scale as u64);
                    } else {
                        addr_ok = false;
                    }
                }
                if addr_ok {
                    let res = (bv.wrapping_add(iv).wrapping_add(disp)) & mask;
                    ok_i = true;
                    v_i = res;
                    proof {
                        assert forall|env: PubEnv|
                            spec_eval_var_val(env, var_idx) == var_val
                            && spec_env_rdata_ok(rdata_base, rdata@, env)
                        implies #[trigger] spec_eval_node(nodes@, i as nat, env) == res
                        by {
                            lemma_eval_addr_val_node(nodes@, num_vars as int, i as nat, base, index, scale, disp, mask, env);
                            if let Some(bn) = base {
                                assert(spec_eval_node(nodes@, bn as nat, env) == vals@[bn as int]);
                            }
                            if let Some(ixn) = index {
                                assert(spec_eval_node(nodes@, ixn as nat, env) == vals@[ixn as int]);
                            }
                        };
                    }
                }
            }
            SymNode::AluVal { bin_op, w, a, b, cf_in } => {
                if let AbsFlagPub::Const(cf_b) = cf_in {
                    if valid[a as usize] && valid[b as usize] {
                        let va = vals[a as usize];
                        let vb = vals[b as usize];
                        let res = compute_alu(bin_op, w, va, vb, cf_b, false).0;
                        ok_i = true;
                        v_i = res;
                        proof {
                            reveal(spec_eval_alu_val);
                            assert forall|env: PubEnv|
                                spec_eval_var_val(env, var_idx) == var_val
                                && spec_env_rdata_ok(rdata_base, rdata@, env)
                            implies #[trigger] spec_eval_node(nodes@, i as nat, env) == res
                            by {
                                lemma_eval_alu_val_node(nodes@, num_vars as int, i as nat, bin_op, w, a, b, cf_b, env);
                                assert(spec_eval_node(nodes@, a as nat, env) == va);
                                assert(spec_eval_node(nodes@, b as nat, env) == vb);
                            };
                        }
                    }
                }
            }
            SymNode::ShiftVal { sh_op, w, a, cnt } => {
                if valid[a as usize] && valid[cnt as usize] {
                    let va = vals[a as usize];
                    let vc = vals[cnt as usize];
                    let res = compute_shift(sh_op, w, va, extract_byte(vc, 0), dummy_arch_flags_exec()).0;
                    ok_i = true;
                    v_i = res;
                    proof {
                        reveal(spec_eval_shift_val);
                        assert forall|env: PubEnv|
                            spec_eval_var_val(env, var_idx) == var_val
                            && spec_env_rdata_ok(rdata_base, rdata@, env)
                        implies #[trigger] spec_eval_node(nodes@, i as nat, env) == res
                        by {
                            lemma_eval_shift_val_node(nodes@, num_vars as int, i as nat, sh_op, w, a, cnt, env);
                            assert(spec_eval_node(nodes@, a as nat, env) == va);
                            assert(spec_eval_node(nodes@, cnt as nat, env) == vc);
                        };
                    }
                }
            }
            SymNode::MulLo { signed, w, a, b } => {
                if valid[a as usize] && valid[b as usize] {
                    let va = vals[a as usize];
                    let vb = vals[b as usize];
                    let res = compute_mul128(signed, w, va, vb).0;
                    ok_i = true;
                    v_i = res;
                    proof {
                        reveal(spec_eval_mul_lo);
                        assert forall|env: PubEnv|
                            spec_eval_var_val(env, var_idx) == var_val
                            && spec_env_rdata_ok(rdata_base, rdata@, env)
                        implies #[trigger] spec_eval_node(nodes@, i as nat, env) == res
                        by {
                            lemma_eval_mul_lo_node(nodes@, num_vars as int, i as nat, signed, w, a, b, env);
                            assert(spec_eval_node(nodes@, a as nat, env) == va);
                            assert(spec_eval_node(nodes@, b as nat, env) == vb);
                        };
                    }
                }
            }
            SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } => {
                let r0 = eval_abs_byte_pub_with_vals(b0, vals, valid, i);
                let r1 = eval_abs_byte_pub_with_vals(b1, vals, valid, i);
                let r2 = eval_abs_byte_pub_with_vals(b2, vals, valid, i);
                let r3 = eval_abs_byte_pub_with_vals(b3, vals, valid, i);
                let r4 = eval_abs_byte_pub_with_vals(b4, vals, valid, i);
                let r5 = eval_abs_byte_pub_with_vals(b5, vals, valid, i);
                let r6 = eval_abs_byte_pub_with_vals(b6, vals, valid, i);
                let r7 = eval_abs_byte_pub_with_vals(b7, vals, valid, i);
                if let (
                    Some(e0), Some(e1), Some(e2), Some(e3),
                    Some(e4), Some(e5), Some(e6), Some(e7),
                ) = (r0, r1, r2, r3, r4, r5, r6, r7) {
                    let res = pack_u64(e0, e1, e2, e3, e4, e5, e6, e7);
                    ok_i = true;
                    v_i = res;
                    proof {
                        reveal(spec_eval_node);
                        reveal(spec_eval_pack_bytes_u64);
                        assert forall|env: PubEnv|
                            spec_eval_var_val(env, var_idx) == var_val
                            && spec_env_rdata_ok(rdata_base, rdata@, env)
                        implies #[trigger] spec_eval_node(nodes@, i as nat, env) == res
                        by {
                            if let AbsBytePub::SymByte { node, .. } = b0 { assert(spec_eval_node(nodes@, node as nat, env) == vals@[node as int]); }
                            if let AbsBytePub::SymByte { node, .. } = b1 { assert(spec_eval_node(nodes@, node as nat, env) == vals@[node as int]); }
                            if let AbsBytePub::SymByte { node, .. } = b2 { assert(spec_eval_node(nodes@, node as nat, env) == vals@[node as int]); }
                            if let AbsBytePub::SymByte { node, .. } = b3 { assert(spec_eval_node(nodes@, node as nat, env) == vals@[node as int]); }
                            if let AbsBytePub::SymByte { node, .. } = b4 { assert(spec_eval_node(nodes@, node as nat, env) == vals@[node as int]); }
                            if let AbsBytePub::SymByte { node, .. } = b5 { assert(spec_eval_node(nodes@, node as nat, env) == vals@[node as int]); }
                            if let AbsBytePub::SymByte { node, .. } = b6 { assert(spec_eval_node(nodes@, node as nat, env) == vals@[node as int]); }
                            if let AbsBytePub::SymByte { node, .. } = b7 { assert(spec_eval_node(nodes@, node as nat, env) == vals@[node as int]); }
                        };
                    }
                }
            }
            SymNode::LoadPub { addr, w } => {
                if valid[addr as usize] {
                    let ea = vals[addr as usize];
                    let wb: u64 = match w {
                        Width::W8 => 1u64,
                        Width::W16 => 2u64,
                        Width::W32 => 4u64,
                        Width::W64 => 8u64,
                    };
                    if ea >= rdata_base {
                        let off_u64 = ea - rdata_base;
                        let rlen = rdata.len() as u64;
                        if off_u64 <= rlen && rlen - off_u64 >= wb {
                            let off = off_u64 as usize;
                            let b0 = rdata[off];
                            let b1 = if wb >= 2 { rdata[off + 1] } else { 0u8 };
                            let b2 = if wb >= 4 { rdata[off + 2] } else { 0u8 };
                            let b3 = if wb >= 4 { rdata[off + 3] } else { 0u8 };
                            let b4 = if wb >= 8 { rdata[off + 4] } else { 0u8 };
                            let b5 = if wb >= 8 { rdata[off + 5] } else { 0u8 };
                            let b6 = if wb >= 8 { rdata[off + 6] } else { 0u8 };
                            let b7 = if wb >= 8 { rdata[off + 7] } else { 0u8 };
                            let res = pack_u64(b0, b1, b2, b3, b4, b5, b6, b7);
                            ok_i = true;
                            v_i = res;
                            proof {
                                reveal(spec_eval_node);
                                reveal(spec_pack_pub_mem);
                                assert forall|env: PubEnv|
                                    spec_eval_var_val(env, var_idx) == var_val
                                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                                implies #[trigger] spec_eval_node(nodes@, i as nat, env) == res
                                by {
                                    assert(wb == w.spec_bytes());
                                    assert(spec_eval_node(nodes@, addr as nat, env) == ea);
                                    assert(ea == ((rdata_base as int) + (off as int)) as u64);
                                    assert(env.pub_mem[(rdata_base + (off as int)) as u64] == rdata@[off as int]);
                                    if wb >= 2 {
                                        assert(ea.wrapping_add(1u64) == ((rdata_base as int) + (off as int) + 1) as u64);
                                        assert(env.pub_mem[(rdata_base + (off as int) + 1) as u64] == rdata@[off as int + 1]);
                                    }
                                    if wb >= 4 {
                                        assert(ea.wrapping_add(2u64) == ((rdata_base as int) + (off as int) + 2) as u64);
                                        assert(ea.wrapping_add(3u64) == ((rdata_base as int) + (off as int) + 3) as u64);
                                        assert(env.pub_mem[(rdata_base + (off as int) + 2) as u64] == rdata@[off as int + 2]);
                                        assert(env.pub_mem[(rdata_base + (off as int) + 3) as u64] == rdata@[off as int + 3]);
                                    }
                                    if wb >= 8 {
                                        assert(ea.wrapping_add(4u64) == ((rdata_base as int) + (off as int) + 4) as u64);
                                        assert(ea.wrapping_add(5u64) == ((rdata_base as int) + (off as int) + 5) as u64);
                                        assert(ea.wrapping_add(6u64) == ((rdata_base as int) + (off as int) + 6) as u64);
                                        assert(ea.wrapping_add(7u64) == ((rdata_base as int) + (off as int) + 7) as u64);
                                        assert(env.pub_mem[(rdata_base + (off as int) + 4) as u64] == rdata@[off as int + 4]);
                                        assert(env.pub_mem[(rdata_base + (off as int) + 5) as u64] == rdata@[off as int + 5]);
                                        assert(env.pub_mem[(rdata_base + (off as int) + 6) as u64] == rdata@[off as int + 6]);
                                        assert(env.pub_mem[(rdata_base + (off as int) + 7) as u64] == rdata@[off as int + 7]);
                                    }
                                    assert(spec_pack_pub_mem(env.pub_mem, ea, w) == spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7));
                                    assert((addr as nat) < (i as nat));
                                    assert(spec_eval_node(nodes@, i as nat, env) == spec_pack_pub_mem(env.pub_mem, ea, w));
                                };
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        vals[i] = v_i;
        valid[i] = ok_i;
        i += 1;
    }
}

fn check_rule_rdata_finite_check(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    step_idx: usize,
    out: Constraint,
    var_node: u16,
    limit_step: u16,
    rdata_base: u64,
    rdata: &[u8],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx <= steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        spec_constraint_wf(out, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        ok ==> (forall|env: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, env)
            && spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env)),
{
    if nodes.len() > MAX_BLOCK_NODES || (var_node as usize) >= nodes.len() || (limit_step as usize) >= step_idx {
        return false;
    }
    let var_idx = match nodes[var_node as usize] {
        SymNode::Var(v) => v,
        _ => return false,
    };
    let lim_n = match steps[limit_step as usize].out {
        Constraint::Ult { a: la, b: lb } => {
            if la == var_node { lb } else { return false; }
        }
        _ => return false,
    };
    if (lim_n as usize) >= nodes.len() {
        return false;
    }
    let n_lim = match nodes[lim_n as usize] {
        SymNode::Const(c) => c,
        _ => return false,
    };
    if n_lim == 0u64 || n_lim > 64u64 {
        return false;
    }
    let (a, b, mode): (u16, u16, u8) = match out {
        Constraint::Ule { a, b } => (a, b, 0u8),
        Constraint::Ult { a, b } => (a, b, 1u8),
        Constraint::NoOverflowAdd { a, b } => (a, b, 2u8),
        _ => return false,
    };
    let max_idx: usize = if a >= b { (a as usize) + 1 } else { (b as usize) + 1 };
    let mut vals: [u64; MAX_BLOCK_NODES] = [0u64; MAX_BLOCK_NODES];
    let mut valid: [bool; MAX_BLOCK_NODES] = [false; MAX_BLOCK_NODES];
    let mut cur_val: u64 = 0u64;
    while cur_val < n_lim
        invariant
            0 <= cur_val <= n_lim,
            n_lim <= 64u64,
            spec_nodes_wf(nodes@, num_vars as int),
            nodes@.len() <= MAX_BLOCK_NODES,
            max_idx <= nodes@.len(),
            (a as usize) < max_idx,
            (b as usize) < max_idx,
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            (mode == 0u8 && out == (Constraint::Ule { a, b }))
                || (mode == 1u8 && out == (Constraint::Ult { a, b }))
                || (mode == 2u8 && out == (Constraint::NoOverflowAdd { a, b })),
            forall|env: PubEnv|
                spec_eval_var_val(env, var_idx) < cur_val
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                ==> #[trigger] spec_eval_constraint(nodes@, out, env),
        decreases n_lim - cur_val,
    {
        eval_nodes_with_var_and_rdata_exec(
            nodes, num_vars, max_idx, var_idx, cur_val, rdata_base, rdata, &mut vals, &mut valid,
        );
        if !valid[a as usize] || !valid[b as usize] {
            return false;
        }
        let va = vals[a as usize];
        let vb = vals[b as usize];
        let holds = if mode == 0u8 {
            va <= vb
        } else if mode == 1u8 {
            va < vb
        } else {
            va <= u64::MAX - vb
        };
        if !holds {
            return false;
        }
        proof {
            assert forall|env: PubEnv|
                spec_eval_var_val(env, var_idx) < (cur_val + 1) as u64
                && spec_env_rdata_ok(rdata_base, rdata@, env)
            implies #[trigger] spec_eval_constraint(nodes@, out, env)
            by {
                if spec_eval_var_val(env, var_idx) < cur_val {
                    assert(spec_eval_constraint(nodes@, out, env));
                } else {
                    assert(spec_eval_var_val(env, var_idx) == cur_val);
                    assert(spec_eval_node(nodes@, a as nat, env) == va);
                    assert(spec_eval_node(nodes@, b as nat, env) == vb);
                }
            };
        }
        cur_val += 1;
    }
    proof {
        reveal(spec_eval_node);
        assert forall|env: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, env)
            && spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
        implies #[trigger] spec_eval_constraint(nodes@, out, env)
        by {
            assert(spec_eval_constraint(nodes@, steps@[limit_step as int].out, env));
            assert(spec_eval_node(nodes@, var_node as nat, env) == spec_eval_var_val(env, var_idx));
            lemma_eval_const_node(nodes@, lim_n as nat, n_lim, env);
            assert(spec_eval_var_val(env, var_idx) < n_lim);
        };
    }
    true
}

pub fn check_single_proof_step_rdata(
    nodes: &[SymNode],
    num_vars: u16,
    assumptions: &[Constraint],
    steps: &[VerifiedStep],
    step_idx: usize,
    rdata_base: u64,
    rdata: &[u8],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        step_idx < steps@.len(),
        spec_steps_wf_prefix(steps@, step_idx as int, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        ok ==> (
            spec_constraint_wf(steps@[step_idx as int].out, nodes@.len() as int)
            && (forall|env: PubEnv|
                spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(nodes@, assumptions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, step_idx as int, env)
                    ==> #[trigger] spec_eval_constraint(nodes@, steps@[step_idx as int].out, env))
        ),
{
    let step = steps[step_idx];
    let out = step.out;
    if !check_constraint_wf(out, nodes.len()) {
        return false;
    }
    match step.rule {
        ProofRule::RdataFiniteCheck { var_node, limit_step } =>
            check_rule_rdata_finite_check(
                nodes, num_vars, steps, step_idx, out, var_node, limit_step, rdata_base, rdata,
            ),
        _ => check_single_proof_step(nodes, num_vars, assumptions, steps, step_idx),
    }
}

pub fn check_proof_steps_rdata(
    nodes: &[SymNode],
    num_vars: u16,
    assumptions: &[Constraint],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        ok ==> (
            steps@.len() <= 65535
            && spec_constraints_wf(assumptions@, nodes@.len() as int)
            && (forall|i: int| 0 <= i < steps@.len() ==>
                #[trigger] spec_constraint_wf(steps@[i].out, nodes@.len() as int))
            && (forall|env: PubEnv|
                spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(nodes@, assumptions@, env)
                    ==> #[trigger] spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env))
        ),
{
    if steps.len() > 65535 || !check_constraints_wf(assumptions, nodes.len()) {
        return false;
    }
    let mut i: usize = 0;
    while i < steps.len()
        invariant
            0 <= i <= steps@.len(),
            steps@.len() <= 65535,
            spec_nodes_wf(nodes@, num_vars as int),
            spec_constraints_wf(assumptions@, nodes@.len() as int),
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            forall|j: int| 0 <= j < i ==>
                #[trigger] spec_constraint_wf(steps@[j].out, nodes@.len() as int),
            forall|env: PubEnv|
                spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(nodes@, assumptions@, env)
                    ==> #[trigger] spec_steps_hold_prefix(nodes@, steps@, i as int, env),
        decreases steps@.len() - i,
    {
        if !check_single_proof_step_rdata(nodes, num_vars, assumptions, steps, i, rdata_base, rdata) {
            return false;
        }
        proof {
            assert forall|env: PubEnv|
                spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(nodes@, assumptions@, env)
                implies #[trigger] spec_steps_hold_prefix(nodes@, steps@, (i + 1) as int, env)
            by {
                assert(spec_steps_hold_prefix(nodes@, steps@, i as int, env));
                assert forall|k: int| 0 <= k < (i + 1) as int implies
                    #[trigger] spec_eval_constraint(nodes@, steps@[k].out, env)
                by {
                    if k < i as int {
                        assert(spec_eval_constraint(nodes@, steps@[k].out, env));
                    } else {
                        assert(k == i as int);
                    }
                };
            };
        }
        i += 1;
    }
    true
}

/// Verifies an entire sequence of proof steps in `nodes` from `assumptions`.
/// Every accepted `VerifiedStep` is guaranteed in Verus to hold for **all** `env: PubEnv`
/// satisfying `assumptions`!
pub fn check_proof_steps(
    nodes: &[SymNode],
    num_vars: u16,
    assumptions: &[Constraint],
    steps: &[VerifiedStep],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
    ensures
        ok ==> (
            steps@.len() <= 65535
            && spec_constraints_wf(assumptions@, nodes@.len() as int)
            && (forall|i: int| 0 <= i < steps@.len() ==>
                #[trigger] spec_constraint_wf(steps@[i].out, nodes@.len() as int))
            && (forall|env: PubEnv|
                spec_all_constraints_hold(nodes@, assumptions@, env)
                    ==> #[trigger] spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env))
        ),
{
    if steps.len() > 65535 || !check_constraints_wf(assumptions, nodes.len()) {
        return false;
    }
    let mut i: usize = 0;
    while i < steps.len()
        invariant
            0 <= i <= steps@.len(),
            steps@.len() <= 65535,
            spec_nodes_wf(nodes@, num_vars as int),
            spec_constraints_wf(assumptions@, nodes@.len() as int),
            forall|j: int| 0 <= j < i ==>
                #[trigger] spec_constraint_wf(steps@[j].out, nodes@.len() as int),
            forall|env: PubEnv|
                spec_all_constraints_hold(nodes@, assumptions@, env)
                    ==> #[trigger] spec_steps_hold_prefix(nodes@, steps@, i as int, env),
        decreases steps@.len() - i,
    {
        if !check_single_proof_step(nodes, num_vars, assumptions, steps, i) {
            return false;
        }
        proof {
            assert forall|env: PubEnv|
                spec_all_constraints_hold(nodes@, assumptions@, env)
                implies #[trigger] spec_steps_hold_prefix(nodes@, steps@, (i + 1) as int, env)
            by {
                assert(spec_steps_hold_prefix(nodes@, steps@, i as int, env));
                assert forall|k: int| 0 <= k < (i + 1) as int implies
                    #[trigger] spec_eval_constraint(nodes@, steps@[k].out, env)
                by {
                    if k < i as int {
                        assert(spec_eval_constraint(nodes@, steps@[k].out, env));
                    } else {
                        assert(k == i as int);
                    }
                };
            };
        }
        i += 1;
    }
    true
}

} // verus!
