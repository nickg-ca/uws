//! Release-point (`RP-1..RP-10`) evaluation/promotion, dynamic `PubMemRange`
//! access/write/survive/Merge/PromoteOvs tactics, and Branch A/B/Ext stepping.

use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::exec::*;
use crate::symbolic::step::*;
use crate::symbolic::step_precise::*;
use vstd::prelude::*;

verus! {



// ============================================================================
// 1. M3 `PubEnv` Synchronization, Var-Bound & Release-Collection Lemmas
// ============================================================================


pub(crate) proof fn lemma_unreadable_scan_region_byte_secret(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        idx <= regions.len(),
        forall|r: int| (idx as int) <= r < regions.len() ==>
            !spec_region_contains(
                spec_region_base(nodes, #[trigger] regions[r], env),
                spec_region_len(nodes, regions[r], env),
                a,
            ),
    ensures
        spec_scan_region_byte(nodes, regions, overrides, env, a, idx) == SecByte::Secret,
    decreases regions.len() - idx,
{
    if idx < regions.len() {
        lemma_unreadable_scan_region_byte_secret(nodes, regions, overrides, env, a, idx + 1);
    }
}

pub(crate) proof fn lemma_scan_region_byte_rw_pointwise(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        idx <= regions.len(),
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
        (env1.rw_pub_mem[a] == env2.rw_pub_mem[a]) || match spec_scan_region_byte(nodes, regions, overrides, env1, a, idx) {
            SecByte::Public(_) => false,
            _ => true,
        },
    ensures
        spec_scan_region_byte(nodes, regions, overrides, env2, a, idx)
            == spec_scan_region_byte(nodes, regions, overrides, env1, a, idx),
    decreases regions.len() - idx,
{
    if idx < regions.len() {
        let reg = regions[idx as int];
        let base1 = spec_region_base(nodes, reg, env1);
        let len1 = spec_region_len(nodes, reg, env1);
        lemma_eval_node_same_sym(nodes, reg.base_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, reg.len_node as nat, env1, env2);
        if spec_region_contains(base1, len1, a) {
            match reg.kind {
                RegionKind::StackRetAddr { ret_node } => {
                    lemma_eval_node_same_sym(nodes, ret_node as nat, env1, env2);
                }
                RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
                    let off = (a as int) - (base1 as int);
                    if let Some(ab) = spec_lookup_override_opt(overrides, idx as u8, off) {
                        if let AbsByte::PubExpr { node, .. } = ab {
                            lemma_eval_node_same_sym(nodes, node as nat, env1, env2);
                        }
                    }
                }
                _ => {}
            }
        } else {
            lemma_scan_region_byte_rw_pointwise(nodes, regions, overrides, env1, env2, a, idx + 1);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub(crate) proof fn lemma_scan_region_byte_var_bound_m3(
    nodes: Seq<SymNode>,
    num_vars: int,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    bound: u16,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        spec_overrides_wf(overrides, regions.len() as int, nodes.len() as int),
        idx <= regions.len(),
        forall|k: int| 0 <= k < overrides.len() ==> #[trigger] spec_abs_byte_var_bound_ok(nodes, overrides[k].val, bound),
        forall|r: int| 0 <= r < regions.len() ==> (
            spec_node_var_bound(nodes, (#[trigger] regions[r]).base_node as nat) <= bound
            && spec_node_var_bound(nodes, regions[r].len_node as nat) <= bound
            && (match regions[r].kind {
                RegionKind::StackRetAddr { ret_node } => spec_node_var_bound(nodes, ret_node as nat) <= bound,
                _ => true,
            })
        ),
        env1.vars.len() >= (bound as nat),
        env2.vars.len() >= (bound as nat),
        forall|v: int| 0 <= v < (bound as int) ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
        env1.rw_pub_mem == env2.rw_pub_mem,
    ensures
        spec_scan_region_byte(nodes, regions, overrides, env1, a, idx)
            == spec_scan_region_byte(nodes, regions, overrides, env2, a, idx),
    decreases regions.len() - idx,
{
    if idx < regions.len() {
        let reg = regions[idx as int];
        assert(spec_region_wf(reg, nodes.len() as int));
        lemma_eval_node_var_bound(nodes, num_vars, reg.base_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, reg.len_node as nat, bound as nat, env1, env2);
        let base = spec_region_base(nodes, reg, env1);
        let rlen = spec_region_len(nodes, reg, env1);
        if spec_region_contains(base, rlen, a) {
            match reg.kind {
                RegionKind::StackRetAddr { ret_node } => {
                    lemma_eval_node_var_bound(nodes, num_vars, ret_node as nat, bound as nat, env1, env2);
                }
                RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
                    let off = (a as int) - (base as int);
                    if let Some(ab) = spec_lookup_override_opt(overrides, idx as u8, off) {
                        lemma_lookup_override_some_in_seq(overrides, idx as u8, off, ab);
                        let oi = choose|oi: int| 0 <= oi < overrides.len()
                            && (#[trigger] overrides[oi]).region_idx == (idx as u8)
                            && (overrides[oi].off as int) == off
                            && overrides[oi].val == ab;
                        assert(spec_override_wf(overrides[oi], regions.len() as int, nodes.len() as int));
                        assert(spec_abs_byte_var_bound_ok(nodes, overrides[oi].val, bound));
                        if let AbsByte::PubExpr { node, .. } = ab {
                            lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound as nat, env1, env2);
                        }
                    }
                }
                _ => {}
            }
        } else {
            lemma_scan_region_byte_var_bound_m3(nodes, num_vars, regions, overrides, bound, env1, env2, a, idx + 1);
        }
    }
}

/// Frames both `spec_instantiate_rel` AND `spec_with_pub_ranges` when two `PubEnv`s agree on
/// `vars[0..bound]`, `pub_mem`, and `rw_pub_mem`.
#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
pub proof fn lemma_m3_instantiate_rel_var_bound_eq(
    nodes: Seq<SymNode>,
    num_vars: int,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    core: SymCoreState,
    overrides: Seq<TrackedMemByte>,
    bound: u16,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        spec_abs_regs_wf(core.regs@, nodes.len() as int),
        spec_sym_flags_wf(core.flags, nodes.len() as int),
        spec_overrides_wf(overrides, regions.len() as int, nodes.len() as int),
        spec_state_var_bounds_ok(nodes, regions, core, overrides, bound),
        spec_pub_ranges_var_bounds_ok(nodes, prs, bound),
        env1.vars.len() >= (bound as nat),
        env2.vars.len() >= (bound as nat),
        forall|v: int| 0 <= v < (bound as int) ==> #[trigger] env1.vars[v] == env2.vars[v],
        env1.pub_mem == env2.pub_mem,
        env1.rw_pub_mem == env2.rw_pub_mem,
    ensures
        ({
            let rel1 = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, overrides, env1);
            let rel2 = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, overrides, env2);
            rel1 == rel2
                && spec_with_pub_ranges(nodes, regions, prs, env1, rel1)
                    == spec_with_pub_ranges(nodes, regions, prs, env2, rel2)
        }),
{
    let r1 = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, overrides, env1);
    let r2 = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, overrides, env2);
    assert forall|i: int| 0 <= i < 128 implies #[trigger] r1.regs[i] == r2.regs[i] by {
        assert(spec_abs_byte_wf(core.regs@[i], nodes.len() as int));
        assert(spec_abs_byte_var_bound_ok(nodes, core.regs@[i], bound));
        if let AbsByte::PubExpr { node, .. } = core.regs@[i] {
            lemma_eval_node_var_bound(nodes, num_vars, node as nat, bound as nat, env1, env2);
        }
    };
    if let AbsFlag::Sym(n) = core.flags.cf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.pf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.af { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.zf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.sf { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.of { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.df { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    if let AbsFlag::Sym(n) = core.flags.if_flag { lemma_eval_node_var_bound(nodes, num_vars, n as nat, bound as nat, env1, env2); }
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env1) == spec_region_base(nodes, regions[r], env2)
        && spec_region_len(nodes, regions[r], env1) == spec_region_len(nodes, regions[r], env2)
    ) by {
        assert(spec_region_wf(regions[r], nodes.len() as int));
        lemma_eval_node_var_bound(nodes, num_vars, regions[r].base_node as nat, bound as nat, env1, env2);
        lemma_eval_node_var_bound(nodes, num_vars, regions[r].len_node as nat, bound as nat, env1, env2);
    };
    assert forall|a: u64|
        spec_region_addr_readable(nodes, regions, env1, a) == spec_region_addr_readable(nodes, regions, env2, a)
        && spec_region_addr_writable(nodes, regions, env1, a) == spec_region_addr_writable(nodes, regions, env2, a)
        && spec_region_addr_sink(nodes, regions, env1, a) == spec_region_addr_sink(nodes, regions, env2, a)
        && spec_region_addr_dma(nodes, regions, env1, a) == spec_region_addr_dma(nodes, regions, env2, a)
    by {
        if spec_region_addr_readable(nodes, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_readable(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
        if spec_region_addr_writable(nodes, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_writable(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
        if spec_region_addr_sink(nodes, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_sink(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
        if spec_region_addr_dma(nodes, regions, env1, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if spec_region_addr_dma(nodes, regions, env2, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
    };
    assert forall|a: u64| #[trigger] spec_all_u64_set().contains(a) implies
        spec_scan_region_byte(nodes, regions, overrides, env1, a, 0)
            == spec_scan_region_byte(nodes, regions, overrides, env2, a, 0)
    by {
        lemma_scan_region_byte_var_bound_m3(nodes, num_vars, regions, overrides, bound, env1, env2, a, 0);
    };
    assert(r1.regs =~= r2.regs);
    assert(r1.mem_readable =~= r2.mem_readable);
    assert(r1.mem_writable =~= r2.mem_writable);
    assert(r1.mem_sink =~= r2.mem_sink);
    assert(r1.mem_dma =~= r2.mem_dma);
    assert(r1.mem =~= r2.mem);
    let rw1 = spec_with_pub_ranges(nodes, regions, prs, env1, r1);
    let rw2 = spec_with_pub_ranges(nodes, regions, prs, env2, r2);
    assert forall|a: u64| #[trigger] spec_all_u64_set().contains(a) implies
        spec_addr_in_pub_ranges(nodes, regions, prs, env1, a)
            == spec_addr_in_pub_ranges(nodes, regions, prs, env2, a)
    by {
        lemma_addr_in_pub_ranges_var_bound(nodes, num_vars, regions, prs, bound, env1, env2, a);
    };
    assert(rw1.mem =~= rw2.mem);
}

pub open spec fn spec_count_releases_at_rip(rps: Seq<ReleasePointSpec>, rip: u64) -> nat
    decreases rps.len(),
{
    if rps.len() == 0 {
        0
    } else {
        spec_count_releases_at_rip(rps.drop_last(), rip)
            + if rps[rps.len() - 1].rip == rip { 1nat } else { 0nat }
    }
}

pub proof fn lemma_collect_releases_len_depends_only_on_rip(
    rps: Seq<ReleasePointSpec>,
    s: SpecConcreteState,
)
    requires
        spec_collect_releases_at_rip(rps, s).is_some(),
    ensures
        spec_collect_releases_at_rip(rps, s).unwrap().len() == spec_count_releases_at_rip(rps, s.rip),
    decreases rps.len(),
{
    if rps.len() > 0 {
        lemma_collect_releases_len_depends_only_on_rip(rps.drop_last(), s);
    }
}

pub proof fn lemma_collect_releases_prefix_index(
    rps: Seq<ReleasePointSpec>,
    s: SpecConcreteState,
    prefix_len: int,
)
    requires
        0 <= prefix_len <= rps.len(),
        spec_collect_releases_at_rip(rps, s).is_some(),
    ensures
        ({
            let pref = rps.subrange(0, prefix_len);
            let full_out = spec_collect_releases_at_rip(rps, s).unwrap();
            let p_res = spec_collect_releases_at_rip(pref, s);
            p_res.is_some()
                && p_res.unwrap().len() == spec_count_releases_at_rip(pref, s.rip)
                && p_res.unwrap().len() <= full_out.len()
                && (forall|k: int| 0 <= k < p_res.unwrap().len() ==> #[trigger] full_out[k] == p_res.unwrap()[k])
        }),
    decreases rps.len() - prefix_len,
{
    if prefix_len == rps.len() {
        assert(rps.subrange(0, prefix_len) =~= rps);
        lemma_collect_releases_len_depends_only_on_rip(rps, s);
    } else {
        let rp_next = rps.subrange(0, prefix_len + 1);
        assert(rp_next.drop_last() =~= rps.subrange(0, prefix_len));
        lemma_collect_releases_prefix_index(rps, s, prefix_len + 1);
    }
}

// ============================================================================
// 2. Shared Arithmetic DAG Helpers (`<=`, `+`, Disjointness, Const Folding)
// ============================================================================

/// Returns `Some(cv)` iff `nodes[n]` is `SymNode::Const(cv)` or proven equal to one via `eq_step`.
pub fn check_node_proves_const_exec(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    eq_step: Option<u16>,
    n: u16,
) -> (res: Option<u64>)
    requires
        (n as usize) < nodes.len(),
    ensures
        match res {
            None => true,
            Some(cv) => forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                ==> #[trigger] spec_eval_node(nodes@, n as nat, env) == cv,
        },
{
    if let SymNode::Const(cv) = nodes[n as usize] {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies #[trigger] spec_eval_node(nodes@, n as nat, env) == cv
            by {
                lemma_eval_const_node(nodes@, n as nat, cv, env);
            };
        }
        return Some(cv);
    }
    let Some(si) = eq_step else { return None; };
    if (si as usize) >= steps.len() {
        return None;
    }
    let cn = match steps[si as usize].out {
        Constraint::Eq { a, b } => if a == n { b } else if b == n { a } else { return None; },
        _ => return None,
    };
    if (cn as usize) >= nodes.len() {
        return None;
    }
    if let SymNode::Const(cv) = nodes[cn as usize] {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies #[trigger] spec_eval_node(nodes@, n as nat, env) == cv
            by {
                assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                lemma_eval_const_node(nodes@, cn as nat, cv, env);
            };
        }
        return Some(cv);
    }
    None
}

/// Checks `nodes[target_node] == nodes[base_node].wrapping_add(nodes[off_node])`
/// via constant folding, `off == 0`, or `AluVal::Add` / `AddrVal` + `eq_step`.
#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub fn check_node_sum64_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    base_node: u16,
    off_node: u16,
    add_node: u16,
    target_node: u16,
    eq_step: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (base_node as usize) < nodes.len(),
        (off_node as usize) < nodes.len(),
    ensures
        ok ==> (
            (target_node as usize) < nodes.len()
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                    #[trigger] spec_eval_node(nodes@, target_node as nat, env)
                        == spec_eval_node(nodes@, base_node as nat, env)
                            .wrapping_add(spec_eval_node(nodes@, off_node as nat, env)))
        ),
{
    if (target_node as usize) >= nodes.len() {
        return false;
    }
    if sym_node_eq(nodes[off_node as usize], SymNode::Const(0))
        && check_step_proves_eq(steps, eq_step, base_node, target_node)
    {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies #[trigger] spec_eval_node(nodes@, target_node as nat, env)
                    == spec_eval_node(nodes@, base_node as nat, env)
                        .wrapping_add(spec_eval_node(nodes@, off_node as nat, env))
            by {
                lemma_eval_const_node(nodes@, off_node as nat, 0u64, env);
                if base_node != target_node {
                    assert(spec_eval_constraint(nodes@, steps@[eq_step.unwrap() as int].out, env));
                }
                let vb = spec_eval_node(nodes@, base_node as nat, env);
                assert(vb.wrapping_add(0u64) == vb) by (bit_vector);
            };
        }
        return true;
    }
    if let (SymNode::Const(cb), SymNode::Const(co), SymNode::Const(ct)) = (
        nodes[base_node as usize],
        nodes[off_node as usize],
        nodes[target_node as usize],
    ) {
        if cb.wrapping_add(co) == ct {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies #[trigger] spec_eval_node(nodes@, target_node as nat, env)
                        == spec_eval_node(nodes@, base_node as nat, env)
                            .wrapping_add(spec_eval_node(nodes@, off_node as nat, env))
                by {
                    lemma_eval_const_node(nodes@, base_node as nat, cb, env);
                    lemma_eval_const_node(nodes@, off_node as nat, co, env);
                    lemma_eval_const_node(nodes@, target_node as nat, ct, env);
                };
            }
            return true;
        }
    }
    if (add_node as usize) >= nodes.len()
        || !check_step_proves_eq(steps, eq_step, add_node, target_node)
    {
        return false;
    }
    let sum_ok = match nodes[add_node as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
            (a == base_node && b == off_node) || (a == off_node && b == base_node),
        SymNode::AddrVal { base: Some(bn), index: Some(ix), scale: 1, disp: 0, mask: u64::MAX } =>
            (bn == base_node && ix == off_node) || (bn == off_node && ix == base_node),
        _ => false,
    };
    if !sum_ok {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies #[trigger] spec_eval_node(nodes@, target_node as nat, env)
                == spec_eval_node(nodes@, base_node as nat, env)
                    .wrapping_add(spec_eval_node(nodes@, off_node as nat, env))
        by {
            if add_node != target_node {
                assert(spec_eval_constraint(nodes@, steps@[eq_step.unwrap() as int].out, env));
            }
            let vb = spec_eval_node(nodes@, base_node as nat, env);
            let vo = spec_eval_node(nodes@, off_node as nat, env);
            match nodes@[add_node as int] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                    lemma_eval_alu_val_node(
                        nodes@, num_vars as int, add_node as nat, AluOp::Add, Width::W64, a, b, false, env,
                    );
                    if a == base_node {
                        lemma_alu_w64_val_props(vb, vo);
                    } else {
                        lemma_alu_w64_val_props(vo, vb);
                    }
                }
                SymNode::AddrVal { base: Some(bn), index: Some(ix), scale: 1, disp: 0, mask: u64::MAX } => {
                    lemma_eval_addr_val_node(
                        nodes@, num_vars as int, add_node as nat, Some(bn), Some(ix), 1, 0u64, u64::MAX, env,
                    );
                    if bn == base_node {
                        assert((vb.wrapping_add(vo).wrapping_add(0u64) & 0xffff_ffff_ffff_ffffu64)
                            == vb.wrapping_add(vo)) by (bit_vector);
                    } else {
                        assert((vo.wrapping_add(vb).wrapping_add(0u64) & 0xffff_ffff_ffff_ffffu64)
                            == vb.wrapping_add(vo)) by (bit_vector);
                    }
                }
                _ => {}
            }
        };
    }
    true
}

/// Checks `(nodes[a_node] as int) + (nodes[b_node] as int) <= (nodes[bound_node] as int)` without
/// `u64` wrapping, using constant folding, zero-length fast path, or `NoOverflowAdd` + `Ule` steps.
#[verifier::rlimit(30)]
pub fn check_no_overflow_and_ule_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    a_node: u16,
    b_node: u16,
    sum_node: u16,
    no_ovf_step: Option<u16>,
    bound_node: u16,
    ule_step: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (a_node as usize) < nodes.len(),
        (b_node as usize) < nodes.len(),
        (bound_node as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                (spec_eval_node(nodes@, a_node as nat, env) as int)
                    + (spec_eval_node(nodes@, b_node as nat, env) as int)
                    <= (#[trigger] spec_eval_node(nodes@, bound_node as nat, env) as int),
{
    if let (SymNode::Const(va), SymNode::Const(vb), SymNode::Const(vbound)) = (
        nodes[a_node as usize],
        nodes[b_node as usize],
        nodes[bound_node as usize],
    ) {
        if va <= u64::MAX - vb && va + vb <= vbound {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies (spec_eval_node(nodes@, a_node as nat, env) as int)
                        + (spec_eval_node(nodes@, b_node as nat, env) as int)
                        <= (#[trigger] spec_eval_node(nodes@, bound_node as nat, env) as int)
                by {
                    lemma_eval_const_node(nodes@, a_node as nat, va, env);
                    lemma_eval_const_node(nodes@, b_node as nat, vb, env);
                    lemma_eval_const_node(nodes@, bound_node as nat, vbound, env);
                };
            }
            return true;
        }
    }
    let ule_ok = |lhs: u16| -> (r: bool)
        ensures
            r ==> (
                (lhs as usize) < nodes.len()
                && forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                        spec_eval_node(nodes@, lhs as nat, env)
                            <= #[trigger] spec_eval_node(nodes@, bound_node as nat, env)
            ),
    {
        if lhs == bound_node {
            return true;
        }
        let Some(us) = ule_step else { return false; };
        if (us as usize) >= steps.len() || (lhs as usize) >= nodes.len() {
            return false;
        }
        match steps[us as usize].out {
            Constraint::Ule { a, b } => {
                if a == lhs && b == bound_node {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            implies spec_eval_node(nodes@, lhs as nat, env)
                                <= #[trigger] spec_eval_node(nodes@, bound_node as nat, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[us as int].out, env));
                        };
                    }
                    true
                } else {
                    false
                }
            }
            _ => false,
        }
    };
    if sym_node_eq(nodes[b_node as usize], SymNode::Const(0)) {
        if ule_ok(a_node) {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies (spec_eval_node(nodes@, a_node as nat, env) as int)
                        + (spec_eval_node(nodes@, b_node as nat, env) as int)
                        <= (#[trigger] spec_eval_node(nodes@, bound_node as nat, env) as int)
                by {
                    lemma_eval_const_node(nodes@, b_node as nat, 0u64, env);
                };
            }
            return true;
        }
        return false;
    }
    if (sum_node as usize) >= nodes.len() {
        return false;
    }
    let Some(nos) = no_ovf_step else { return false; };
    if (nos as usize) >= steps.len() {
        return false;
    }
    let sum_is_ab = match nodes[sum_node as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
            (a == a_node && b == b_node) || (a == b_node && b == a_node),
        _ => false,
    };
    let novf_ok = match steps[nos as usize].out {
        Constraint::NoOverflowAdd { a, b } =>
            (a == a_node && b == b_node) || (a == b_node && b == a_node),
        _ => false,
    };
    if !sum_is_ab || !novf_ok || !ule_ok(sum_node) {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies (spec_eval_node(nodes@, a_node as nat, env) as int)
                + (spec_eval_node(nodes@, b_node as nat, env) as int)
                <= (#[trigger] spec_eval_node(nodes@, bound_node as nat, env) as int)
        by {
            assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
            let va = spec_eval_node(nodes@, a_node as nat, env);
            let vb = spec_eval_node(nodes@, b_node as nat, env);
            match nodes@[sum_node as int] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                    lemma_eval_alu_val_node(
                        nodes@, num_vars as int, sum_node as nat, AluOp::Add, Width::W64, a, b, false, env,
                    );
                    if a == a_node {
                        lemma_alu_w64_val_props(va, vb);
                    } else {
                        lemma_alu_w64_val_props(vb, va);
                    }
                }
                _ => {}
            }
        };
    }
    true
}

/// Checks `nodes[lo_node] <= max_val` via constant folding or a `Constraint::Ule` step against a `Const(c <= max_val)` node.
pub fn check_node_ule_const_exec(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    ule_step: Option<u16>,
    lo_node: u16,
    max_val: u64,
) -> (ok: bool)
    requires
        (lo_node as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                #[trigger] spec_eval_node(nodes@, lo_node as nat, env) <= max_val,
{
    if let SymNode::Const(c_lo) = nodes[lo_node as usize] {
        if c_lo <= max_val {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies #[trigger] spec_eval_node(nodes@, lo_node as nat, env) <= max_val
                by {
                    lemma_eval_const_node(nodes@, lo_node as nat, c_lo, env);
                };
            }
            return true;
        }
    }
    let Some(si) = ule_step else { return false; };
    if (si as usize) >= steps.len() {
        return false;
    }
    match steps[si as usize].out {
        Constraint::Ule { a, b } => {
            if a == lo_node && (b as usize) < nodes.len() {
                if let SymNode::Const(c_hi) = nodes[b as usize] {
                    if c_hi <= max_val {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                implies #[trigger] spec_eval_node(nodes@, lo_node as nat, env) <= max_val
                            by {
                                assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                                lemma_eval_const_node(nodes@, b as nat, c_hi, env);
                            };
                        }
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

/// Checks `nodes[lo_node] <= nodes[hi_node]` via identity, constant folding, or `Constraint::Ule`.
pub fn check_nodes_ule_exec(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    ule_step: Option<u16>,
    lo_node: u16,
    hi_node: u16,
) -> (ok: bool)
    requires
        (lo_node as usize) < nodes.len(),
        (hi_node as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                spec_eval_node(nodes@, lo_node as nat, env)
                    <= #[trigger] spec_eval_node(nodes@, hi_node as nat, env),
{
    if lo_node == hi_node {
        return true;
    }
    if let (SymNode::Const(c_lo), SymNode::Const(c_hi)) = (nodes[lo_node as usize], nodes[hi_node as usize]) {
        if c_lo <= c_hi {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies spec_eval_node(nodes@, lo_node as nat, env)
                        <= #[trigger] spec_eval_node(nodes@, hi_node as nat, env)
                by {
                    lemma_eval_const_node(nodes@, lo_node as nat, c_lo, env);
                    lemma_eval_const_node(nodes@, hi_node as nat, c_hi, env);
                };
            }
            return true;
        }
    }
    let Some(si) = ule_step else { return false; };
    if (si as usize) >= steps.len() {
        return false;
    }
    match steps[si as usize].out {
        Constraint::Ule { a, b } => {
            if a == lo_node && b == hi_node {
                proof {
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        implies spec_eval_node(nodes@, lo_node as nat, env)
                            <= #[trigger] spec_eval_node(nodes@, hi_node as nat, env)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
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

/// Checks `[sub_off, sub_off + sub_len) ⊆ [sup_off, sup_off + sup_len)` using either constant
/// fast paths (when `sub_off`, `sup_off`, and lengths are `Const`) or `VerifiedStep` bounds.
#[verifier::rlimit(30)]
pub fn check_subrange_contained_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    sub_off: u16,
    sub_len: u16,
    sup_off: u16,
    sup_len: u16,
    lo_ule_step: Option<u16>,
    sub_end_node: u16,
    sub_end_no_ovf_step: Option<u16>,
    sup_end_node: u16,
    sup_end_no_ovf_step: Option<u16>,
    hi_ule_step: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (sub_off as usize) < nodes.len(),
        (sub_len as usize) < nodes.len(),
        (sup_off as usize) < nodes.len(),
        (sup_len as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> (
                (spec_eval_node(nodes@, sup_off as nat, env) as int)
                    <= (spec_eval_node(nodes@, sub_off as nat, env) as int)
                && (spec_eval_node(nodes@, sub_off as nat, env) as int)
                    + (spec_eval_node(nodes@, sub_len as nat, env) as int)
                    <= (spec_eval_node(nodes@, sup_off as nat, env) as int)
                        + (#[trigger] spec_eval_node(nodes@, sup_len as nat, env) as int)
            ),
{
    if let (SymNode::Const(cs_off), SymNode::Const(cs_len), SymNode::Const(cp_off), SymNode::Const(cp_len)) = (
        nodes[sub_off as usize],
        nodes[sub_len as usize],
        nodes[sup_off as usize],
        nodes[sup_len as usize],
    ) {
        if cs_off >= cp_off
            && cs_off <= u64::MAX - cs_len
            && (cs_off - cp_off) + cs_len <= cp_len
        {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies (
                        (#[trigger] spec_eval_node(nodes@, sup_off as nat, env) as int)
                            <= (spec_eval_node(nodes@, sub_off as nat, env) as int)
                    )
                by {
                    lemma_eval_const_node(nodes@, sub_off as nat, cs_off, env);
                    lemma_eval_const_node(nodes@, sup_off as nat, cp_off, env);
                };
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies (
                        (spec_eval_node(nodes@, sub_off as nat, env) as int)
                            + (spec_eval_node(nodes@, sub_len as nat, env) as int)
                            <= (spec_eval_node(nodes@, sup_off as nat, env) as int)
                                + (#[trigger] spec_eval_node(nodes@, sup_len as nat, env) as int)
                    )
                by {
                    lemma_eval_const_node(nodes@, sub_off as nat, cs_off, env);
                    lemma_eval_const_node(nodes@, sub_len as nat, cs_len, env);
                    lemma_eval_const_node(nodes@, sup_off as nat, cp_off, env);
                    lemma_eval_const_node(nodes@, sup_len as nat, cp_len, env);
                };
            }
            return true;
        }
    }
    if sym_node_eq(nodes[sub_len as usize], SymNode::Const(0))
        && sub_off == sup_off
    {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies (
                    (spec_eval_node(nodes@, sup_off as nat, env) as int)
                        <= (spec_eval_node(nodes@, sub_off as nat, env) as int)
                    && (spec_eval_node(nodes@, sub_off as nat, env) as int)
                        + (spec_eval_node(nodes@, sub_len as nat, env) as int)
                        <= (spec_eval_node(nodes@, sup_off as nat, env) as int)
                            + (#[trigger] spec_eval_node(nodes@, sup_len as nat, env) as int)
                )
            by {
                lemma_eval_const_node(nodes@, sub_len as nat, 0u64, env);
                let _ = spec_eval_node(nodes@, sup_len as nat, env);
            };
        }
        return true;
    }
    if !check_nodes_ule_exec(nodes, steps, lo_ule_step, sup_off, sub_off) {
        return false;
    }
    let check_sum_bound = |a_n: u16, b_n: u16, s_n: u16, novf_opt: Option<u16>| -> (res: Option<u16>)
        requires
            (a_n as usize) < nodes.len(),
            (b_n as usize) < nodes.len(),
        ensures
            match res {
                None => true,
                Some(eff_end) => (eff_end as usize) < nodes.len()
                    && (forall|env: PubEnv|
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                            (#[trigger] spec_eval_node(nodes@, eff_end as nat, env) as int)
                                == (spec_eval_node(nodes@, a_n as nat, env) as int)
                                    + (spec_eval_node(nodes@, b_n as nat, env) as int)),
            },
    {
        if sym_node_eq(nodes[b_n as usize], SymNode::Const(0)) {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies (#[trigger] spec_eval_node(nodes@, a_n as nat, env) as int)
                        == (spec_eval_node(nodes@, a_n as nat, env) as int)
                            + (spec_eval_node(nodes@, b_n as nat, env) as int)
                by {
                    lemma_eval_const_node(nodes@, b_n as nat, 0u64, env);
                };
            }
            return Some(a_n);
        }
        if let (SymNode::Const(ca), SymNode::Const(cb)) = (nodes[a_n as usize], nodes[b_n as usize]) {
            if (s_n as usize) < nodes.len() {
                if let SymNode::Const(cs) = nodes[s_n as usize] {
                    if ca <= u64::MAX - cb && ca + cb == cs {
                        proof {
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                implies (#[trigger] spec_eval_node(nodes@, s_n as nat, env) as int)
                                    == (spec_eval_node(nodes@, a_n as nat, env) as int)
                                        + (spec_eval_node(nodes@, b_n as nat, env) as int)
                            by {
                                lemma_eval_const_node(nodes@, a_n as nat, ca, env);
                                lemma_eval_const_node(nodes@, b_n as nat, cb, env);
                                lemma_eval_const_node(nodes@, s_n as nat, cs, env);
                            };
                        }
                        return Some(s_n);
                    }
                }
            }
        }
        if (s_n as usize) >= nodes.len() {
            return None;
        }
        let Some(nos) = novf_opt else { return None; };
        if (nos as usize) >= steps.len() {
            return None;
        }
        let novf_ok = match steps[nos as usize].out {
            Constraint::NoOverflowAdd { a, b } => (a == a_n && b == b_n) || (a == b_n && b == a_n),
            _ => false,
        };
        if !novf_ok {
            return None;
        }
        let is_add = match nodes[s_n as usize] {
            SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                (a == a_n && b == b_n) || (a == b_n && b == a_n),
            _ => false,
        };
        if !is_add {
            return None;
        }
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies (#[trigger] spec_eval_node(nodes@, s_n as nat, env) as int)
                    == (spec_eval_node(nodes@, a_n as nat, env) as int)
                        + (spec_eval_node(nodes@, b_n as nat, env) as int)
            by {
                assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
                let va = spec_eval_node(nodes@, a_n as nat, env);
                let vb = spec_eval_node(nodes@, b_n as nat, env);
                match nodes@[s_n as int] {
                    SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                        lemma_eval_alu_val_node(
                            nodes@, num_vars as int, s_n as nat, AluOp::Add, Width::W64, a, b, false, env,
                        );
                        if a == a_n {
                            lemma_alu_w64_val_props(va, vb);
                        } else {
                            lemma_alu_w64_val_props(vb, va);
                        }
                    }
                    _ => {}
                }
            };
        }
        Some(s_n)
    };
    let Some(eff_sub_end) = check_sum_bound(sub_off, sub_len, sub_end_node, sub_end_no_ovf_step) else {
        return false;
    };
    let Some(eff_sup_end) = check_sum_bound(sup_off, sup_len, sup_end_node, sup_end_no_ovf_step) else {
        return false;
    };
    if !check_nodes_ule_exec(nodes, steps, hi_ule_step, eff_sub_end, eff_sup_end) {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies (
                (spec_eval_node(nodes@, sup_off as nat, env) as int)
                    <= (spec_eval_node(nodes@, sub_off as nat, env) as int)
                && (spec_eval_node(nodes@, sub_off as nat, env) as int)
                    + (spec_eval_node(nodes@, sub_len as nat, env) as int)
                    <= (spec_eval_node(nodes@, sup_off as nat, env) as int)
                        + (#[trigger] spec_eval_node(nodes@, sup_len as nat, env) as int)
            )
        by {
            let _ = spec_eval_node(nodes@, sub_off as nat, env);
            let _ = spec_eval_node(nodes@, eff_sub_end as nat, env);
            let _ = spec_eval_node(nodes@, eff_sup_end as nat, env);
        };
    }
    true
}

// ============================================================================
// 3. `ReleasePointSpec` Checking (`check_release_val_source_exec`, `check_releases_at_rip_exec`)
// ============================================================================

/// Shared width-masking proof for packed 8-byte values with high zero bytes.
proof fn lemma_pack_width_mask(
    w: Width,
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
)
    requires
        w.spec_bytes() < 2 ==> b1 == 0u8,
        w.spec_bytes() < 4 ==> (b2 == 0u8 && b3 == 0u8),
        w.spec_bytes() < 8 ==> (b4 == 0u8 && b5 == 0u8 && b6 == 0u8 && b7 == 0u8),
    ensures
        (spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7) & spec_width_mask(w))
            == spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7),
{
    let v = spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7);
    match w {
        Width::W8 => {
            assert((v & 0xffu64) == v) by (bit_vector)
                requires
                    v == (
                        (b0 as u64)
                        | ((0u8 as u64) << 8u64)
                        | ((0u8 as u64) << 16u64)
                        | ((0u8 as u64) << 24u64)
                        | ((0u8 as u64) << 32u64)
                        | ((0u8 as u64) << 40u64)
                        | ((0u8 as u64) << 48u64)
                        | ((0u8 as u64) << 56u64)
                    );
        }
        Width::W16 => {
            assert((v & 0xffffu64) == v) by (bit_vector)
                requires
                    v == (
                        (b0 as u64)
                        | ((b1 as u64) << 8u64)
                        | ((0u8 as u64) << 16u64)
                        | ((0u8 as u64) << 24u64)
                        | ((0u8 as u64) << 32u64)
                        | ((0u8 as u64) << 40u64)
                        | ((0u8 as u64) << 48u64)
                        | ((0u8 as u64) << 56u64)
                    );
        }
        Width::W32 => {
            assert((v & 0xffff_ffffu64) == v) by (bit_vector)
                requires
                    v == (
                        (b0 as u64)
                        | ((b1 as u64) << 8u64)
                        | ((b2 as u64) << 16u64)
                        | ((b3 as u64) << 24u64)
                        | ((0u8 as u64) << 32u64)
                        | ((0u8 as u64) << 40u64)
                        | ((0u8 as u64) << 48u64)
                        | ((0u8 as u64) << 56u64)
                    );
        }
        Width::W64 => {
            assert((v & 0xffff_ffff_ffff_ffffu64) == v) by (bit_vector);
        }
    }
}

/// Returns `true` iff `nodes[n]` is guaranteed to already lie in `[0, spec_width_mask(w)]`,
/// so full `u64` equality `spec_eval_node(nodes, n, env) == val` follows from low-`w` bits.
fn check_node_fits_width_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    w: Width,
    n: u16,
    eq_step: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (n as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                (#[trigger] spec_eval_node(nodes@, n as nat, env) & spec_width_mask(w))
                    == spec_eval_node(nodes@, n as nat, env),
{
    if matches!(w, Width::W64) {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies (#[trigger] spec_eval_node(nodes@, n as nat, env) & spec_width_mask(w))
                    == spec_eval_node(nodes@, n as nat, env)
            by {
                let v = spec_eval_node(nodes@, n as nat, env);
                assert((v & 0xffff_ffff_ffff_ffffu64) == v) by (bit_vector);
            };
        }
        return true;
    }
    let mask: u64 = match w {
        Width::W8 => 0xffu64,
        Width::W16 => 0xffffu64,
        Width::W32 => 0xffff_ffffu64,
        Width::W64 => 0xffff_ffff_ffff_ffffu64,
    };
    if let Some(cv) = check_node_proves_const_exec(nodes, steps, eq_step, n) {
        if (cv & mask) == cv {
            return true;
        }
    }
    if let SymNode::PackBytes { b0, b1, b2, b3, b4, b5, b6, b7 } = nodes[n as usize] {
        let hi_zero = match w {
            Width::W8 =>
                matches!(b1, AbsBytePub::Const(0))
                && matches!(b2, AbsBytePub::Const(0))
                && matches!(b3, AbsBytePub::Const(0))
                && matches!(b4, AbsBytePub::Const(0))
                && matches!(b5, AbsBytePub::Const(0))
                && matches!(b6, AbsBytePub::Const(0))
                && matches!(b7, AbsBytePub::Const(0)),
            Width::W16 =>
                matches!(b2, AbsBytePub::Const(0))
                && matches!(b3, AbsBytePub::Const(0))
                && matches!(b4, AbsBytePub::Const(0))
                && matches!(b5, AbsBytePub::Const(0))
                && matches!(b6, AbsBytePub::Const(0))
                && matches!(b7, AbsBytePub::Const(0)),
            Width::W32 =>
                matches!(b4, AbsBytePub::Const(0))
                && matches!(b5, AbsBytePub::Const(0))
                && matches!(b6, AbsBytePub::Const(0))
                && matches!(b7, AbsBytePub::Const(0)),
            Width::W64 => true,
        };
        if hi_zero {
            proof {
                assert(spec_node_wf(nodes@[n as int], n as int, num_vars as int));
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies (#[trigger] spec_eval_node(nodes@, n as nat, env) & spec_width_mask(w))
                        == spec_eval_node(nodes@, n as nat, env)
                by {
                    reveal(spec_eval_node);
                    reveal(spec_eval_pack_bytes_u64);
                    let v = spec_eval_node(nodes@, n as nat, env);
                    let x0 = match b0 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < (n as nat) { spec_extract_byte(spec_eval_node(nodes@, node as nat, env), byte_idx as int) } else { 0u8 } };
                    let x1 = match b1 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < (n as nat) { spec_extract_byte(spec_eval_node(nodes@, node as nat, env), byte_idx as int) } else { 0u8 } };
                    let x2 = match b2 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < (n as nat) { spec_extract_byte(spec_eval_node(nodes@, node as nat, env), byte_idx as int) } else { 0u8 } };
                    let x3 = match b3 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < (n as nat) { spec_extract_byte(spec_eval_node(nodes@, node as nat, env), byte_idx as int) } else { 0u8 } };
                    let x4 = match b4 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < (n as nat) { spec_extract_byte(spec_eval_node(nodes@, node as nat, env), byte_idx as int) } else { 0u8 } };
                    let x5 = match b5 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < (n as nat) { spec_extract_byte(spec_eval_node(nodes@, node as nat, env), byte_idx as int) } else { 0u8 } };
                    let x6 = match b6 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < (n as nat) { spec_extract_byte(spec_eval_node(nodes@, node as nat, env), byte_idx as int) } else { 0u8 } };
                    let x7 = match b7 { AbsBytePub::Const(c) => c, AbsBytePub::SymByte { node, byte_idx } => if (node as nat) < (n as nat) { spec_extract_byte(spec_eval_node(nodes@, node as nat, env), byte_idx as int) } else { 0u8 } };
                    assert(v == spec_eval_pack_bytes_u64(x0, x1, x2, x3, x4, x5, x6, x7));
                    lemma_pack_width_mask(w, x0, x1, x2, x3, x4, x5, x6, x7);
                };
            }
            return true;
        }
    }
    false
}

proof fn lemma_read_reg_fits_width(regs: Seq<u8>, reg: u8, w: Width)
    requires
        reg < 16u8,
    ensures
        (spec_read_reg_concrete(regs, reg, w, true) & spec_width_mask(w))
            == spec_read_reg_concrete(regs, reg, w, true),
{
    reveal(spec_read_reg_concrete);
    let b0 = regs[spec_reg_byte_index(reg, w, true, 0)];
    let b1 = if w.spec_bytes() >= 2 { regs[(reg as int) * 8 + 1] } else { 0u8 };
    let b2 = if w.spec_bytes() >= 4 { regs[(reg as int) * 8 + 2] } else { 0u8 };
    let b3 = if w.spec_bytes() >= 4 { regs[(reg as int) * 8 + 3] } else { 0u8 };
    let b4 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 4] } else { 0u8 };
    let b5 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 5] } else { 0u8 };
    let b6 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 6] } else { 0u8 };
    let b7 = if w.spec_bytes() >= 8 { regs[(reg as int) * 8 + 7] } else { 0u8 };
    lemma_pack_width_mask(w, b0, b1, b2, b3, b4, b5, b6, b7);
}

/// Helper verifying `ReleaseValSource::StackAddr { disp }` evaluates to `nodes[target_node]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_release_stack_addr_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    regs: &[AbsByte; 128],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    disp: u32,
    target_node: u16,
    eq_step: Option<u16>,
    rsp_hint: Option<PubOpHint>,
    slot_mem: Option<MemAccessCert>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(regs@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
        (target_node as usize) < nodes.len(),
    ensures
        ok ==> (
            forall|env: PubEnv, param_env: Seq<u8>, s: SpecConcreteState, prs: Seq<PubMemRange>, rip_v: u64|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && #[trigger] rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, prs, env,
                            spec_instantiate_rel(
                                nodes@, regions@, regs@,
                                SymFlags {
                                    cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                                    zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
                                    df: AbsFlag::Secret, if_flag: AbsFlag::Secret,
                                },
                                rip_v,
                                overrides@.subrange(0, ov_len as int),
                                env,
                            ),
                        ),
                        param_env,
                        s,
                    )
                ==> spec_eval_release_val_source(s, ReleaseValSource::StackAddr { disp })
                        == Some(spec_eval_node(nodes@, target_node as nat, env))
        ),
{
    let Some(h_rsp) = rsp_hint else {
        return false;
    };
    let aw_rsp = read_reg_abs_exec(regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, h_rsp) {
        return false;
    }
    if disp == 0 {
        if !check_step_proves_eq(steps, eq_step, h_rsp.node, target_node) {
            return false;
        }
    } else {
        let Some(mc) = slot_mem else {
            return false;
        };
        if !check_node_is_offset64(
            nodes, num_vars, steps, h_rsp.node, disp as u64,
            mc.raw_addr_node, target_node, eq_step,
        ) {
            return false;
        }
    }
    let ovs_ghost = Ghost(overrides@.subrange(0, ov_len as int));
    proof {
        let sf_d = SymFlags {
            cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
            zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
            df: AbsFlag::Secret, if_flag: AbsFlag::Secret,
        };
        assert forall|env: PubEnv, param_env: Seq<u8>, s: SpecConcreteState, prs: Seq<PubMemRange>, rip_v: u64|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && #[trigger] rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, prs, env,
                        spec_instantiate_rel(nodes@, regions@, regs@, sf_d, rip_v, ovs_ghost@, env),
                    ),
                    param_env,
                    s,
                )
            implies spec_eval_release_val_source(s, ReleaseValSource::StackAddr { disp })
                == Some(spec_eval_node(nodes@, target_node as nat, env))
        by {
            let rel_b = spec_instantiate_rel(nodes@, regions@, regs@, sf_d, rip_v, ovs_ghost@, env);
            let rel_w = spec_with_pub_ranges(nodes@, regions@, prs, env, rel_b);
            let _ = spec_instantiate_word(nodes@, aw_rsp, env);
            lemma_read_reg_rel_sound(rel_w, param_env, s, 4u8, Width::W64, true);
            let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            if disp == 0 {
                if h_rsp.node != target_node {
                    assert(spec_eval_constraint(nodes@, steps@[eq_step.unwrap() as int].out, env));
                }
                assert((disp as u64) == 0u64);
                assert(rsp.wrapping_add(0u64) == rsp) by (bit_vector);
            }
        };
    }
    true
}

/// Verifies that a `ReleaseValSource` evaluates concretely to `nodes[target_node]` (and `Some`).
#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub fn check_release_val_source_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    regs: &[AbsByte; 128],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    src: ReleaseValSource,
    target_node: u16,
    eq_step: Option<u16>,
    rsp_hint: Option<PubOpHint>,
    slot_mem: Option<MemAccessCert>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(regs@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
    ensures
        ok ==> (
            (target_node as usize) < nodes.len()
            && (forall|env: PubEnv, param_env: Seq<u8>, s: SpecConcreteState, prs: Seq<PubMemRange>, rip_v: u64|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && #[trigger] rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, prs, env,
                            spec_instantiate_rel(
                                nodes@, regions@, regs@,
                                SymFlags {
                                    cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                                    zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
                                    df: AbsFlag::Secret, if_flag: AbsFlag::Secret,
                                },
                                rip_v,
                                overrides@.subrange(0, ov_len as int),
                                env,
                            ),
                        ),
                        param_env,
                        s,
                    )
                ==> spec_eval_release_val_source(s, src)
                        == Some(spec_eval_node(nodes@, target_node as nat, env)))
        ),
{
    if (target_node as usize) >= nodes.len() {
        return false;
    }
    let ovs_ghost = Ghost(overrides@.subrange(0, ov_len as int));
    match src {
        ReleaseValSource::Const(c) => {
            let Some(cv) = check_node_proves_const_exec(nodes, steps, eq_step, target_node) else {
                return false;
            };
            if cv != c {
                return false;
            }
            true
        }
        ReleaseValSource::Reg { reg, width } => {
            if reg >= 16 {
                return false;
            }
            let aw = read_reg_abs_exec(regs, reg, width, true, Ghost(nodes@.len() as int));
            if !check_word_pub_masked(nodes, num_vars, steps, aw, width, PubOpHint { node: target_node, eq_step }) {
                return false;
            }
            if !check_node_fits_width_exec(nodes, num_vars, steps, width, target_node, eq_step) {
                return false;
            }
            proof {
                let sf_d = SymFlags {
                    cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                    zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
                    df: AbsFlag::Secret, if_flag: AbsFlag::Secret,
                };
                assert forall|env: PubEnv, param_env: Seq<u8>, s: SpecConcreteState, prs: Seq<PubMemRange>, rip_v: u64|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && #[trigger] rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, prs, env,
                                spec_instantiate_rel(nodes@, regions@, regs@, sf_d, rip_v, ovs_ghost@, env),
                            ),
                            param_env,
                            s,
                        )
                    implies spec_eval_release_val_source(s, src)
                        == Some(spec_eval_node(nodes@, target_node as nat, env))
                by {
                    let rel_b = spec_instantiate_rel(nodes@, regions@, regs@, sf_d, rip_v, ovs_ghost@, env);
                    let rel_w = spec_with_pub_ranges(nodes@, regions@, prs, env, rel_b);
                    let _ = spec_instantiate_word(nodes@, aw, env);
                    lemma_read_reg_rel_sound(rel_w, param_env, s, reg, width, true);
                    lemma_read_reg_fits_width(s.regs, reg, width);
                    let val = spec_read_reg_concrete(s.regs, reg, width, true);
                    let vn = spec_eval_node(nodes@, target_node as nat, env);
                    assert(val == (val & spec_width_mask(width)));
                    assert(vn == (vn & spec_width_mask(width)));
                };
            }
            true
        }
        ReleaseValSource::StackSlot { disp, width } => {
            let (Some(h_rsp), Some(mc)) = (rsp_hint, slot_mem) else {
                return false;
            };
            let aw_rsp = read_reg_abs_exec(regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
            if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, h_rsp) {
                return false;
            }
            if (mc.addr_node as usize) >= nodes.len() {
                return false;
            }
            let addr_ok = if disp == 0 {
                check_step_proves_eq(steps, mc.addr_eq_step, h_rsp.node, mc.addr_node)
            } else {
                check_node_is_offset64(
                    nodes, num_vars, steps, h_rsp.node, disp as u64,
                    mc.raw_addr_node, mc.addr_node, mc.addr_eq_step,
                )
            };
            if !addr_ok {
                return false;
            }
            if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, width, &mc) {
                return false;
            }
            let Some(c_off) = mc.const_off else { return false; };
            let r_idx = mc.region_idx;
            let reg = regions[r_idx as usize];
            if !region_uses_overrides_exec(reg.kind) || reg.is_dma {
                return false;
            }
            let wb = width.byte_len();
            if c_off > u32::MAX - (wb as u32) {
                return false;
            }
            let b0 = lookup_override_abs_exec(overrides, ov_len, r_idx, c_off);
            let b1 = if wb >= 2 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 1) } else { AbsByte::Const(0) };
            let b2 = if wb >= 4 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 2) } else { AbsByte::Const(0) };
            let b3 = if wb >= 4 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 3) } else { AbsByte::Const(0) };
            let b4 = if wb >= 8 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 4) } else { AbsByte::Const(0) };
            let b5 = if wb >= 8 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 5) } else { AbsByte::Const(0) };
            let b6 = if wb >= 8 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 6) } else { AbsByte::Const(0) };
            let b7 = if wb >= 8 { lookup_override_abs_exec(overrides, ov_len, r_idx, c_off + 7) } else { AbsByte::Const(0) };
            let aw_mem = AbsWord { bytes: [b0, b1, b2, b3, b4, b5, b6, b7] };
            proof {
                lemma_lookup_override_wf(ovs_ghost@, regions@.len() as int, nodes@.len() as int, r_idx, c_off as int);
                if wb >= 2 { lemma_lookup_override_wf(ovs_ghost@, regions@.len() as int, nodes@.len() as int, r_idx, (c_off + 1) as int); }
                if wb >= 4 {
                    lemma_lookup_override_wf(ovs_ghost@, regions@.len() as int, nodes@.len() as int, r_idx, (c_off + 2) as int);
                    lemma_lookup_override_wf(ovs_ghost@, regions@.len() as int, nodes@.len() as int, r_idx, (c_off + 3) as int);
                }
                if wb >= 8 {
                    lemma_lookup_override_wf(ovs_ghost@, regions@.len() as int, nodes@.len() as int, r_idx, (c_off + 4) as int);
                    lemma_lookup_override_wf(ovs_ghost@, regions@.len() as int, nodes@.len() as int, r_idx, (c_off + 5) as int);
                    lemma_lookup_override_wf(ovs_ghost@, regions@.len() as int, nodes@.len() as int, r_idx, (c_off + 6) as int);
                    lemma_lookup_override_wf(ovs_ghost@, regions@.len() as int, nodes@.len() as int, r_idx, (c_off + 7) as int);
                }
            }
            if !check_word_pub_masked(nodes, num_vars, steps, aw_mem, width, PubOpHint { node: target_node, eq_step }) {
                return false;
            }
            if !check_node_fits_width_exec(nodes, num_vars, steps, width, target_node, eq_step) {
                return false;
            }
            proof {
                let sf_d = SymFlags {
                    cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                    zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
                    df: AbsFlag::Secret, if_flag: AbsFlag::Secret,
                };
                assert(spec_region_wf(reg, nodes@.len() as int));
                assert forall|env: PubEnv, param_env: Seq<u8>, s: SpecConcreteState, prs: Seq<PubMemRange>, rip_v: u64|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && #[trigger] rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, prs, env,
                                spec_instantiate_rel(nodes@, regions@, regs@, sf_d, rip_v, ovs_ghost@, env),
                            ),
                            param_env,
                            s,
                        )
                    implies spec_eval_release_val_source(s, src)
                        == Some(spec_eval_node(nodes@, target_node as nat, env))
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, width, mc, env));
                    let rel_b = spec_instantiate_rel(nodes@, regions@, regs@, sf_d, rip_v, ovs_ghost@, env);
                    let rel_w = spec_with_pub_ranges(nodes@, regions@, prs, env, rel_b);
                    let _ = spec_instantiate_word(nodes@, aw_rsp, env);
                    lemma_read_reg_rel_sound(rel_w, param_env, s, 4u8, Width::W64, true);
                    let rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    if disp == 0 {
                        if h_rsp.node != mc.addr_node {
                            assert(spec_eval_constraint(nodes@, steps@[mc.addr_eq_step.unwrap() as int].out, env));
                        }
                        assert((disp as u64) == 0u64);
                        assert(rsp.wrapping_add(0u64) == rsp) by (bit_vector);
                    }
                    assert(ea == rsp.wrapping_add(disp as u64));
                    let _ = spec_instantiate_word(nodes@, aw_mem, env);
                    reveal(spec_word_to_public);
                    assert forall|k: int| 0 <= k < width.spec_bytes() implies
                        spec_scan_region_byte(nodes@, regions@, ovs_ghost@, env, #[trigger] ((ea + k) as u64), 0)
                            == spec_instantiate_word(nodes@, aw_mem, env).bytes[k]
                    by {
                        let ak = (ea + k) as u64;
                        let rbase = spec_region_base(nodes@, reg, env);
                        assert(spec_region_contains(rbase, spec_region_len(nodes@, reg, env), ak));
                        lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, ovs_ghost@, env, r_idx as int, ak, 0);
                        lemma_all_u64_contains(ak);
                        assert(rel_b.mem_readable[ak]);
                        assert((ak as int) - (rbase as int) == (c_off as int) + k);
                        if k == 0 {
                            assert(aw_mem.bytes[k] == spec_lookup_override_abs(ovs_ghost@, r_idx, (c_off as int) + k));
                        } else if k == 1 {
                            assert(aw_mem.bytes[k] == spec_lookup_override_abs(ovs_ghost@, r_idx, (c_off as int) + k));
                        } else if k == 2 {
                            assert(aw_mem.bytes[k] == spec_lookup_override_abs(ovs_ghost@, r_idx, (c_off as int) + k));
                        } else if k == 3 {
                            assert(aw_mem.bytes[k] == spec_lookup_override_abs(ovs_ghost@, r_idx, (c_off as int) + k));
                        } else if k == 4 {
                            assert(aw_mem.bytes[k] == spec_lookup_override_abs(ovs_ghost@, r_idx, (c_off as int) + k));
                        } else if k == 5 {
                            assert(aw_mem.bytes[k] == spec_lookup_override_abs(ovs_ghost@, r_idx, (c_off as int) + k));
                        } else if k == 6 {
                            assert(aw_mem.bytes[k] == spec_lookup_override_abs(ovs_ghost@, r_idx, (c_off as int) + k));
                        } else {
                            assert(aw_mem.bytes[k] == spec_lookup_override_abs(ovs_ghost@, r_idx, (c_off as int) + k));
                        }
                        lemma_lookup_override_opt_vs_abs(ovs_ghost@, r_idx, (c_off as int) + k);
                        assert(spec_lookup_override_opt(ovs_ghost@, r_idx, (c_off as int) + k) == Some(aw_mem.bytes[k]));
                    };
                    let sw_mem = spec_instantiate_word(nodes@, aw_mem, env);
                    let pub_w = spec_word_to_public(sw_mem, width).unwrap();
                    reveal(spec_word_to_public);
                    let b0 = match sw_mem.bytes[0] { SecByte::Public(x) => x, _ => 0u8 };
                    let b1 = if width.spec_bytes() >= 2 { match sw_mem.bytes[1] { SecByte::Public(x) => x, _ => 0u8 } } else { 0u8 };
                    let b2 = if width.spec_bytes() >= 4 { match sw_mem.bytes[2] { SecByte::Public(x) => x, _ => 0u8 } } else { 0u8 };
                    let b3 = if width.spec_bytes() >= 4 { match sw_mem.bytes[3] { SecByte::Public(x) => x, _ => 0u8 } } else { 0u8 };
                    let b4 = if width.spec_bytes() >= 8 { match sw_mem.bytes[4] { SecByte::Public(x) => x, _ => 0u8 } } else { 0u8 };
                    let b5 = if width.spec_bytes() >= 8 { match sw_mem.bytes[5] { SecByte::Public(x) => x, _ => 0u8 } } else { 0u8 };
                    let b6 = if width.spec_bytes() >= 8 { match sw_mem.bytes[6] { SecByte::Public(x) => x, _ => 0u8 } } else { 0u8 };
                    let b7 = if width.spec_bytes() >= 8 { match sw_mem.bytes[7] { SecByte::Public(x) => x, _ => 0u8 } } else { 0u8 };
                    assert(pub_w == spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7));
                    lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);
                    assert forall|k: int| 0 <= k < width.spec_bytes() implies
                        s.mem_readable[(ea + k) as u64]
                        && s.mem[(ea + k) as u64] == spec_extract_byte(pub_w, k)
                    by {
                        let ak = (ea + k) as u64;
                        lemma_all_u64_contains(ak);
                        assert(rel_b.mem_readable[ak] && rel_w.mem_readable[ak]);
                        assert(rel_b.mem[ak] == spec_scan_region_byte(nodes@, regions@, ovs_ghost@, env, ak, 0));
                        assert(rel_b.mem[ak] == sw_mem.bytes[k]);
                        if k == 0 {
                            assert(sw_mem.bytes[0] == SecByte::Public(b0));
                            assert(b0 == spec_extract_byte(pub_w, 0));
                        } else if k == 1 {
                            assert(sw_mem.bytes[1] == SecByte::Public(b1));
                            assert(b1 == spec_extract_byte(pub_w, 1));
                        } else if k == 2 {
                            assert(sw_mem.bytes[2] == SecByte::Public(b2));
                            assert(b2 == spec_extract_byte(pub_w, 2));
                        } else if k == 3 {
                            assert(sw_mem.bytes[3] == SecByte::Public(b3));
                            assert(b3 == spec_extract_byte(pub_w, 3));
                        } else if k == 4 {
                            assert(sw_mem.bytes[4] == SecByte::Public(b4));
                            assert(b4 == spec_extract_byte(pub_w, 4));
                        } else if k == 5 {
                            assert(sw_mem.bytes[5] == SecByte::Public(b5));
                            assert(b5 == spec_extract_byte(pub_w, 5));
                        } else if k == 6 {
                            assert(sw_mem.bytes[6] == SecByte::Public(b6));
                            assert(b6 == spec_extract_byte(pub_w, 6));
                        } else {
                            assert(sw_mem.bytes[7] == SecByte::Public(b7));
                            assert(b7 == spec_extract_byte(pub_w, 7));
                        }
                        lemma_with_pub_ranges_subsumes_base(nodes@, regions@, prs, env, rel_b);
                        assert(sec_byte_subsumes(rel_b.mem[ak], rel_w.mem[ak]));
                        assert(rel_w.mem[ak] == SecByte::Public(spec_extract_byte(pub_w, k)));
                        assert(sec_byte_matches(rel_w.mem[ak], param_env, s.mem[ak]));
                    };
                    reveal(spec_read_mem_concrete);
                    let rmem = spec_read_mem_concrete(s, ea, width).unwrap();
                    assert(rmem == pub_w) by {
                        lemma_extract_pack_roundtrip_u64(pub_w);
                    };
                    let vn = spec_eval_node(nodes@, target_node as nat, env);
                    assert(rmem == (rmem & spec_width_mask(width))) by {
                        lemma_pack_width_mask(
                            width,
                            s.mem[ea],
                            if width.spec_bytes() >= 2 { s.mem[(ea + 1) as u64] } else { 0u8 },
                            if width.spec_bytes() >= 4 { s.mem[(ea + 2) as u64] } else { 0u8 },
                            if width.spec_bytes() >= 4 { s.mem[(ea + 3) as u64] } else { 0u8 },
                            if width.spec_bytes() >= 8 { s.mem[(ea + 4) as u64] } else { 0u8 },
                            if width.spec_bytes() >= 8 { s.mem[(ea + 5) as u64] } else { 0u8 },
                            if width.spec_bytes() >= 8 { s.mem[(ea + 6) as u64] } else { 0u8 },
                            if width.spec_bytes() >= 8 { s.mem[(ea + 7) as u64] } else { 0u8 },
                        );
                    };
                    assert((rmem & spec_width_mask(width)) == (pub_w & spec_width_mask(width)));
                    assert(vn == (vn & spec_width_mask(width)));
                };
            }
            true
        }
        ReleaseValSource::StackAddr { disp } => {
            check_release_stack_addr_exec(
                nodes, num_vars, regions, steps, rdata_base, rdata,
                regs, overrides, ov_len, disp, target_node, eq_step, rsp_hint, slot_mem,
            )
        }
    }
}

/// Extracts concrete register values released by `ReleaseWitness::Reg` entries in witness order.
pub open spec fn spec_release_reg_vals(
    rps: Seq<ReleasePointSpec>,
    witnesses: Seq<ReleaseWitness>,
    s: SpecConcreteState,
) -> Seq<u64>
    decreases witnesses.len(),
{
    if witnesses.len() == 0 {
        Seq::empty()
    } else {
        let prefix = spec_release_reg_vals(rps, witnesses.drop_last(), s);
        match witnesses[witnesses.len() - 1] {
            ReleaseWitness::Reg { rp_idx, .. } => {
                if (rp_idx as int) < rps.len() {
                    match rps[rp_idx as int].what {
                        ReleaseWhat::Reg { reg, width } => prefix.push(spec_read_reg_concrete(s.regs, reg, width, true)),
                        _ => prefix,
                    }
                } else {
                    prefix
                }
            }
            ReleaseWitness::MemSlice { .. } => prefix,
        }
    }
}

/// Updates `env.rw_pub_mem[a]` with `s1.mem[a]` ONLY at secret addresses newly promoted into
/// `new_prs \setminus old_prs`, leaving all other addresses intact.
pub open spec fn spec_bind_releases_rw_pub_mem(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    old_prs: Seq<PubMemRange>,
    new_prs: Seq<PubMemRange>,
    env: PubEnv,
    rel_mem: Map<u64, SecByte>,
    s1: SpecConcreteState,
) -> PubEnv {
    PubEnv {
        rw_pub_mem: Map::new(
            spec_all_u64_set(),
            |a: u64| if rel_mem[a] == SecByte::Secret
                && !spec_addr_in_pub_ranges(nodes, regions, old_prs, env, a)
                && spec_addr_in_pub_ranges(nodes, regions, new_prs, env, a)
            {
                s1.mem[a]
            } else {
                env.rw_pub_mem[a]
            },
        ),
        ..env
    }
}

pub open spec fn spec_rel_witnesses_ordered_ok(
    rps: Seq<ReleasePointSpec>,
    witnesses: Seq<ReleaseWitness>,
    rip: u64,
    rp_count: int,
    w_pos: int,
) -> bool {
    0 <= rp_count && rp_count <= rps.len()
        && 0 <= w_pos && w_pos <= witnesses.len()
        && spec_count_releases_at_rip(rps.subrange(0, rp_count), rip) == (w_pos as nat)
        && (forall|k: int| 0 <= k < w_pos ==> ({
            let w = #[trigger] witnesses[k];
            let ri = match w {
                ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
            };
            0 <= ri && ri < rp_count
                && rps[ri].rip == rip
                && spec_count_releases_at_rip(rps.subrange(0, ri), rip) == (k as nat)
                && match w {
                    ReleaseWitness::Reg { .. } => match rps[ri].what { ReleaseWhat::Reg { .. } => true, _ => false },
                    ReleaseWitness::MemSlice { .. } => match rps[ri].what { ReleaseWhat::MemSlice { .. } => true, _ => false },
                }
        }))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(70)]
proof fn lemma_m3_release_reg_step(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    cur_prs: Seq<PubMemRange>,
    old_core: SymCoreState,
    pre_core: SymCoreState,
    core: SymCoreState,
    rps: Seq<ReleasePointSpec>,
    w_pref: Seq<ReleaseWitness>,
    w_next: Seq<ReleaseWitness>,
    rp_idx: u16,
    reg: u8,
    width: Width,
    var_node: u16,
    fv: u16,
    base_idx: int,
    nb: int,
    env_v: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    pre_len: int,
    old_cur_var: u16,
    cur_var: u16,
)
    requires
        spec_abs_regs_wf(pre_core.regs@, nodes.len() as int),
        spec_abs_regs_wf(core.regs@, nodes.len() as int),
        0 <= (rp_idx as int) < rps.len(),
        rps[rp_idx as int].rip == pre_core.rip,
        rps[rp_idx as int].what == (ReleaseWhat::Reg { reg, width }),
        reg < 16u8,
        base_idx == (reg as int) * 8,
        nb == width.spec_bytes(),
        (var_node as nat) < nodes.len(),
        nodes[var_node as int] == SymNode::Var(fv),
        w_next.len() == w_pref.len() + 1,
        w_next.drop_last() =~= w_pref,
        w_next[w_pref.len() as int] == (ReleaseWitness::Reg { rp_idx, var_node }),
        pre_core.flags == old_core.flags,
        pre_core.rip == old_core.rip,
        core.flags == pre_core.flags,
        core.rip == pre_core.rip,
        pre_core.regs@.len() == 128 && core.regs@.len() == 128,
        forall|m: int| 0 <= m < 128 ==> (
            if base_idx <= m && m < base_idx + nb {
                #[trigger] core.regs@[m] == (AbsByte::PubExpr { node: var_node, byte_idx: (m - base_idx) as u8 })
            } else {
                core.regs@[m] == pre_core.regs@[m]
            }
        ),
        s1.rip == old_core.rip && s2.rip == old_core.rip,
        0 <= pre_len,
        (fv as int) == (old_cur_var as int) + pre_len,
        (cur_var as int) == (fv as int) + 1,
        env_v.vars.len() >= (cur_var as nat),
        spec_release_reg_vals(rps, w_pref, s1).len() == (pre_len as nat),
        forall|t: int| 0 <= t < ((cur_var as int) - (old_cur_var as int)) ==>
            #[trigger] env_v.vars[(old_cur_var as int) + t]
                == spec_release_reg_vals(rps, w_next, s1)[t],
        ({
            let rel_pre_v = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v);
            let env_mid = spec_bind_releases_rw_pub_mem(nodes, regions, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
            let rel_pre_mid = spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_mid);
            let rel_w_pre = spec_with_pub_ranges(nodes, regions, cur_prs, env_mid, rel_pre_mid);
            rel_matches(rel_w_pre, param_env1, s1)
                && (forall|k: int| 0 <= k < w_pref.len() ==> ({
                    let wk = #[trigger] w_pref[k];
                    let ri = match wk {
                        ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                        ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
                    };
                    spec_eval_one_release(s1, rps[ri]).is_some()
                }))
                && ((forall|k: int| 0 <= k < w_pref.len() ==> ({
                        let wk = #[trigger] w_pref[k];
                        let ri = match wk {
                            ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                            ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
                        };
                        spec_eval_one_release(s1, rps[ri]) == spec_eval_one_release(s2, rps[ri])
                    }))
                    ==> rel_matches(rel_w_pre, param_env2, s2))
        }),
    ensures
        ({
            let rel_pre_v = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v);
            let env_mid = spec_bind_releases_rw_pub_mem(nodes, regions, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
            let rel_cur = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_mid);
            let rel_w_cur = spec_with_pub_ranges(nodes, regions, cur_prs, env_mid, rel_cur);
            rel_matches(rel_w_cur, param_env1, s1)
                && (forall|m: int| 0 <= m < w_next.len() ==> ({
                    let wm = #[trigger] w_next[m];
                    let ri = match wm {
                        ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                        ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
                    };
                    spec_eval_one_release(s1, rps[ri]).is_some()
                }))
                && ((forall|m: int| 0 <= m < w_next.len() ==> ({
                        let wm = #[trigger] w_next[m];
                        let ri = match wm {
                            ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                            ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
                        };
                        spec_eval_one_release(s1, rps[ri]) == spec_eval_one_release(s2, rps[ri])
                    }))
                    ==> rel_matches(rel_w_cur, param_env2, s2))
        }),
{
    let rp = rps[rp_idx as int];
    let rel_pre_v = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v);
    let env_mid = spec_bind_releases_rw_pub_mem(nodes, regions, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
    let rel_pre_mid = spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_mid);
    let rel_cur = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_mid);
    let rel_w_cur = spec_with_pub_ranges(nodes, regions, cur_prs, env_mid, rel_cur);
    let rel_w_pre = spec_with_pub_ranges(nodes, regions, cur_prs, env_mid, rel_pre_mid);
    assert(spec_release_reg_vals(rps, w_next, s1)
        == spec_release_reg_vals(rps, w_pref, s1).push(spec_read_reg_concrete(s1.regs, reg, width, true)));
    assert(spec_eval_one_release(s1, rp).is_some());
    assert(env_mid.vars == env_v.vars);
    assert(env_v.vars[fv as int] == spec_release_reg_vals(rps, w_next, s1)[pre_len]);
    let v1 = spec_read_reg_concrete(s1.regs, reg, width, true);
    assert(env_mid.vars[fv as int] == v1);
    lemma_eval_var_node(nodes, var_node as nat, fv, env_mid);
    reveal(spec_read_reg_concrete);
    lemma_pack_extract_roundtrip(
        s1.regs[spec_reg_byte_index(reg, width, true, 0)],
        if width.spec_bytes() >= 2 { s1.regs[(reg as int) * 8 + 1] } else { 0u8 },
        if width.spec_bytes() >= 4 { s1.regs[(reg as int) * 8 + 2] } else { 0u8 },
        if width.spec_bytes() >= 4 { s1.regs[(reg as int) * 8 + 3] } else { 0u8 },
        if width.spec_bytes() >= 8 { s1.regs[(reg as int) * 8 + 4] } else { 0u8 },
        if width.spec_bytes() >= 8 { s1.regs[(reg as int) * 8 + 5] } else { 0u8 },
        if width.spec_bytes() >= 8 { s1.regs[(reg as int) * 8 + 6] } else { 0u8 },
        if width.spec_bytes() >= 8 { s1.regs[(reg as int) * 8 + 7] } else { 0u8 },
    );
    assert forall|m: int| 0 <= m < 128 implies
        sec_byte_matches(#[trigger] rel_w_cur.regs[m], param_env1, s1.regs[m])
    by {
        if base_idx <= m && m < base_idx + nb {
            let bk = m - base_idx;
            assert(bk < width.spec_bytes());
        } else {
            assert(rel_w_cur.regs[m] == rel_w_pre.regs[m]);
        }
    };
    assert(rel_w_cur.mem =~= rel_w_pre.mem);
    assert(rel_w_cur.mem_readable =~= rel_w_pre.mem_readable);
    assert(rel_w_cur.mem_writable =~= rel_w_pre.mem_writable);
    assert(rel_w_cur.mem_sink =~= rel_w_pre.mem_sink);
    assert(rel_w_cur.mem_dma =~= rel_w_pre.mem_dma);
    assert(rel_matches(rel_w_cur, param_env1, s1));
    assert forall|m: int| 0 <= m < w_next.len() implies ({
        let wm = #[trigger] w_next[m];
        let ri = match wm {
            ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
            ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
        };
        spec_eval_one_release(s1, rps[ri]).is_some()
    }) by {
        if m < w_pref.len() {
            assert(w_pref[m] == w_next[m]);
        }
    };

    if forall|m: int| 0 <= m < w_next.len() ==> ({
        let wm = #[trigger] w_next[m];
        let ri = match wm {
            ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
            ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
        };
        spec_eval_one_release(s1, rps[ri]) == spec_eval_one_release(s2, rps[ri])
    }) {
        assert forall|m: int| 0 <= m < w_pref.len() implies ({
            let wm = #[trigger] w_pref[m];
            let ri = match wm {
                ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
            };
            spec_eval_one_release(s1, rps[ri]) == spec_eval_one_release(s2, rps[ri])
        }) by {
            assert(w_pref[m] == w_next[m]);
        };
        assert(rel_matches(rel_w_pre, param_env2, s2));
        let idx_last = w_pref.len() as int;
        assert(w_next[idx_last] == (ReleaseWitness::Reg { rp_idx, var_node }));
        assert(spec_eval_one_release(s1, rp) == spec_eval_one_release(s2, rp));
        let rv1 = spec_eval_one_release(s1, rp).unwrap();
        let rv2 = spec_eval_one_release(s2, rp).unwrap();
        let v2 = spec_read_reg_concrete(s2.regs, reg, width, true);
        lemma_pack_extract_roundtrip(
            s2.regs[spec_reg_byte_index(reg, width, true, 0)],
            if width.spec_bytes() >= 2 { s2.regs[(reg as int) * 8 + 1] } else { 0u8 },
            if width.spec_bytes() >= 4 { s2.regs[(reg as int) * 8 + 2] } else { 0u8 },
            if width.spec_bytes() >= 4 { s2.regs[(reg as int) * 8 + 3] } else { 0u8 },
            if width.spec_bytes() >= 8 { s2.regs[(reg as int) * 8 + 4] } else { 0u8 },
            if width.spec_bytes() >= 8 { s2.regs[(reg as int) * 8 + 5] } else { 0u8 },
            if width.spec_bytes() >= 8 { s2.regs[(reg as int) * 8 + 6] } else { 0u8 },
            if width.spec_bytes() >= 8 { s2.regs[(reg as int) * 8 + 7] } else { 0u8 },
        );
        assert forall|m: int| 0 <= m < 128 implies
            sec_byte_matches(#[trigger] rel_w_cur.regs[m], param_env2, s2.regs[m])
        by {
            if base_idx <= m && m < base_idx + nb {
                let bk = m - base_idx;
                assert(bk < width.spec_bytes());
                assert(rv1.bytes[bk] == spec_extract_byte(v1, bk));
                assert(rv2.bytes[bk] == spec_extract_byte(v2, bk));
                assert(rv1.bytes[bk] == rv2.bytes[bk]);
                assert(s2.regs[m] == spec_extract_byte(v1, bk));
            } else {
                assert(rel_w_cur.regs[m] == rel_w_pre.regs[m]);
            }
        };
        assert(rel_matches(rel_w_cur, param_env2, s2));
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m3_release_memslice_byte_eq(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    pre_prs: Seq<PubMemRange>,
    cur_prs: Seq<PubMemRange>,
    new_pr: PubMemRange,
    old_core: SymCoreState,
    core: SymCoreState,
    env_v: PubEnv,
    env_prev: PubEnv,
    env_mid: PubEnv,
    s1: SpecConcreteState,
    a: u64,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_pub_range_wf(new_pr, regions, nodes.len() as int),
        spec_pub_ranges_wf(old_prs, regions, nodes.len() as int),
        spec_pub_ranges_wf(pre_prs, regions, nodes.len() as int),
        old_prs.len() <= pre_prs.len(),
        pre_prs.subrange(0, old_prs.len() as int) == old_prs,
        cur_prs == pre_prs.push(new_pr),
        cur_prs.drop_last() =~= pre_prs,
        env_prev == spec_bind_releases_rw_pub_mem(
            nodes, regions, old_prs, pre_prs, env_v,
            spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v).mem,
            s1,
        ),
        env_mid == spec_bind_releases_rw_pub_mem(
            nodes, regions, old_prs, cur_prs, env_v,
            spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v).mem,
            s1,
        ),
        env_prev.vars == env_v.vars && env_prev.pub_mem == env_v.pub_mem,
        env_mid.vars == env_v.vars && env_mid.pub_mem == env_v.pub_mem,
    ensures
        ({
            let rel_pre_v = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v);
            let rel_prev = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_prev);
            let rel_w_prev = spec_with_pub_ranges(nodes, regions, pre_prs, env_prev, rel_prev);
            let rel_cur = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_mid);
            let rel_w_cur = spec_with_pub_ranges(nodes, regions, cur_prs, env_mid, rel_cur);
            rel_w_cur.mem[a] == rel_w_prev.mem[a]
                || (rel_w_cur.mem[a] == SecByte::Public(s1.mem[a])
                    && rel_pre_v.mem[a] == SecByte::Secret
                    && spec_addr_in_pub_range(nodes, regions, new_pr, env_v, a))
        }),
{
    let rel_pre_v = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v);
    let rel_prev = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_prev);
    let rel_w_prev = spec_with_pub_ranges(nodes, regions, pre_prs, env_prev, rel_prev);
    let rel_cur = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_mid);
    let rel_w_cur = spec_with_pub_ranges(nodes, regions, cur_prs, env_mid, rel_cur);
    lemma_all_u64_contains(a);
    lemma_scan_region_byte_rw_pointwise(nodes, regions, ovs, env_v, env_mid, a, 0);
    lemma_scan_region_byte_rw_pointwise(nodes, regions, ovs, env_v, env_prev, a, 0);
    assert(rel_cur.mem[a] == rel_pre_v.mem[a]);
    assert(rel_prev.mem[a] == rel_pre_v.mem[a]);
    lemma_addr_in_pub_ranges_same_sym(nodes, regions, pre_prs, env_mid, env_prev, a);
    lemma_addr_in_pub_ranges_same_sym(nodes, regions, cur_prs, env_mid, env_v, a);
    lemma_addr_in_pub_ranges_same_sym(nodes, regions, pre_prs, env_prev, env_v, a);
    assert(rel_w_cur.mem[a] == rel_w_prev.mem[a]
        || (rel_w_cur.mem[a] == SecByte::Public(s1.mem[a])
            && rel_pre_v.mem[a] == SecByte::Secret
            && spec_addr_in_pub_range(nodes, regions, new_pr, env_v, a)))
    by {
        reveal(spec_addr_in_pub_ranges);
        if rel_cur.mem[a] == SecByte::Secret && spec_addr_in_pub_ranges(nodes, regions, cur_prs, env_mid, a) {
            if spec_addr_in_pub_ranges(nodes, regions, pre_prs, env_prev, a) {
                assert(rel_w_cur.mem[a] == rel_w_prev.mem[a]);
            } else {
                assert(spec_addr_in_pub_ranges(nodes, regions, cur_prs, env_v, a));
                let idx_j = choose|j: int| 0 <= j < cur_prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] cur_prs[j], env_v, a);
                if idx_j < pre_prs.len() {
                    assert(cur_prs[idx_j] == pre_prs[idx_j]);
                    assert(spec_addr_in_pub_ranges(nodes, regions, pre_prs, env_v, a));
                    assert(false);
                }
                assert(cur_prs[idx_j] == new_pr);
                assert(spec_addr_in_pub_range(nodes, regions, new_pr, env_v, a));
                if spec_addr_in_pub_ranges(nodes, regions, old_prs, env_v, a) {
                    let idx_o = choose|k: int| 0 <= k < old_prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] old_prs[k], env_v, a);
                    assert(pre_prs[idx_o] == old_prs[idx_o]);
                    assert(spec_addr_in_pub_ranges(nodes, regions, pre_prs, env_v, a));
                    assert(false);
                }
                assert(rel_pre_v.mem[a] == SecByte::Secret);
                assert(rel_w_cur.mem[a] == SecByte::Public(s1.mem[a]));
            }
        } else {
            if rel_prev.mem[a] == SecByte::Secret && spec_addr_in_pub_ranges(nodes, regions, pre_prs, env_prev, a) {
                assert(spec_addr_in_pub_ranges(nodes, regions, pre_prs, env_mid, a));
                let idx_j = choose|j: int| 0 <= j < pre_prs.len() && spec_addr_in_pub_range(nodes, regions, #[trigger] pre_prs[j], env_mid, a);
                assert(cur_prs[idx_j] == pre_prs[idx_j]);
                assert(spec_addr_in_pub_ranges(nodes, regions, cur_prs, env_mid, a));
                assert(false);
            }
            assert(rel_w_cur.mem[a] == rel_w_prev.mem[a]);
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
proof fn lemma_m3_release_memslice_step(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    pre_prs: Seq<PubMemRange>,
    cur_prs: Seq<PubMemRange>,
    new_pr: PubMemRange,
    old_core: SymCoreState,
    core: SymCoreState,
    rps: Seq<ReleasePointSpec>,
    w_pref: Seq<ReleaseWitness>,
    w_next: Seq<ReleaseWitness>,
    rp_idx: u16,
    region_idx: u8,
    ptr_src: ReleaseValSource,
    len_src: ReleaseValSource,
    max_len: u64,
    ptr_node: u16,
    off_node: u16,
    len_node: u16,
    env_v: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_abs_regs_wf(core.regs@, nodes.len() as int),
        spec_sym_flags_wf(core.flags, nodes.len() as int),
        0 <= (region_idx as int) < regions.len(),
        (ptr_node as nat) < nodes.len(),
        (off_node as nat) < nodes.len(),
        (len_node as nat) < nodes.len(),
        new_pr == (PubMemRange { region_idx, off_node, len_node }),
        spec_pub_range_wf(new_pr, regions, nodes.len() as int),
        spec_pub_ranges_wf(old_prs, regions, nodes.len() as int),
        spec_pub_ranges_wf(pre_prs, regions, nodes.len() as int),
        old_prs.len() <= pre_prs.len(),
        pre_prs.subrange(0, old_prs.len() as int) == old_prs,
        cur_prs == pre_prs.push(new_pr),
        cur_prs.drop_last() =~= pre_prs,
        0 <= (rp_idx as int) < rps.len(),
        rps[rp_idx as int].rip == core.rip,
        rps[rp_idx as int].what == (ReleaseWhat::MemSlice { ptr_src, len_src, max_len }),
        w_next.len() == w_pref.len() + 1,
        w_next.drop_last() =~= w_pref,
        match w_next[w_pref.len() as int] {
            ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 == rp_idx,
            ReleaseWitness::Reg { .. } => false,
        },
        core.flags == old_core.flags,
        core.rip == old_core.rip,
        s1.rip == core.rip && s2.rip == core.rip,
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, env_v),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_v),
        forall|env: PubEnv, param_env: Seq<u8>, s: SpecConcreteState, prs: Seq<PubMemRange>, rip_v: u64|
            spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env)
                && #[trigger] rel_matches(
                    spec_with_pub_ranges(
                        nodes, regions, prs, env,
                        spec_instantiate_rel(
                            nodes, regions, core.regs@,
                            SymFlags {
                                cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                                zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
                                df: AbsFlag::Secret, if_flag: AbsFlag::Secret,
                            },
                            rip_v, ovs, env,
                        ),
                    ),
                    param_env,
                    s,
                )
            ==> spec_eval_release_val_source(s, ptr_src) == Some(spec_eval_node(nodes, ptr_node as nat, env)),
        forall|env: PubEnv, param_env: Seq<u8>, s: SpecConcreteState, prs: Seq<PubMemRange>, rip_v: u64|
            spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env)
                && #[trigger] rel_matches(
                    spec_with_pub_ranges(
                        nodes, regions, prs, env,
                        spec_instantiate_rel(
                            nodes, regions, core.regs@,
                            SymFlags {
                                cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                                zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
                                df: AbsFlag::Secret, if_flag: AbsFlag::Secret,
                            },
                            rip_v, ovs, env,
                        ),
                    ),
                    param_env,
                    s,
                )
            ==> spec_eval_release_val_source(s, len_src) == Some(spec_eval_node(nodes, len_node as nat, env)),
        forall|env: PubEnv| spec_steps_hold_prefix(nodes, steps, steps.len() as int, env) ==> (
            #[trigger] spec_eval_node(nodes, ptr_node as nat, env)
                == spec_region_base(nodes, regions[region_idx as int], env)
                    .wrapping_add(spec_eval_node(nodes, off_node as nat, env))
            && (spec_eval_node(nodes, len_node as nat, env) <= max_len)
            && (spec_eval_node(nodes, off_node as nat, env) as int)
                + (spec_eval_node(nodes, len_node as nat, env) as int)
                <= (spec_region_len(nodes, regions[region_idx as int], env) as int)
        ),
        ({
            let rel_pre_v = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v);
            let env_prev = spec_bind_releases_rw_pub_mem(nodes, regions, old_prs, pre_prs, env_v, rel_pre_v.mem, s1);
            let rel_prev = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_prev);
            let rel_w_prev = spec_with_pub_ranges(nodes, regions, pre_prs, env_prev, rel_prev);
            rel_matches(rel_w_prev, param_env1, s1)
                && (forall|k: int| 0 <= k < w_pref.len() ==> ({
                    let wk = #[trigger] w_pref[k];
                    let ri = match wk {
                        ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                        ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
                    };
                    spec_eval_one_release(s1, rps[ri]).is_some()
                }))
                && ((forall|k: int| 0 <= k < w_pref.len() ==> ({
                        let wk = #[trigger] w_pref[k];
                        let ri = match wk {
                            ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                            ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
                        };
                        spec_eval_one_release(s1, rps[ri]) == spec_eval_one_release(s2, rps[ri])
                    }))
                    ==> rel_matches(rel_w_prev, param_env2, s2))
        }),
    ensures
        ({
            let rel_pre_v = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v);
            let env_mid = spec_bind_releases_rw_pub_mem(nodes, regions, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
            let rel_cur = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_mid);
            let rel_w_cur = spec_with_pub_ranges(nodes, regions, cur_prs, env_mid, rel_cur);
            rel_matches(rel_w_cur, param_env1, s1)
                && (forall|m: int| 0 <= m < w_next.len() ==> ({
                    let wm = #[trigger] w_next[m];
                    let ri = match wm {
                        ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                        ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
                    };
                    spec_eval_one_release(s1, rps[ri]).is_some()
                }))
                && ((forall|m: int| 0 <= m < w_next.len() ==> ({
                        let wm = #[trigger] w_next[m];
                        let ri = match wm {
                            ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                            ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
                        };
                        spec_eval_one_release(s1, rps[ri]) == spec_eval_one_release(s2, rps[ri])
                    }))
                    ==> rel_matches(rel_w_cur, param_env2, s2))
        }),
{
    let reg = regions[region_idx as int];
    let rp = rps[rp_idx as int];
    let rel_pre_v = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, ovs, env_v);
    let env_prev = spec_bind_releases_rw_pub_mem(nodes, regions, old_prs, pre_prs, env_v, rel_pre_v.mem, s1);
    let env_mid = spec_bind_releases_rw_pub_mem(nodes, regions, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
    let rel_prev = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_prev);
    let rel_w_prev = spec_with_pub_ranges(nodes, regions, pre_prs, env_prev, rel_prev);
    let rel_cur = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, ovs, env_mid);
    let rel_w_cur = spec_with_pub_ranges(nodes, regions, cur_prs, env_mid, rel_cur);
    let sf_d = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: AbsFlag::Secret, if_flag: AbsFlag::Secret,
    };
    let rbase = spec_region_base(nodes, reg, env_v);
    let rlen = spec_region_len(nodes, reg, env_v);
    let ptr_v = spec_eval_node(nodes, ptr_node as nat, env_v);
    let off_v = spec_eval_node(nodes, off_node as nat, env_v);
    let len_v = spec_eval_node(nodes, len_node as nat, env_v);
    assert(spec_region_wf(reg, nodes.len() as int));
    lemma_eval_node_same_sym(nodes, reg.base_node as nat, env_prev, env_v);
    lemma_eval_node_same_sym(nodes, reg.len_node as nat, env_prev, env_v);
    lemma_eval_node_same_sym(nodes, ptr_node as nat, env_prev, env_v);
    lemma_eval_node_same_sym(nodes, len_node as nat, env_prev, env_v);
    let rel_prev_for_src = spec_instantiate_rel(nodes, regions, core.regs@, sf_d, core.rip, ovs, env_prev);
    let rel_w_prev_src = spec_with_pub_ranges(nodes, regions, pre_prs, env_prev, rel_prev_for_src);
    assert(rel_matches(rel_w_prev, param_env1, s1));
    assert(rel_w_prev_src.regs =~= rel_w_prev.regs);
    assert(rel_w_prev_src.mem =~= rel_w_prev.mem);
    assert(rel_w_prev_src.mem_readable =~= rel_w_prev.mem_readable);
    assert(rel_w_prev_src.mem_writable =~= rel_w_prev.mem_writable);
    assert(rel_w_prev_src.mem_sink =~= rel_w_prev.mem_sink);
    assert(rel_w_prev_src.mem_dma =~= rel_w_prev.mem_dma);
    assert(rel_matches(rel_w_prev_src, param_env1, s1));
    assert(spec_steps_hold_prefix(nodes, steps, steps.len() as int, env_prev)) by {
        lemma_constraints_and_steps_same_sym(nodes, Seq::empty(), steps, env_prev, env_v);
    };
    assert(spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_prev)) by {
        assert forall|r: int| 0 <= r < regions.len() implies (
            spec_region_wf(#[trigger] regions[r], nodes.len() as int)
            && spec_region_base(nodes, regions[r], env_prev) == spec_region_base(nodes, regions[r], env_v)
            && spec_region_len(nodes, regions[r], env_prev) == spec_region_len(nodes, regions[r], env_v)
        ) by {
            assert(spec_region_wf(regions[r], nodes.len() as int));
            lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_prev, env_v);
            lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_prev, env_v);
        };
    };
    assert(spec_eval_release_val_source(s1, ptr_src) == Some(ptr_v));
    assert(spec_eval_release_val_source(s1, len_src) == Some(len_v));
    let _ = spec_eval_node(nodes, ptr_node as nat, env_v);
    assert(ptr_v == rbase.wrapping_add(off_v));
    assert(len_v <= max_len);
    assert((off_v as int) + (len_v as int) <= (rlen as int));
    if len_v > 0u64 {
        assert((rbase as int) + (rlen as int) <= (u64::MAX as int) + 1);
        assert((rbase as int) + (off_v as int) < (rbase as int) + (rlen as int));
        assert(rbase <= u64::MAX - off_v);
        assert(rbase.wrapping_add(off_v) == rbase + off_v) by (bit_vector)
            requires rbase <= u64::MAX - off_v;
        assert((ptr_v as int) == (rbase as int) + (off_v as int));
        assert((ptr_v as int) + (len_v as int) <= (u64::MAX as int) + 1);
    } else {
        assert((ptr_v as int) + (len_v as int) <= (u64::MAX as int) + 1);
    }
    assert forall|k: int| 0 <= k < (len_v as int) implies #[trigger] s1.mem_readable[(ptr_v + k) as u64] by {
        let ak = (ptr_v + k) as u64;
        lemma_all_u64_contains(ak);
        assert(spec_region_contains(rbase, rlen, ak));
        assert(rel_w_prev.mem_readable[ak]);
    };
    assert(spec_eval_one_release(s1, rp).is_some());

    assert forall|a: u64| #[trigger] spec_all_u64_set().contains(a) implies (
        rel_cur.mem[a] == rel_pre_v.mem[a]
        && rel_prev.mem[a] == rel_pre_v.mem[a]
    ) by {
        lemma_all_u64_contains(a);
        lemma_scan_region_byte_rw_pointwise(nodes, regions, ovs, env_v, env_mid, a, 0);
        lemma_scan_region_byte_rw_pointwise(nodes, regions, ovs, env_v, env_prev, a, 0);
    };
    assert forall|i: int| 0 <= i < 128 implies #[trigger] rel_cur.regs[i] == rel_prev.regs[i] by {
        if let AbsByte::PubExpr { node, .. } = core.regs@[i] {
            lemma_eval_node_same_sym(nodes, node as nat, env_mid, env_prev);
        }
    };
    if let AbsFlag::Sym(n) = core.flags.cf { lemma_eval_node_same_sym(nodes, n as nat, env_mid, env_prev); }
    if let AbsFlag::Sym(n) = core.flags.pf { lemma_eval_node_same_sym(nodes, n as nat, env_mid, env_prev); }
    if let AbsFlag::Sym(n) = core.flags.af { lemma_eval_node_same_sym(nodes, n as nat, env_mid, env_prev); }
    if let AbsFlag::Sym(n) = core.flags.zf { lemma_eval_node_same_sym(nodes, n as nat, env_mid, env_prev); }
    if let AbsFlag::Sym(n) = core.flags.sf { lemma_eval_node_same_sym(nodes, n as nat, env_mid, env_prev); }
    if let AbsFlag::Sym(n) = core.flags.of { lemma_eval_node_same_sym(nodes, n as nat, env_mid, env_prev); }
    if let AbsFlag::Sym(n) = core.flags.df { lemma_eval_node_same_sym(nodes, n as nat, env_mid, env_prev); }
    if let AbsFlag::Sym(n) = core.flags.if_flag { lemma_eval_node_same_sym(nodes, n as nat, env_mid, env_prev); }
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env_mid) == spec_region_base(nodes, regions[r], env_prev)
        && spec_region_len(nodes, regions[r], env_mid) == spec_region_len(nodes, regions[r], env_prev)
    ) by {
        assert(spec_region_wf(regions[r], nodes.len() as int));
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_mid, env_prev);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_mid, env_prev);
    };
    assert(rel_w_cur.regs =~= rel_w_prev.regs);
    assert(rel_w_cur.mem_readable =~= rel_w_prev.mem_readable);
    assert(rel_w_cur.mem_writable =~= rel_w_prev.mem_writable);
    assert(rel_w_cur.mem_sink =~= rel_w_prev.mem_sink);
    assert(rel_w_cur.mem_dma =~= rel_w_prev.mem_dma);

    assert forall|a: u64| #[trigger] rel_w_cur.mem_readable[a] implies
        sec_byte_matches(rel_w_cur.mem[a], param_env1, s1.mem[a])
    by {
        lemma_m3_release_memslice_byte_eq(
            nodes, regions, ovs, old_prs, pre_prs, cur_prs, new_pr,
            old_core, core, env_v, env_prev, env_mid, s1, a,
        );
    };
    assert(rel_matches(rel_w_cur, param_env1, s1));
    assert forall|m: int| 0 <= m < w_next.len() implies ({
        let wm = #[trigger] w_next[m];
        let ri = match wm {
            ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
            ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
        };
        spec_eval_one_release(s1, rps[ri]).is_some()
    }) by {
        if m < w_pref.len() {
            assert(w_pref[m] == w_next[m]);
        }
    };

    if forall|m: int| 0 <= m < w_next.len() ==> ({
        let wm = #[trigger] w_next[m];
        let ri = match wm {
            ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
            ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
        };
        spec_eval_one_release(s1, rps[ri]) == spec_eval_one_release(s2, rps[ri])
    }) {
        assert forall|m: int| 0 <= m < w_pref.len() implies ({
            let wm = #[trigger] w_pref[m];
            let ri = match wm {
                ReleaseWitness::Reg { rp_idx: r2, .. } => r2 as int,
                ReleaseWitness::MemSlice { rp_idx: r2, .. } => r2 as int,
            };
            spec_eval_one_release(s1, rps[ri]) == spec_eval_one_release(s2, rps[ri])
        }) by {
            assert(w_pref[m] == w_next[m]);
        };
        assert(rel_matches(rel_w_prev, param_env2, s2));
        assert(rel_matches(rel_w_prev_src, param_env2, s2));
        assert(spec_eval_release_val_source(s2, ptr_src) == Some(ptr_v));
        assert(spec_eval_release_val_source(s2, len_src) == Some(len_v));
        assert forall|k: int| 0 <= k < (len_v as int) implies #[trigger] s2.mem_readable[(ptr_v + k) as u64] by {
            let ak = (ptr_v + k) as u64;
            lemma_all_u64_contains(ak);
            assert(spec_region_contains(rbase, rlen, ak));
            assert(rel_w_prev.mem_readable[ak]);
        };
        let idx_last = w_pref.len() as int;
        let _ = w_next[idx_last];
        assert(spec_eval_one_release(s1, rp) == spec_eval_one_release(s2, rp));
        let rv1 = spec_eval_one_release(s1, rp).unwrap();
        let rv2 = spec_eval_one_release(s2, rp).unwrap();
        assert forall|a: u64| #[trigger] rel_w_cur.mem_readable[a] implies
            sec_byte_matches(rel_w_cur.mem[a], param_env2, s2.mem[a])
        by {
            lemma_m3_release_memslice_byte_eq(
                nodes, regions, ovs, old_prs, pre_prs, cur_prs, new_pr,
                old_core, core, env_v, env_prev, env_mid, s1, a,
            );
            if rel_w_cur.mem[a] != rel_w_prev.mem[a] {
                assert(spec_addr_in_pub_range(nodes, regions, new_pr, env_v, a));
                assert(len_v > 0u64);
                let bk = (a as int) - (ptr_v as int);
                assert(0 <= bk && bk < (len_v as int));
                assert(((ptr_v + bk) as u64) == a);
                assert(rv1.bytes[bk] == rv2.bytes[bk]);
                assert(s1.mem[a] == s2.mem[a]);
            }
        };
        assert(rel_matches(rel_w_cur, param_env2, s2));
    }
}

/// Evaluates all `ReleasePointSpec` entries matching `core.rip` against `witnesses`, allocating
/// fresh `Unconstrained` variables for `ReleaseWitness::Reg` and pushing `PubMemRange`s for `MemSlice`.
#[verifier::spinoff_prover]
#[verifier::rlimit(800)]
pub fn check_releases_at_rip_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    var_bounds: &[u16; MAX_BLOCK_NODES],
    rps: &[ReleasePointSpec],
    witnesses: &[ReleaseWitness],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        num_vars < 65535,
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
    ensures
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && final(core).flags == old(core).flags
            && final(core).rip == old(core).rip
            && *final(pr_len) <= MAX_PUB_RANGES
            && *old(pr_len) <= *final(pr_len)
            && final(pub_ranges)@.subrange(0, *old(pr_len) as int) == old(pub_ranges)@.subrange(0, *old(pr_len) as int)
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions@, nodes@.len() as int)
            && (*old(cur_var) as int) <= (*final(cur_var) as int)
            && ((*final(cur_var) > *old(cur_var)) ==> (
                (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
                && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
                && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                    #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                        == FreshVarDecl::Unconstrained)
                && spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), overrides@.subrange(0, ov_len as int), *old(cur_var),
                )
                && spec_pub_ranges_var_bounds_ok(
                    nodes@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), *old(cur_var),
                )
            ))
            && (forall|s: SpecConcreteState|
                #[trigger] spec_release_reg_vals(rps@, witnesses@, s).len()
                    == ((*final(cur_var) as int) - (*old(cur_var) as int)) as nat)
            && (forall|env_v: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env_v,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                overrides@.subrange(0, ov_len as int), env_v,
                            ),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env_v,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                overrides@.subrange(0, ov_len as int), env_v,
                            ),
                        ),
                        param_env2,
                        s2,
                    )
                ]
                (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_v)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_v)
                    && env_v.vars.len() >= (*final(cur_var) as nat)
                    && s1.rip == old(core).rip
                    && s2.rip == old(core).rip
                    && (forall|t: int| 0 <= t < ((*final(cur_var) as int) - (*old(cur_var) as int)) ==>
                        #[trigger] env_v.vars[(*old(cur_var) as int) + t]
                            == spec_release_reg_vals(rps@, witnesses@, s1)[t])
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env_v,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                overrides@.subrange(0, ov_len as int), env_v,
                            ),
                        ),
                        param_env1,
                        s1,
                    )
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env_v,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                overrides@.subrange(0, ov_len as int), env_v,
                            ),
                        ),
                        param_env2,
                        s2,
                    ))
                ==> ({
                    let old_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
                    let new_prs = final(pub_ranges)@.subrange(0, *final(pr_len) as int);
                    let ovs = overrides@.subrange(0, ov_len as int);
                    let rel_pre_v = spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v,
                    );
                    let env_out = spec_bind_releases_rw_pub_mem(
                        nodes@, regions@, old_prs, new_prs, env_v, rel_pre_v.mem, s1,
                    );
                    let rel_out = spec_instantiate_rel(
                        nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, ovs, env_out,
                    );
                    let rel_w_out = spec_with_pub_ranges(nodes@, regions@, new_prs, env_out, rel_out);
                    spec_collect_releases_at_rip(rps@, s1).is_some()
                        && rel_matches(rel_w_out, param_env1, s1)
                        && (spec_collect_releases_at_rip(rps@, s1)
                            == spec_collect_releases_at_rip(rps@, s2)
                            ==> rel_matches(rel_w_out, param_env2, s2))
                }))
        ),
{
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost old_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
    let rip = core.rip;

    // 1. Verify exact ordering & variant match between active `rps` at `rip` and `witnesses`.
    let mut rp_i: usize = 0;
    let mut w_pos: usize = 0;
    while rp_i < rps.len()
        invariant
            0 <= rp_i <= rps@.len(),
            0 <= w_pos <= witnesses@.len(),
            spec_rel_witnesses_ordered_ok(rps@, witnesses@, rip, rp_i as int, w_pos as int),
        decreases rps@.len() - rp_i,
    {
        if rps[rp_i].rip == rip {
            if w_pos >= witnesses.len() {
                return false;
            }
            let w = witnesses[w_pos];
            let w_match = match (w, rps[rp_i].what) {
                (ReleaseWitness::Reg { rp_idx, .. }, ReleaseWhat::Reg { .. }) => (rp_idx as usize) == rp_i,
                (ReleaseWitness::MemSlice { rp_idx, .. }, ReleaseWhat::MemSlice { .. }) => (rp_idx as usize) == rp_i,
                _ => false,
            };
            if !w_match {
                return false;
            }
            proof {
                let next_sub = rps@.subrange(0, (rp_i + 1) as int);
                assert(next_sub.drop_last() =~= rps@.subrange(0, rp_i as int));
            }
            w_pos += 1;
        } else {
            proof {
                let next_sub = rps@.subrange(0, (rp_i + 1) as int);
                assert(next_sub.drop_last() =~= rps@.subrange(0, rp_i as int));
            }
        }
        rp_i += 1;
    }
    if w_pos != witnesses.len() {
        return false;
    }
    proof {
        assert(rps@.subrange(0, rps@.len() as int) =~= rps@);
        assert(witnesses@.subrange(0, 0) =~= Seq::empty());
        assert(pub_ranges@.subrange(0, *pr_len as int) == old_prs);
        assert forall|env_v: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_v)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_v)
                && env_v.vars.len() >= (*cur_var as nat)
                && s1.rip == rip
                && s2.rip == rip
                && (forall|t: int| 0 <= t < ((*cur_var as int) - (*old(cur_var) as int)) ==>
                    #[trigger] env_v.vars[(*old(cur_var) as int) + t]
                        == spec_release_reg_vals(rps@, witnesses@.subrange(0, 0), s1)[t])
                && rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env_v,
                        spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                    ),
                    param_env1,
                    s1,
                )
                && rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env_v,
                        spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                    ),
                    param_env2,
                    s2,
                ))
            implies ({
                let cur_prs = pub_ranges@.subrange(0, *pr_len as int);
                let w_pref = witnesses@.subrange(0, 0);
                let rel_pre_v = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v);
                let env_mid = spec_bind_releases_rw_pub_mem(nodes@, regions@, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
                let rel_cur = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, ovs, env_mid);
                let rel_w_cur = spec_with_pub_ranges(nodes@, regions@, cur_prs, env_mid, rel_cur);
                rel_matches(rel_w_cur, param_env1, s1)
                    && (forall|k: int| 0 <= k < 0 ==> ({
                        let wk = #[trigger] w_pref[k];
                        let ri = match wk {
                            ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                            ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                        };
                        spec_eval_one_release(s1, rps@[ri]).is_some()
                    }))
                    && ((forall|k: int| 0 <= k < 0 ==> ({
                            let wk = #[trigger] w_pref[k];
                            let ri = match wk {
                                ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                                ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                            };
                            spec_eval_one_release(s1, rps@[ri])
                                == spec_eval_one_release(s2, rps@[ri])
                        }))
                        ==> rel_matches(rel_w_cur, param_env2, s2))
            })
        by {
            let cur_prs = pub_ranges@.subrange(0, *pr_len as int);
            let rel_pre_v = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v);
            let rel_w_pre = spec_with_pub_ranges(nodes@, regions@, old_prs, env_v, rel_pre_v);
            let env_mid = spec_bind_releases_rw_pub_mem(nodes@, regions@, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
            let rel_cur = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, ovs, env_mid);
            let rel_w_cur = spec_with_pub_ranges(nodes@, regions@, cur_prs, env_mid, rel_cur);
            assert forall|i: int| 0 <= i < 128 implies #[trigger] rel_cur.regs[i] == rel_pre_v.regs[i] by {
                if let AbsByte::PubExpr { node, .. } = core.regs@[i] {
                    lemma_eval_node_same_sym(nodes@, node as nat, env_mid, env_v);
                }
            };
            if let AbsFlag::Sym(n) = core.flags.cf { lemma_eval_node_same_sym(nodes@, n as nat, env_mid, env_v); }
            if let AbsFlag::Sym(n) = core.flags.pf { lemma_eval_node_same_sym(nodes@, n as nat, env_mid, env_v); }
            if let AbsFlag::Sym(n) = core.flags.af { lemma_eval_node_same_sym(nodes@, n as nat, env_mid, env_v); }
            if let AbsFlag::Sym(n) = core.flags.zf { lemma_eval_node_same_sym(nodes@, n as nat, env_mid, env_v); }
            if let AbsFlag::Sym(n) = core.flags.sf { lemma_eval_node_same_sym(nodes@, n as nat, env_mid, env_v); }
            if let AbsFlag::Sym(n) = core.flags.of { lemma_eval_node_same_sym(nodes@, n as nat, env_mid, env_v); }
            if let AbsFlag::Sym(n) = core.flags.df { lemma_eval_node_same_sym(nodes@, n as nat, env_mid, env_v); }
            if let AbsFlag::Sym(n) = core.flags.if_flag { lemma_eval_node_same_sym(nodes@, n as nat, env_mid, env_v); }
            assert forall|r: int| 0 <= r < regions@.len() implies (
                spec_region_base(nodes@, #[trigger] regions@[r], env_mid) == spec_region_base(nodes@, regions@[r], env_v)
                && spec_region_len(nodes@, regions@[r], env_mid) == spec_region_len(nodes@, regions@[r], env_v)
            ) by {
                assert(spec_region_wf(regions@[r], nodes@.len() as int));
                lemma_eval_node_same_sym(nodes@, regions@[r].base_node as nat, env_mid, env_v);
                lemma_eval_node_same_sym(nodes@, regions@[r].len_node as nat, env_mid, env_v);
            };
            assert forall|a: u64| #[trigger] spec_all_u64_set().contains(a) implies
                rel_w_cur.mem[a] == rel_w_pre.mem[a]
            by {
                lemma_all_u64_contains(a);
                assert(env_mid.rw_pub_mem[a] == env_v.rw_pub_mem[a]);
                lemma_scan_region_byte_rw_pointwise(nodes@, regions@, ovs, env_v, env_mid, a, 0);
                lemma_addr_in_pub_ranges_same_sym(nodes@, regions@, cur_prs, env_mid, env_v, a);
            };
            assert(rel_w_cur.regs =~= rel_w_pre.regs);
            assert(rel_w_cur.mem_readable =~= rel_w_pre.mem_readable);
            assert(rel_w_cur.mem_writable =~= rel_w_pre.mem_writable);
            assert(rel_w_cur.mem_sink =~= rel_w_pre.mem_sink);
            assert(rel_w_cur.mem_dma =~= rel_w_pre.mem_dma);
            assert(rel_w_cur.mem =~= rel_w_pre.mem);
            assert(rel_w_cur == rel_w_pre);
        };
    }

    // 2. Process witnesses sequentially while maintaining inductive step invariants over `0..wi`.
    let mut wi: usize = 0;
    while wi < witnesses.len()
        invariant
            0 <= wi <= witnesses@.len(),
            spec_rel_witnesses_ordered_ok(rps@, witnesses@, rip, rps@.len() as int, witnesses@.len() as int),
            spec_nodes_wf(nodes@, num_vars as int),
            num_vars < 65535,
            nodes@.len() <= MAX_BLOCK_NODES,
            forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
            spec_regions_wf(regions@, nodes@.len() as int),
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            ov_len <= overrides@.len(),
            ovs == overrides@.subrange(0, ov_len as int),
            old_prs == old(pub_ranges)@.subrange(0, *old(pr_len) as int),
            spec_overrides_wf(ovs, regions@.len() as int, nodes@.len() as int),
            spec_overrides_default_compat(regions@, ovs),
            pub_ranges@.len() == MAX_PUB_RANGES,
            *pr_len <= MAX_PUB_RANGES,
            *old(pr_len) <= *pr_len,
            pub_ranges@.subrange(0, *old(pr_len) as int) == old_prs,
            spec_pub_ranges_wf(pub_ranges@.subrange(0, *pr_len as int), regions@, nodes@.len() as int),
            spec_abs_regs_wf(core.regs@, nodes@.len() as int),
            spec_sym_flags_wf(core.flags, nodes@.len() as int),
            core.flags == old(core).flags,
            core.rip == rip,
            (*old(cur_var) as int) <= (*cur_var as int),
            (*cur_var == *old(cur_var)) ==> (*core == *old(core)),
            (*cur_var > *old(cur_var)) ==> (
                (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
                && (*cur_var as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
                && (forall|t: int| 0 <= t < ((*cur_var as int) - (*old(cur_var) as int)) ==>
                    #[trigger] bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int) + t]
                        == FreshVarDecl::Unconstrained)
                && spec_state_var_bounds_ok(nodes@, regions@, *old(core), ovs, *old(cur_var))
                && spec_pub_ranges_var_bounds_ok(nodes@, old_prs, *old(cur_var))
            ),
            forall|s: SpecConcreteState|
                #[trigger] spec_release_reg_vals(rps@, witnesses@.subrange(0, wi as int), s).len()
                    == ((*cur_var as int) - (*old(cur_var) as int)) as nat,
            forall|env_v: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env_v,
                            spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env_v,
                            spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                        ),
                        param_env2,
                        s2,
                    )
                ]
                (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_v)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_v)
                    && env_v.vars.len() >= (*cur_var as nat)
                    && s1.rip == rip
                    && s2.rip == rip
                    && (forall|t: int| 0 <= t < ((*cur_var as int) - (*old(cur_var) as int)) ==>
                        #[trigger] env_v.vars[(*old(cur_var) as int) + t]
                            == spec_release_reg_vals(rps@, witnesses@.subrange(0, wi as int), s1)[t])
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env_v,
                            spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                        ),
                        param_env1,
                        s1,
                    )
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env_v,
                            spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                        ),
                        param_env2,
                        s2,
                    ))
                ==> ({
                    let cur_prs = pub_ranges@.subrange(0, *pr_len as int);
                    let w_pref = witnesses@.subrange(0, wi as int);
                    let rel_pre_v = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v);
                    let env_mid = spec_bind_releases_rw_pub_mem(nodes@, regions@, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
                    let rel_cur = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, ovs, env_mid);
                    let rel_w_cur = spec_with_pub_ranges(nodes@, regions@, cur_prs, env_mid, rel_cur);
                    rel_matches(rel_w_cur, param_env1, s1)
                        && (forall|k: int| 0 <= k < wi ==> ({
                            let wk = #[trigger] w_pref[k];
                            let ri = match wk {
                                ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                                ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                            };
                            spec_eval_one_release(s1, rps@[ri]).is_some()
                        }))
                        && ((forall|k: int| 0 <= k < wi ==> ({
                                let wk = #[trigger] w_pref[k];
                                let ri = match wk {
                                    ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                                    ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                                };
                                spec_eval_one_release(s1, rps@[ri])
                                    == spec_eval_one_release(s2, rps@[ri])
                            }))
                            ==> rel_matches(rel_w_cur, param_env2, s2))
                }),
        decreases witnesses@.len() - wi,
    {
        let ghost pre_core = *core;
        let ghost pre_pr_len = *pr_len;
        let ghost pre_prs = pub_ranges@.subrange(0, pre_pr_len as int);
        let ghost pre_cur_var = *cur_var;
        let ghost w_pref = witnesses@.subrange(0, wi as int);
        let ghost w_next = witnesses@.subrange(0, (wi + 1) as int);

        match witnesses[wi] {
            ReleaseWitness::Reg { rp_idx, var_node } => {
                let rp = rps[rp_idx as usize];
                let ReleaseWhat::Reg { reg, width } = rp.what else {
                    return false;
                };
                if reg >= 16 {
                    return false;
                }
                if !check_state_var_bounds_exec(nodes, regions, core, overrides, ov_len, var_bounds, *cur_var) {
                    return false;
                }
                proof {
                    assert forall|k: int| 0 <= k < (*pr_len as int) implies
                        (#[trigger] pub_ranges@[k]).off_node < nodes@.len()
                        && pub_ranges@[k].len_node < nodes@.len()
                    by {
                        assert(pub_ranges@.subrange(0, *pr_len as int)[k] == pub_ranges@[k]);
                    };
                }
                if !check_pub_ranges_var_bounds_exec(pub_ranges, *pr_len, var_bounds, *cur_var, Ghost(nodes@)) {
                    return false;
                }
                let fv = *cur_var;
                if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, var_node) {
                    return false;
                }
                proof {
                    if pre_cur_var == *old(cur_var) {
                        assert(pre_core == *old(core));
                        assert forall|k: int| 0 <= k < old_prs.len() implies
                            spec_node_var_bound(nodes@, (#[trigger] old_prs[k]).off_node as nat) <= (*old(cur_var) as nat)
                            && spec_node_var_bound(nodes@, old_prs[k].len_node as nat) <= (*old(cur_var) as nat)
                        by {
                            assert(old_prs[k] == pre_prs[k]);
                        };
                    }
                }
                let nb = width.byte_len();
                let base_idx = (reg as usize) * 8;
                let mut k: usize = 0;
                while k < nb
                    invariant
                        0 <= k <= nb,
                        nb == width.spec_bytes(),
                        reg < 16,
                        base_idx == (reg as usize) * 8,
                        (var_node as usize) < nodes.len(),
                        spec_abs_regs_wf(pre_core.regs@, nodes@.len() as int),
                        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
                        forall|m: int| 0 <= m < 128 ==> (
                            if base_idx <= m && m < base_idx + k {
                                #[trigger] core.regs@[m] == (AbsByte::PubExpr { node: var_node, byte_idx: (m - base_idx) as u8 })
                            } else {
                                core.regs@[m] == pre_core.regs@[m]
                            }
                        ),
                    decreases nb - k,
                {
                    core.regs[base_idx + k] = AbsByte::PubExpr { node: var_node, byte_idx: k as u8 };
                    k += 1;
                }
                proof {
                    assert(w_next.drop_last() =~= w_pref);
                    assert forall|s: SpecConcreteState|
                        #[trigger] spec_release_reg_vals(rps@, w_next, s).len()
                            == ((*cur_var as int) - (*old(cur_var) as int)) as nat
                    by {
                        assert(spec_release_reg_vals(rps@, w_next, s)
                            == spec_release_reg_vals(rps@, w_pref, s).push(spec_read_reg_concrete(s.regs, reg, width, true)));
                    };
                    assert forall|env_v: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                        (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_v)
                            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_v)
                            && env_v.vars.len() >= (*cur_var as nat)
                            && s1.rip == rip
                            && s2.rip == rip
                            && (forall|t: int| 0 <= t < ((*cur_var as int) - (*old(cur_var) as int)) ==>
                                #[trigger] env_v.vars[(*old(cur_var) as int) + t]
                                    == spec_release_reg_vals(rps@, w_next, s1)[t])
                            && rel_matches(
                                spec_with_pub_ranges(
                                    nodes@, regions@, old_prs, env_v,
                                    spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                                ),
                                param_env1,
                                s1,
                            )
                            && rel_matches(
                                spec_with_pub_ranges(
                                    nodes@, regions@, old_prs, env_v,
                                    spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                                ),
                                param_env2,
                                s2,
                            ))
                        implies ({
                            let cur_prs = pub_ranges@.subrange(0, *pr_len as int);
                            let rel_pre_v = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v);
                            let env_mid = spec_bind_releases_rw_pub_mem(nodes@, regions@, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
                            let rel_cur = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, ovs, env_mid);
                            let rel_w_cur = spec_with_pub_ranges(nodes@, regions@, cur_prs, env_mid, rel_cur);
                            rel_matches(rel_w_cur, param_env1, s1)
                                && (forall|m: int| 0 <= m < (wi + 1) ==> ({
                                    let wm = #[trigger] w_next[m];
                                    let ri = match wm {
                                        ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                                        ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                                    };
                                    spec_eval_one_release(s1, rps@[ri]).is_some()
                                }))
                                && ((forall|m: int| 0 <= m < (wi + 1) ==> ({
                                        let wm = #[trigger] w_next[m];
                                        let ri = match wm {
                                            ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                                            ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                                        };
                                        spec_eval_one_release(s1, rps@[ri])
                                            == spec_eval_one_release(s2, rps@[ri])
                                    }))
                                    ==> rel_matches(rel_w_cur, param_env2, s2))
                        })
                    by {
                        let ghost cur_prs = pub_ranges@.subrange(0, *pr_len as int);
                        assert(cur_prs =~= pre_prs);
                        assert(spec_release_reg_vals(rps@, w_next, s1)
                            == spec_release_reg_vals(rps@, w_pref, s1).push(spec_read_reg_concrete(s1.regs, reg, width, true)));
                        let pre_len = (pre_cur_var as int) - (*old(cur_var) as int);
                        assert forall|t: int| 0 <= t < pre_len implies
                            #[trigger] env_v.vars[(*old(cur_var) as int) + t]
                                == spec_release_reg_vals(rps@, w_pref, s1)[t]
                        by {
                            assert(env_v.vars[(*old(cur_var) as int) + t]
                                == spec_release_reg_vals(rps@, w_next, s1)[t]);
                        };
                        lemma_m3_release_reg_step(
                            nodes@, regions@, ovs, old_prs, cur_prs,
                            *old(core), pre_core, *core,
                            rps@, w_pref, w_next,
                            rp_idx, reg, width, var_node, fv, base_idx as int, nb as int,
                            env_v, param_env1, param_env2, s1, s2,
                            pre_len, *old(cur_var), *cur_var,
                        );
                    };
                }
            }
            ReleaseWitness::MemSlice {
                rp_idx,
                region_idx,
                rsp_hint,
                ptr_node,
                ptr_eq_step,
                ptr_slot_mem,
                off_node,
                off_add_node,
                off_eq_step,
                len_node,
                len_eq_step,
                len_slot_mem,
                len_bound_step,
                end_add_node,
                end_no_ovf_step,
                end_bound_step,
            } => {
                let rp = rps[rp_idx as usize];
                let ReleaseWhat::MemSlice { ptr_src, len_src, max_len } = rp.what else {
                    return false;
                };
                if *pr_len >= MAX_PUB_RANGES || (region_idx as usize) >= regions.len() {
                    return false;
                }
                let reg = regions[region_idx as usize];
                if !region_uses_overrides_exec(reg.kind) || reg.is_dma {
                    return false;
                }
                if !check_release_val_source_exec(
                    nodes, num_vars, regions, steps, rdata_base, rdata,
                    &core.regs, overrides, ov_len,
                    ptr_src, ptr_node, ptr_eq_step, rsp_hint, ptr_slot_mem,
                ) {
                    return false;
                }
                if !check_release_val_source_exec(
                    nodes, num_vars, regions, steps, rdata_base, rdata,
                    &core.regs, overrides, ov_len,
                    len_src, len_node, len_eq_step, rsp_hint, len_slot_mem,
                ) {
                    return false;
                }
                if (off_node as usize) >= nodes.len() {
                    return false;
                }
                proof {
                    assert(spec_region_wf(reg, nodes@.len() as int));
                }
                if !check_node_sum64_exec(
                    nodes, num_vars, steps, reg.base_node, off_node, off_add_node, ptr_node, off_eq_step,
                ) {
                    return false;
                }
                if !check_node_ule_const_exec(nodes, steps, len_bound_step, len_node, max_len) {
                    return false;
                }
                if !check_no_overflow_and_ule_exec(
                    nodes, num_vars, steps, off_node, len_node, end_add_node, end_no_ovf_step, reg.len_node, end_bound_step,
                ) {
                    return false;
                }
                let new_pr = PubMemRange { region_idx, off_node, len_node };
                let cur_pr_len = *pr_len;
                pub_ranges[cur_pr_len] = new_pr;
                *pr_len = cur_pr_len + 1;
                proof {
                    assert(w_next.drop_last() =~= w_pref);
                    let cur_prs = pub_ranges@.subrange(0, *pr_len as int);
                    assert(cur_prs =~= pre_prs.push(new_pr));
                    assert(cur_prs.drop_last() =~= pre_prs);
                    assert(pub_ranges@.subrange(0, *old(pr_len) as int) == old_prs);
                    assert(pre_prs.subrange(0, old_prs.len() as int) =~= old_prs);
                    assert(spec_pub_range_wf(new_pr, regions@, nodes@.len() as int));
                    assert forall|k: int| 0 <= k < cur_prs.len() implies
                        spec_pub_range_wf(#[trigger] cur_prs[k], regions@, nodes@.len() as int)
                    by {
                        if k < pre_prs.len() {
                            assert(cur_prs[k] == pre_prs[k]);
                        }
                    };
                    assert(spec_pub_ranges_wf(cur_prs, regions@, nodes@.len() as int));
                    assert forall|env: PubEnv| spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) implies (
                        #[trigger] spec_eval_node(nodes@, ptr_node as nat, env)
                            == spec_region_base(nodes@, regions@[region_idx as int], env)
                                .wrapping_add(spec_eval_node(nodes@, off_node as nat, env))
                        && (spec_eval_node(nodes@, len_node as nat, env) <= max_len)
                        && (spec_eval_node(nodes@, off_node as nat, env) as int)
                            + (spec_eval_node(nodes@, len_node as nat, env) as int)
                            <= (spec_region_len(nodes@, regions@[region_idx as int], env) as int)
                    ) by {
                        let _ = spec_eval_node(nodes@, ptr_node as nat, env);
                        let _ = spec_eval_node(nodes@, len_node as nat, env);
                        let _ = spec_eval_node(nodes@, reg.len_node as nat, env);
                    };
                    assert forall|s: SpecConcreteState|
                        #[trigger] spec_release_reg_vals(rps@, w_next, s).len()
                            == ((*cur_var as int) - (*old(cur_var) as int)) as nat
                    by {
                        assert(spec_release_reg_vals(rps@, w_next, s)
                            == spec_release_reg_vals(rps@, w_pref, s));
                    };
                    assert forall|env_v: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                        (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_v)
                            && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_v)
                            && env_v.vars.len() >= (*cur_var as nat)
                            && s1.rip == rip
                            && s2.rip == rip
                            && (forall|t: int| 0 <= t < ((*cur_var as int) - (*old(cur_var) as int)) ==>
                                #[trigger] env_v.vars[(*old(cur_var) as int) + t]
                                    == spec_release_reg_vals(rps@, w_next, s1)[t])
                            && rel_matches(
                                spec_with_pub_ranges(
                                    nodes@, regions@, old_prs, env_v,
                                    spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                                ),
                                param_env1,
                                s1,
                            )
                            && rel_matches(
                                spec_with_pub_ranges(
                                    nodes@, regions@, old_prs, env_v,
                                    spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                                ),
                                param_env2,
                                s2,
                            ))
                        implies ({
                            let rel_pre_v = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v);
                            let env_mid = spec_bind_releases_rw_pub_mem(nodes@, regions@, old_prs, cur_prs, env_v, rel_pre_v.mem, s1);
                            let rel_cur = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, ovs, env_mid);
                            let rel_w_cur = spec_with_pub_ranges(nodes@, regions@, cur_prs, env_mid, rel_cur);
                            rel_matches(rel_w_cur, param_env1, s1)
                                && (forall|m: int| 0 <= m < (wi + 1) ==> ({
                                    let wm = #[trigger] w_next[m];
                                    let ri = match wm {
                                        ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                                        ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                                    };
                                    spec_eval_one_release(s1, rps@[ri]).is_some()
                                }))
                                && ((forall|m: int| 0 <= m < (wi + 1) ==> ({
                                        let wm = #[trigger] w_next[m];
                                        let ri = match wm {
                                            ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                                            ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                                        };
                                        spec_eval_one_release(s1, rps@[ri])
                                            == spec_eval_one_release(s2, rps@[ri])
                                    }))
                                    ==> rel_matches(rel_w_cur, param_env2, s2))
                        })
                    by {
                        let pre_len = (*cur_var as int) - (*old(cur_var) as int);
                        assert forall|t: int| 0 <= t < pre_len implies
                            #[trigger] env_v.vars[(*old(cur_var) as int) + t]
                                == spec_release_reg_vals(rps@, w_pref, s1)[t]
                        by {
                            assert(spec_release_reg_vals(rps@, w_next, s1)
                                == spec_release_reg_vals(rps@, w_pref, s1));
                        };
                        lemma_m3_release_memslice_step(
                            nodes@, regions@, steps@, rdata_base, rdata@, ovs,
                            old_prs, pre_prs, cur_prs, new_pr,
                            *old(core), *core, rps@, w_pref, w_next,
                            rp_idx, region_idx, ptr_src, len_src, max_len,
                            ptr_node, off_node, len_node,
                            env_v, param_env1, param_env2, s1, s2,
                        );
                    };
                }
            }
        }
        wi += 1;
    }

    proof {
        assert(witnesses@.subrange(0, witnesses@.len() as int) =~= witnesses@);
        assert forall|env_v: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_v)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_v)
                && env_v.vars.len() >= (*cur_var as nat)
                && s1.rip == rip
                && s2.rip == rip
                && (forall|t: int| 0 <= t < ((*cur_var as int) - (*old(cur_var) as int)) ==>
                    #[trigger] env_v.vars[(*old(cur_var) as int) + t]
                        == spec_release_reg_vals(rps@, witnesses@, s1)[t])
                && rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env_v,
                        spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                    ),
                    param_env1,
                    s1,
                )
                && rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env_v,
                        spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v),
                    ),
                    param_env2,
                    s2,
                ))
            implies ({
                let new_prs = pub_ranges@.subrange(0, *pr_len as int);
                let rel_pre_v = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env_v);
                let env_out = spec_bind_releases_rw_pub_mem(nodes@, regions@, old_prs, new_prs, env_v, rel_pre_v.mem, s1);
                let rel_out = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, ovs, env_out);
                let rel_w_out = spec_with_pub_ranges(nodes@, regions@, new_prs, env_out, rel_out);
                spec_collect_releases_at_rip(rps@, s1).is_some()
                    && rel_matches(rel_w_out, param_env1, s1)
                    && (spec_collect_releases_at_rip(rps@, s1)
                        == spec_collect_releases_at_rip(rps@, s2)
                        ==> rel_matches(rel_w_out, param_env2, s2))
            })
        by {
            let ghost w_pref = witnesses@.subrange(0, witnesses@.len() as int);
            assert forall|k: int| 0 <= k < witnesses@.len() implies ({
                let wk = #[trigger] witnesses@[k];
                let ri = match wk {
                    ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                    ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                };
                spec_eval_one_release(s1, rps@[ri]).is_some()
            }) by {
                assert(w_pref[k] == witnesses@[k]);
            };
            lemma_collect_releases_from_entries(rps@, witnesses@, s1, rps@.len() as int);
            assert(rps@.subrange(0, rps@.len() as int) =~= rps@);
            if spec_collect_releases_at_rip(rps@, s1) == spec_collect_releases_at_rip(rps@, s2) {
                assert(spec_collect_releases_at_rip(rps@, s2).is_some());
                assert forall|k: int| 0 <= k < witnesses@.len() implies ({
                    let wk = #[trigger] w_pref[k];
                    let ri = match wk {
                        ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                        ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                    };
                    spec_eval_one_release(s1, rps@[ri])
                        == spec_eval_one_release(s2, rps@[ri])
                }) by {
                    let wk = w_pref[k];
                    assert(wk == witnesses@[k]);
                    let ri = match wk {
                        ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                        ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
                    };
                    lemma_collect_releases_prefix_index(rps@, s1, ri);
                    lemma_collect_releases_prefix_index(rps@, s2, ri);
                    lemma_collect_releases_prefix_index(rps@, s1, ri + 1);
                    lemma_collect_releases_prefix_index(rps@, s2, ri + 1);
                    let p1_0 = spec_collect_releases_at_rip(rps@.subrange(0, ri), s1).unwrap();
                    let p2_0 = spec_collect_releases_at_rip(rps@.subrange(0, ri), s2).unwrap();
                    assert(p1_0.len() == (k as nat));
                    assert(p2_0.len() == (k as nat));
                    assert(rps@.subrange(0, ri + 1).drop_last() =~= rps@.subrange(0, ri));
                    let p1 = spec_collect_releases_at_rip(rps@.subrange(0, ri + 1), s1).unwrap();
                    let p2 = spec_collect_releases_at_rip(rps@.subrange(0, ri + 1), s2).unwrap();
                    assert(p1 == p1_0.push(spec_eval_one_release(s1, rps@[ri]).unwrap()));
                    assert(p2 == p2_0.push(spec_eval_one_release(s2, rps@[ri]).unwrap()));
                    let full1 = spec_collect_releases_at_rip(rps@, s1).unwrap();
                    let full2 = spec_collect_releases_at_rip(rps@, s2).unwrap();
                    assert(full1[k] == p1[k]);
                    assert(full2[k] == p2[k]);
                    assert(p1[k] == p2[k]);
                };
            }
        };
    }
    true
}

proof fn lemma_count_releases_mono(
    rps: Seq<ReleasePointSpec>,
    n1: int,
    n2: int,
    rip: u64,
)
    requires
        0 <= n1 <= n2 <= rps.len(),
    ensures
        spec_count_releases_at_rip(rps.subrange(0, n1), rip)
            <= spec_count_releases_at_rip(rps.subrange(0, n2), rip),
    decreases n2 - n1,
{
    if n1 < n2 {
        let s2 = rps.subrange(0, n2);
        assert(s2.drop_last() =~= rps.subrange(0, n2 - 1));
        lemma_count_releases_mono(rps, n1, n2 - 1, rip);
    }
}

proof fn lemma_collect_releases_from_entries(
    rps: Seq<ReleasePointSpec>,
    witnesses: Seq<ReleaseWitness>,
    s: SpecConcreteState,
    m: int,
)
    requires
        0 <= m <= rps.len(),
        spec_rel_witnesses_ordered_ok(rps, witnesses, s.rip, rps.len() as int, witnesses.len() as int),
        forall|k: int| 0 <= k < witnesses.len() ==> ({
            let wk = #[trigger] witnesses[k];
            let ri = match wk {
                ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
            };
            spec_eval_one_release(s, rps[ri]).is_some()
        }),
    ensures
        spec_collect_releases_at_rip(rps.subrange(0, m), s).is_some(),
    decreases m,
{
    if m > 0 {
        let pref = rps.subrange(0, m);
        let rp_sub = rps.subrange(0, m - 1);
        assert(pref.drop_last() =~= rp_sub);
        lemma_collect_releases_from_entries(rps, witnesses, s, m - 1);
        let last = rps[m - 1];
        if last.rip == s.rip {
            let k_idx = spec_count_releases_at_rip(rp_sub, s.rip) as int;
            assert(spec_count_releases_at_rip(pref, s.rip) == (k_idx + 1) as nat);
            lemma_count_releases_mono(rps, pref.len() as int, rps.len() as int, s.rip);
            assert(rps.subrange(0, rps.len() as int) =~= rps);
            assert(k_idx < witnesses.len());
            let wk = witnesses[k_idx];
            let ri = match wk {
                ReleaseWitness::Reg { rp_idx, .. } => rp_idx as int,
                ReleaseWitness::MemSlice { rp_idx, .. } => rp_idx as int,
            };
            if ri < m - 1 {
                lemma_count_releases_mono(rps, ri + 1, m - 1, s.rip);
                let sub_ri_p1 = rps.subrange(0, ri + 1);
                assert(sub_ri_p1.drop_last() =~= rps.subrange(0, ri));
                assert(spec_count_releases_at_rip(sub_ri_p1, s.rip) == (k_idx + 1) as nat);
                assert(false);
            } else if ri >= m {
                lemma_count_releases_mono(rps, m, ri, s.rip);
                assert(false);
            }
            assert(ri == m - 1);
        }
    }
}

// ============================================================================
// 4. `PubMemRange` Access Containment & Secret-Store Survival
// ============================================================================

/// Checks that dynamic/constant access `[mc.addr_node, mc.addr_node + w)` lies inside
/// `pub_ranges[prac.pub_range_idx]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub fn check_pub_range_access_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    w: Width,
    mc: &MemAccessCert,
    prac: &PubRangeAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), regions@, nodes@.len() as int),
        (mc.region_idx as usize) < regions.len(),
        (mc.addr_node as usize) < nodes.len(),
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w, *mc, env),
    ensures
        ok ==> (
            (prac.pub_range_idx as usize) < pr_len
            && pub_ranges@[prac.pub_range_idx as int].region_idx == mc.region_idx
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                ==> ({
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let pr = pub_ranges@[prac.pub_range_idx as int];
                    (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1
                    && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                        spec_addr_in_pub_range(nodes@, regions@, pr, env, #[trigger] ((ea + k) as u64)))
                }))
        ),
{
    let pri = prac.pub_range_idx as usize;
    if pri >= pr_len {
        return false;
    }
    let pr = pub_ranges[pri];
    if pr.region_idx != mc.region_idx {
        return false;
    }
    let wb_u64 = w.byte_len() as u64;
    let reg = regions[mc.region_idx as usize];
    proof {
        assert(spec_pub_range_wf(pub_ranges@.subrange(0, pr_len as int)[pri as int], regions@, nodes@.len() as int));
        assert(spec_region_wf(reg, nodes@.len() as int));
    }

    match mc.const_off {
        Some(c_off) => {
            let c_off_u64 = c_off as u64;
            if let (SymNode::Const(pr_off), SymNode::Const(pr_len_v)) = (
                nodes[pr.off_node as usize],
                nodes[pr.len_node as usize],
            ) {
                if c_off_u64 >= pr_off
                    && (c_off_u64 - pr_off) <= u64::MAX - wb_u64
                    && (c_off_u64 - pr_off) + wb_u64 <= pr_len_v
                {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                            implies ({
                                let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                                (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1
                                && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                                    spec_addr_in_pub_range(nodes@, regions@, pr, env, #[trigger] ((ea + k) as u64)))
                            })
                        by {
                            assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                            lemma_eval_const_node(nodes@, pr.off_node as nat, pr_off, env);
                            lemma_eval_const_node(nodes@, pr.len_node as nat, pr_len_v, env);
                        };
                    }
                    return true;
                }
                return false;
            }
            if (mc.off_node as usize) >= nodes.len() {
                return false;
            }
            let Some(cs) = check_node_proves_const_exec(nodes, steps, None, mc.off_node) else {
                return false;
            };
            if cs != c_off_u64 {
                return false;
            }
            if !check_nodes_ule_exec(nodes, steps, prac.lo_ule_step, pr.off_node, mc.off_node) {
                return false;
            }
            if (prac.access_end_node as usize) >= nodes.len() {
                return false;
            }
            if c_off_u64 > u64::MAX - wb_u64 {
                return false;
            }
            let c_end = c_off_u64 + wb_u64;
            let Some(ae_c) = check_node_proves_const_exec(nodes, steps, None, prac.access_end_node) else {
                return false;
            };
            if ae_c != c_end || sym_node_eq(nodes[pr.len_node as usize], SymNode::Const(0)) {
                return false;
            }
            if (prac.range_end_node as usize) >= nodes.len() {
                return false;
            }
            let Some(nos) = prac.range_end_no_ovf_step else { return false; };
            if (nos as usize) >= steps.len() {
                return false;
            }
            let novf_ok = match steps[nos as usize].out {
                Constraint::NoOverflowAdd { a, b } =>
                    (a == pr.off_node && b == pr.len_node) || (a == pr.len_node && b == pr.off_node),
                _ => false,
            };
            let is_add = match nodes[prac.range_end_node as usize] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                    (a == pr.off_node && b == pr.len_node) || (a == pr.len_node && b == pr.off_node),
                _ => false,
            };
            if !novf_ok || !is_add {
                return false;
            }
            if !check_nodes_ule_exec(nodes, steps, prac.hi_ule_step, prac.access_end_node, prac.range_end_node) {
                return false;
            }
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    implies ({
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                            spec_addr_in_pub_range(nodes@, regions@, pr, env, #[trigger] ((ea + k) as u64)))
                    })
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                    assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
                    let p_off = spec_eval_node(nodes@, pr.off_node as nat, env);
                    let p_len = spec_eval_node(nodes@, pr.len_node as nat, env);
                    let moff = spec_eval_node(nodes@, mc.off_node as nat, env);
                    let a_end = spec_eval_node(nodes@, prac.access_end_node as nat, env);
                    let r_end = spec_eval_node(nodes@, prac.range_end_node as nat, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    assert(moff == c_off_u64);
                    assert(a_end == c_end);
                    assert(p_off <= moff);
                    match nodes@[prac.range_end_node as int] {
                        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                            lemma_eval_alu_val_node(
                                nodes@, num_vars as int, prac.range_end_node as nat, AluOp::Add, Width::W64, a, b, false, env,
                            );
                            if a == pr.off_node {
                                lemma_alu_w64_val_props(p_off, p_len);
                            } else {
                                lemma_alu_w64_val_props(p_len, p_off);
                            }
                        }
                        _ => {}
                    }
                    assert((r_end as int) == (p_off as int) + (p_len as int));
                    assert(a_end <= r_end);
                    assert forall|k: int| 0 <= k < w.spec_bytes() implies
                        spec_addr_in_pub_range(nodes@, regions@, pr, env, #[trigger] ((ea + k) as u64))
                    by {
                        let ak = (ea + k) as u64;
                        assert(spec_region_contains(rbase, rlen, ak));
                    };
                };
            }
            true
        }
        None => {
            if (mc.off_node as usize) >= nodes.len() {
                return false;
            }
            if !check_node_sum64_exec(
                nodes, num_vars, steps, reg.base_node, mc.off_node, mc.off_add_node, mc.addr_node, mc.off_eq_step,
            ) {
                return false;
            }
            if (prac.access_end_node as usize) >= nodes.len() {
                return false;
            }
            let wb_const_node = match nodes[prac.access_end_node as usize] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                    if a == mc.off_node { b } else if b == mc.off_node { a } else { return false; },
                _ => return false,
            };
            if (wb_const_node as usize) >= nodes.len()
                || !sym_node_eq(nodes[wb_const_node as usize], SymNode::Const(wb_u64))
            {
                return false;
            }
            if !check_subrange_contained_exec(
                nodes, num_vars, steps,
                mc.off_node, wb_const_node,
                pr.off_node, pr.len_node,
                prac.lo_ule_step,
                prac.access_end_node, prac.access_end_no_ovf_step,
                prac.range_end_node, prac.range_end_no_ovf_step,
                prac.hi_ule_step,
            ) {
                return false;
            }
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    implies ({
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1
                        && (forall|k: int| 0 <= k < w.spec_bytes() ==>
                            spec_addr_in_pub_range(nodes@, regions@, pr, env, #[trigger] ((ea + k) as u64)))
                    })
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, w, *mc, env));
                    lemma_eval_const_node(nodes@, wb_const_node as nat, wb_u64, env);
                    let rbase = spec_region_base(nodes@, reg, env);
                    let rlen = spec_region_len(nodes@, reg, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let moff = spec_eval_node(nodes@, mc.off_node as nat, env);
                    let p_off = spec_eval_node(nodes@, pr.off_node as nat, env);
                    let p_len = spec_eval_node(nodes@, pr.len_node as nat, env);
                    assert(ea == rbase.wrapping_add(moff));
                    assert((ea + 0) as u64 == ea);
                    assert(spec_region_contains(rbase, rlen, ea));
                    assert(((rbase as int) + (moff as int) > (u64::MAX as int)) ==> rbase.wrapping_add(moff) < rbase) by (bit_vector);
                    assert((ea as int) == (rbase as int) + (moff as int));
                    assert((p_off as int) <= (moff as int) && (moff as int) + (wb_u64 as int) <= (p_off as int) + (p_len as int));
                    assert forall|k: int| 0 <= k < w.spec_bytes() implies
                        spec_addr_in_pub_range(nodes@, regions@, pr, env, #[trigger] ((ea + k) as u64))
                    by {
                        let ak = (ea + k) as u64;
                        assert(spec_region_contains(rbase, rlen, ak));
                    };
                };
            }
            true
        }
    }
}

/// Checks if a `PubRangeSurviveCert` proves store `[write_mc.addr_node, +w)` is disjoint from `pr`.
#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
pub(crate) fn check_pub_range_survive_cert_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    w: Width,
    write_mc: &MemAccessCert,
    pr: PubMemRange,
    sc: &PubRangeSurviveCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        (write_mc.region_idx as usize) < regions.len(),
        (write_mc.addr_node as usize) < nodes.len(),
        spec_pub_range_wf(pr, regions@, nodes@.len() as int),
        pr.region_idx == write_mc.region_idx,
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w, *write_mc, env),
    ensures
        ok ==> forall|env: PubEnv, k: int|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && 0 <= k && k < w.spec_bytes()
            ==> !spec_addr_in_pub_range(
                nodes@, regions@, pr, env,
                #[trigger] ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
            ),
{
    let reg = regions[write_mc.region_idx as usize];
    let wb_u64 = w.byte_len() as u64;
    if (write_mc.off_node as usize) >= nodes.len() {
        return false;
    }
    proof {
        assert(spec_region_wf(reg, nodes@.len() as int));
    }
    match write_mc.const_off {
        Some(c_off) => {
            let Some(cs) = check_node_proves_const_exec(nodes, steps, None, write_mc.off_node) else {
                return false;
            };
            if cs != (c_off as u64) {
                return false;
            }
        }
        None => {
            if !check_node_sum64_exec(
                nodes, num_vars, steps, reg.base_node,
                write_mc.off_node, write_mc.off_add_node, write_mc.addr_node, write_mc.off_eq_step,
            ) {
                return false;
            }
        }
    }
    if sc.write_before_range {
        if (sc.w_end_node as usize) >= nodes.len() {
            return false;
        }
        let wb_const_node = match nodes[sc.w_end_node as usize] {
            SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                if a == write_mc.off_node { b } else if b == write_mc.off_node { a } else { return false; },
            _ => return false,
        };
        if (wb_const_node as usize) >= nodes.len()
            || !sym_node_eq(nodes[wb_const_node as usize], SymNode::Const(wb_u64))
        {
            return false;
        }
        if !check_no_overflow_and_ule_exec(
            nodes, num_vars, steps,
            write_mc.off_node, wb_const_node,
            sc.w_end_node, sc.w_end_no_ovf_step,
            pr.off_node, sc.disj_ule_step,
        ) {
            return false;
        }
        proof {
            assert forall|env: PubEnv, k: int|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && 0 <= k && k < w.spec_bytes()
                implies !spec_addr_in_pub_range(
                    nodes@, regions@, pr, env,
                    #[trigger] ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
                )
            by {
                assert(spec_mem_access_valid(nodes@, regions@, w, *write_mc, env));
                lemma_eval_const_node(nodes@, wb_const_node as nat, wb_u64, env);
                let rbase = spec_region_base(nodes@, reg, env);
                let rlen = spec_region_len(nodes@, reg, env);
                let ea = spec_eval_node(nodes@, write_mc.addr_node as nat, env);
                let woff = spec_eval_node(nodes@, write_mc.off_node as nat, env);
                let p_off = spec_eval_node(nodes@, pr.off_node as nat, env);
                let p_len = spec_eval_node(nodes@, pr.len_node as nat, env);
                assert((ea + 0) as u64 == ea);
                assert(spec_region_contains(rbase, rlen, ea));
                if write_mc.const_off.is_none() {
                    assert(ea == rbase.wrapping_add(woff));
                    assert(((rbase as int) + (woff as int) > (u64::MAX as int)) ==> rbase.wrapping_add(woff) < rbase) by (bit_vector);
                }
                assert((ea as int) == (rbase as int) + (woff as int));
                assert((woff as int) + (wb_u64 as int) <= (p_off as int));
                let wk = (ea + k) as u64;
                assert(spec_region_contains(rbase, rlen, wk));
                assert((wk as int) - (rbase as int) < (p_off as int));
            };
        }
        true
    } else {
        if !check_no_overflow_and_ule_exec(
            nodes, num_vars, steps,
            pr.off_node, pr.len_node,
            sc.pr_end_node, sc.pr_end_no_ovf_step,
            write_mc.off_node, sc.disj_ule_step,
        ) {
            return false;
        }
        proof {
            assert forall|env: PubEnv, k: int|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && 0 <= k && k < w.spec_bytes()
                implies !spec_addr_in_pub_range(
                    nodes@, regions@, pr, env,
                    #[trigger] ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
                )
            by {
                assert(spec_mem_access_valid(nodes@, regions@, w, *write_mc, env));
                let rbase = spec_region_base(nodes@, reg, env);
                let rlen = spec_region_len(nodes@, reg, env);
                let ea = spec_eval_node(nodes@, write_mc.addr_node as nat, env);
                let woff = spec_eval_node(nodes@, write_mc.off_node as nat, env);
                let p_off = spec_eval_node(nodes@, pr.off_node as nat, env);
                let p_len = spec_eval_node(nodes@, pr.len_node as nat, env);
                assert((ea + 0) as u64 == ea);
                assert(spec_region_contains(rbase, rlen, ea));
                if write_mc.const_off.is_none() {
                    assert(ea == rbase.wrapping_add(woff));
                    assert(((rbase as int) + (woff as int) > (u64::MAX as int)) ==> rbase.wrapping_add(woff) < rbase) by (bit_vector);
                }
                assert((ea as int) == (rbase as int) + (woff as int));
                assert((p_off as int) + (p_len as int) <= (woff as int));
                let wk = (ea + k) as u64;
                assert(spec_region_contains(rbase, rlen, wk));
                assert((wk as int) - (rbase as int) >= (p_off as int) + (p_len as int));
            };
        }
        true
    }
}

pub open spec fn spec_pub_range_in_seq(pr: PubMemRange, prs: Seq<PubMemRange>) -> bool {
    exists|m: int| 0 <= m < prs.len() && #[trigger] prs[m] == pr
}

/// Drops any `PubMemRange` that may overlap a store `[write_mc.addr_node, +w)`, preserving all
/// ranges in other regions, const-disjoint same-region ranges, and ranges proven disjoint by `survives`.
#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
pub fn filter_pub_ranges_after_secret_store_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    w: Width,
    write_mc: &MemAccessCert,
    survives: &[PubRangeSurviveCert],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
        (write_mc.region_idx as usize) < regions.len(),
        (write_mc.addr_node as usize) < nodes.len(),
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w, *write_mc, env),
    ensures
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(pr_len) <= *old(pr_len)
            && *final(pr_len) <= MAX_PUB_RANGES
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions@, nodes@.len() as int)
            && (forall|j: int| 0 <= j < *final(pr_len) ==>
                spec_pub_range_in_seq(
                    #[trigger] final(pub_ranges)@[j],
                    old(pub_ranges)@.subrange(0, *old(pr_len) as int),
                ))
            && (forall|env: PubEnv, k: int|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && 0 <= k && k < w.spec_bytes()
                ==> !spec_addr_in_pub_ranges(
                    nodes@, regions@,
                    final(pub_ranges)@.subrange(0, *final(pr_len) as int),
                    env,
                    #[trigger] ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
                ))
        ),
{
    let orig_len = *pr_len;
    let ghost orig_prs = old(pub_ranges)@.subrange(0, orig_len as int);
    let mut tmp = [PubMemRange { region_idx: 0, off_node: 0, len_node: 0 }; MAX_PUB_RANGES];
    let mut keep_len: usize = 0;
    let wb_u64 = w.byte_len() as u64;
    let w_ridx = write_mc.region_idx;

    let mut i: usize = 0;
    while i < orig_len
        invariant
            0 <= i <= orig_len,
            orig_len <= MAX_PUB_RANGES,
            keep_len <= i,
            tmp@.len() == MAX_PUB_RANGES,
            pub_ranges@.subrange(0, orig_len as int) == orig_prs,
            spec_nodes_wf(nodes@, num_vars as int),
            spec_regions_wf(regions@, nodes@.len() as int),
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            spec_pub_ranges_wf(orig_prs, regions@, nodes@.len() as int),
            (write_mc.region_idx as usize) < regions.len(),
            w_ridx == write_mc.region_idx,
            (w_ridx as usize) < regions.len(),
            (write_mc.addr_node as usize) < nodes.len(),
            wb_u64 == w.spec_bytes(),
            forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w, *write_mc, env),
            forall|j: int| 0 <= j < keep_len ==>
                exists|m: int| 0 <= m < i && #[trigger] tmp@[j] == orig_prs[m],
            forall|j: int| 0 <= j < keep_len ==>
                spec_pub_range_wf(#[trigger] tmp@[j], regions@, nodes@.len() as int),
            forall|j: int, env: PubEnv, k: int|
                0 <= j < keep_len
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && 0 <= k && k < w.spec_bytes()
                ==> !spec_addr_in_pub_range(
                    nodes@, regions@, #[trigger] tmp@[j], env,
                    #[trigger] ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
                ),
        decreases orig_len - i,
    {
        let pr = pub_ranges[i];
        proof {
            assert(pr == orig_prs[i as int]);
            assert(spec_pub_range_wf(orig_prs[i as int], regions@, nodes@.len() as int));
            assert((pr.region_idx as int) < regions@.len());
            assert((w_ridx as int) < regions@.len());
        }
        let mut keep = false;
        if pr.region_idx != w_ridx {
            keep = true;
            proof {
                let r_pr = pr.region_idx as int;
                let r_w = w_ridx as int;
                assert(r_pr != r_w);
                assert(spec_region_wf(regions@[r_pr], nodes@.len() as int));
                assert(spec_region_wf(regions@[r_w], nodes@.len() as int));
                assert(!spec_regions_may_overlap(regions@[r_pr].kind, regions@[r_w].kind));
                assert forall|env: PubEnv, k: int|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && 0 <= k && k < w.spec_bytes()
                    implies !spec_addr_in_pub_range(
                        nodes@, regions@, pr, env,
                        #[trigger] ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
                    )
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, w, *write_mc, env));
                    assert(spec_ranges_disjoint(
                        spec_region_base(nodes@, regions@[r_pr], env),
                        spec_region_len(nodes@, regions@[r_pr], env) as nat,
                        spec_region_base(nodes@, regions@[r_w], env),
                        spec_region_len(nodes@, regions@[r_w], env) as nat,
                    ));
                    let ea = spec_eval_node(nodes@, write_mc.addr_node as nat, env);
                    let ak = (ea + k) as u64;
                    assert(spec_region_contains(
                        spec_region_base(nodes@, regions@[r_w], env),
                        spec_region_len(nodes@, regions@[r_w], env),
                        ak,
                    ));
                };
            }
        } else {
            if let (Some(w_c_off), SymNode::Const(p_off), SymNode::Const(p_len)) = (
                write_mc.const_off,
                nodes[pr.off_node as usize],
                nodes[pr.len_node as usize],
            ) {
                let w_off = w_c_off as u64;
                if (w_off <= u64::MAX - wb_u64 && w_off + wb_u64 <= p_off)
                    || (p_off <= u64::MAX - p_len && p_off + p_len <= w_off)
                {
                    keep = true;
                    proof {
                        assert forall|env: PubEnv, k: int|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                                && 0 <= k && k < w.spec_bytes()
                            implies !spec_addr_in_pub_range(
                                nodes@, regions@, pr, env,
                                #[trigger] ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
                            )
                        by {
                            assert(spec_mem_access_valid(nodes@, regions@, w, *write_mc, env));
                            lemma_eval_const_node(nodes@, pr.off_node as nat, p_off, env);
                            lemma_eval_const_node(nodes@, pr.len_node as nat, p_len, env);
                            let ea = spec_eval_node(nodes@, write_mc.addr_node as nat, env);
                            let ak = (ea + k) as u64;
                            let rbase = spec_region_base(nodes@, regions@[pr.region_idx as int], env);
                            let rlen = spec_region_len(nodes@, regions@[pr.region_idx as int], env);
                            assert(spec_region_contains(rbase, rlen, ak));
                        };
                    }
                }
            }
            if !keep {
                let mut si: usize = 0;
                while si < survives.len()
                    invariant
                        0 <= si <= survives@.len(),
                        spec_nodes_wf(nodes@, num_vars as int),
                        spec_regions_wf(regions@, nodes@.len() as int),
                        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
                        (write_mc.region_idx as usize) < regions.len(),
                        w_ridx == write_mc.region_idx,
                        (w_ridx as usize) < regions.len(),
                        (write_mc.addr_node as usize) < nodes.len(),
                        spec_pub_range_wf(pr, regions@, nodes@.len() as int),
                        pr.region_idx == w_ridx,
                        pr.region_idx == write_mc.region_idx,
                        forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                            ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w, *write_mc, env),
                        keep ==> forall|env: PubEnv, k: int|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                                && 0 <= k && k < w.spec_bytes()
                            ==> !spec_addr_in_pub_range(
                                nodes@, regions@, pr, env,
                                #[trigger] ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
                            ),
                    decreases survives@.len() - si,
                {
                    let sc = survives[si];
                    if (sc.pub_range_idx as usize) == i
                        && check_pub_range_survive_cert_exec(
                            nodes, num_vars, regions, rdata_base, rdata, steps, w, write_mc, pr, &sc,
                        )
                    {
                        keep = true;
                        break;
                    }
                    si += 1;
                }
            }
        }
        if keep {
            tmp[keep_len] = pr;
            keep_len += 1;
        }
        i += 1;
    }

    let mut c: usize = 0;
    while c < keep_len
        invariant
            0 <= c <= keep_len,
            keep_len <= orig_len,
            orig_len <= MAX_PUB_RANGES,
            pub_ranges@.len() == MAX_PUB_RANGES,
            tmp@.len() == MAX_PUB_RANGES,
            forall|j: int| 0 <= j < c ==> #[trigger] pub_ranges@[j] == tmp@[j],
        decreases keep_len - c,
    {
        pub_ranges[c] = tmp[c];
        c += 1;
    }
    *pr_len = keep_len;
    proof {
        reveal(spec_addr_in_pub_ranges);
        assert(*pr_len == keep_len);
        assert(pub_ranges@.subrange(0, *pr_len as int) =~= tmp@.subrange(0, keep_len as int));
        let ghost orig_sub = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
        assert forall|j: int| 0 <= j < *pr_len implies
            spec_pub_range_in_seq(#[trigger] pub_ranges@[j], orig_sub)
        by {
            assert(pub_ranges@[j] == tmp@[j]);
            let m = choose|m: int| 0 <= m < orig_len && tmp@[j] == orig_prs[m];
            assert(orig_sub[m] == pub_ranges@[j]);
        };
        assert forall|j: int| 0 <= j < *pr_len implies
            spec_pub_range_wf(#[trigger] pub_ranges@.subrange(0, *pr_len as int)[j], regions@, nodes@.len() as int)
        by {
            assert(pub_ranges@.subrange(0, *pr_len as int)[j] == tmp@[j]);
        };
        assert forall|env: PubEnv, k: int|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && 0 <= k && k < w.spec_bytes()
            implies !spec_addr_in_pub_ranges(
                nodes@, regions@, pub_ranges@.subrange(0, *pr_len as int), env,
                #[trigger] ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
            )
        by {
            assert forall|j: int| 0 <= j < *pr_len implies
                !spec_addr_in_pub_range(
                    nodes@, regions@, #[trigger] pub_ranges@.subrange(0, *pr_len as int)[j], env,
                    ((spec_eval_node(nodes@, write_mc.addr_node as nat, env) + k) as u64),
                )
            by {
                assert(pub_ranges@.subrange(0, *pr_len as int)[j] == tmp@[j]);
            };
        };
        assert(pub_ranges@.len() == MAX_PUB_RANGES);
        assert(*pr_len <= *old(pr_len));
        assert(*pr_len <= MAX_PUB_RANGES);
        assert(spec_pub_ranges_wf(pub_ranges@.subrange(0, *pr_len as int), regions@, nodes@.len() as int));
    }
    true
}

/// Checks `nodes[sum_node] == nodes[a_node] + nodes[b_node]` in 64-bit arithmetic without unsigned overflow.
#[verifier::rlimit(35)]
pub fn check_no_ovf_add64_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    a_node: u16,
    b_node: u16,
    sum_node: u16,
    no_ovf_step: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (a_node as usize) < nodes.len(),
        (b_node as usize) < nodes.len(),
        (sum_node as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                (#[trigger] spec_eval_node(nodes@, sum_node as nat, env) as int)
                    == (spec_eval_node(nodes@, a_node as nat, env) as int)
                        + (spec_eval_node(nodes@, b_node as nat, env) as int),
{
    if sym_node_eq(nodes[b_node as usize], SymNode::Const(0)) && sum_node == a_node {
        proof {
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                implies (#[trigger] spec_eval_node(nodes@, sum_node as nat, env) as int)
                    == (spec_eval_node(nodes@, a_node as nat, env) as int)
                        + (spec_eval_node(nodes@, b_node as nat, env) as int)
            by {
                lemma_eval_const_node(nodes@, b_node as nat, 0u64, env);
            };
        }
        return true;
    }
    if let (SymNode::Const(ca), SymNode::Const(cb), SymNode::Const(cs)) = (
        nodes[a_node as usize],
        nodes[b_node as usize],
        nodes[sum_node as usize],
    ) {
        if ca <= u64::MAX - cb && cs == ca + cb {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies (#[trigger] spec_eval_node(nodes@, sum_node as nat, env) as int)
                        == (spec_eval_node(nodes@, a_node as nat, env) as int)
                            + (spec_eval_node(nodes@, b_node as nat, env) as int)
                by {
                    lemma_eval_const_node(nodes@, a_node as nat, ca, env);
                    lemma_eval_const_node(nodes@, b_node as nat, cb, env);
                    lemma_eval_const_node(nodes@, sum_node as nat, cs, env);
                };
            }
            return true;
        }
    }
    let Some(nos) = no_ovf_step else { return false; };
    if (nos as usize) >= steps.len() {
        return false;
    }
    let sum_is_ab = match nodes[sum_node as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
            (a == a_node && b == b_node) || (a == b_node && b == a_node),
        _ => false,
    };
    let novf_ok = match steps[nos as usize].out {
        Constraint::NoOverflowAdd { a, b } =>
            (a == a_node && b == b_node) || (a == b_node && b == a_node),
        _ => false,
    };
    if !sum_is_ab || !novf_ok {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies (#[trigger] spec_eval_node(nodes@, sum_node as nat, env) as int)
                == (spec_eval_node(nodes@, a_node as nat, env) as int)
                    + (spec_eval_node(nodes@, b_node as nat, env) as int)
        by {
            assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
            let va = spec_eval_node(nodes@, a_node as nat, env);
            let vb = spec_eval_node(nodes@, b_node as nat, env);
            match nodes@[sum_node as int] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                    lemma_eval_alu_val_node(
                        nodes@, num_vars as int, sum_node as nat, AluOp::Add, Width::W64, a, b, false, env,
                    );
                    if a == a_node {
                        lemma_alu_w64_val_props(va, vb);
                    } else {
                        lemma_alu_w64_val_props(vb, va);
                    }
                }
                _ => {}
            }
        };
    }
    true
}

/// Applies a verified public write (`PubRangeWriteCert`) to `pub_ranges[0..*pr_len]`,
/// creating or extending/prepending a `PubMemRange` ONLY from the public written range
/// `[write_mc.addr_node, +w)` and pre-existing `pub_ranges`.
#[verifier::spinoff_prover]
#[verifier::rlimit(75)]
pub fn apply_pub_range_write_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    cur_var: u16,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    w: Width,
    write_mc: &MemAccessCert,
    prw: &crate::symbolic::cert::PubRangeWriteCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
        spec_pub_ranges_var_bounds_ok(nodes@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), cur_var),
        (write_mc.region_idx as usize) < regions.len(),
        (write_mc.addr_node as usize) < nodes.len(),
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
            ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w, *write_mc, env),
    ensures
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(pr_len) <= MAX_PUB_RANGES
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions@, nodes@.len() as int)
            && spec_pub_ranges_var_bounds_ok(nodes@, final(pub_ranges)@.subrange(0, *final(pr_len) as int), cur_var)
            && (forall|j: int| 0 <= j < *final(pr_len) ==>
                spec_pub_range_in_seq(
                    #[trigger] final(pub_ranges)@[j],
                    old(pub_ranges)@.subrange(0, *old(pr_len) as int),
                ) || final(pub_ranges)@[j].region_idx == write_mc.region_idx)
            && (forall|env: PubEnv, a: u64|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_addr_in_pub_ranges(
                        nodes@, regions@,
                        final(pub_ranges)@.subrange(0, *final(pr_len) as int),
                        env, a,
                    )
                ==> (
                    spec_addr_in_pub_ranges(
                        nodes@, regions@,
                        old(pub_ranges)@.subrange(0, *old(pr_len) as int),
                        env, a,
                    )
                    || (
                        (spec_eval_node(nodes@, write_mc.addr_node as nat, env) as int) <= (a as int)
                        && (a as int) < (spec_eval_node(nodes@, write_mc.addr_node as nat, env) as int) + w.spec_bytes()
                    )
                ))
        ),
{
    let orig_len = *pr_len;
    let ghost orig_prs = old(pub_ranges)@.subrange(0, orig_len as int);
    let ridx = write_mc.region_idx;
    let reg = regions[ridx as usize];
    if !region_uses_overrides_exec(reg.kind) || reg.is_dma {
        return false;
    }
    if (prw.new_off_node as usize) >= nodes.len()
        || (prw.new_len_node as usize) >= nodes.len()
        || (prw.write_off_node as usize) >= nodes.len()
        || (prw.write_len_node as usize) >= nodes.len()
        || (prw.write_end_node as usize) >= nodes.len()
        || (prw.old_end_node as usize) >= nodes.len()
        || (prw.new_end_node as usize) >= nodes.len()
    {
        return false;
    }
    if var_bounds[prw.new_off_node as usize] > cur_var || var_bounds[prw.new_len_node as usize] > cur_var {
        return false;
    }
    let wb_u64 = w.byte_len() as u64;
    if !sym_node_eq(nodes[prw.write_len_node as usize], SymNode::Const(wb_u64)) {
        return false;
    }
    proof {
        assert(spec_region_wf(reg, nodes@.len() as int));
    }
    match write_mc.const_off {
        Some(c_off) => {
            let Some(cs) = check_node_proves_const_exec(nodes, steps, None, prw.write_off_node) else {
                return false;
            };
            if cs != (c_off as u64) {
                return false;
            }
        }
        None => {
            if prw.write_off_node != write_mc.off_node || (write_mc.off_node as usize) >= nodes.len() {
                return false;
            }
            if !check_node_sum64_exec(
                nodes, num_vars, steps,
                reg.base_node, write_mc.off_node, write_mc.off_add_node, write_mc.addr_node, write_mc.off_eq_step,
            ) {
                return false;
            }
        }
    }
    if let RegionDefault::StridedSecretRanges { stride, .. } = reg.default_class {
        if stride == 0 {
            return false;
        }
        let stride_u64 = stride as u64;
        let single_slot_ok = match (
            nodes[prw.new_off_node as usize],
            nodes[prw.new_len_node as usize],
        ) {
            (SymNode::Const(no), SymNode::Const(nl)) => {
                nl == 0 || (nl <= u64::MAX - no && (no / stride_u64) == ((no + nl - 1) / stride_u64))
            }
            (_, SymNode::Const(nl)) => {
                if !matches!(prw.mode, crate::symbolic::cert::PubRangeWriteMode::Create | crate::symbolic::cert::PubRangeWriteMode::Extend) {
                    false
                } else if matches!(prw.mode, crate::symbolic::cert::PubRangeWriteMode::Create) {
                    if let Some(ss) = write_mc.stride_slot {
                        ss.stride == stride
                            && (ss.start_off % stride) == 0
                            && wb_u64 <= stride_u64
                            && (ss.field_off as u64) <= stride_u64 - wb_u64
                    } else if let Some(sr) = write_mc.sub_range {
                        sr.lo < sr.hi && ((sr.lo as u64) / stride_u64) == (((sr.hi - 1) as u64) / stride_u64)
                    } else {
                        false
                    }
                } else if let Some(ss) = write_mc.stride_slot {
                    ss.stride == stride
                        && (ss.start_off % stride) == 0
                        && wb_u64 <= stride_u64
                        && (ss.field_off as u64) <= stride_u64 - wb_u64
                        && nl <= (ss.field_off as u64) + wb_u64
                } else {
                    false
                }
            }
            _ => {
                if !matches!(prw.mode, crate::symbolic::cert::PubRangeWriteMode::Create) {
                    false
                } else if let Some(ss) = write_mc.stride_slot {
                    ss.stride == stride
                        && (ss.start_off % stride) == 0
                        && wb_u64 <= stride_u64
                        && (ss.field_off as u64) <= stride_u64 - wb_u64
                } else if let Some(sr) = write_mc.sub_range {
                    sr.lo < sr.hi && ((sr.lo as u64) / stride_u64) == (((sr.hi - 1) as u64) / stride_u64)
                } else {
                    false
                }
            }
        };
        if !single_slot_ok {
            return false;
        }
    }
    let new_pr = PubMemRange {
        region_idx: ridx,
        off_node: prw.new_off_node,
        len_node: prw.new_len_node,
    };
    proof {
        assert(spec_region_wf(reg, nodes@.len() as int));
        assert(spec_pub_range_wf(new_pr, regions@, nodes@.len() as int));
    }

    match prw.mode {
        crate::symbolic::cert::PubRangeWriteMode::Create => {
            if orig_len >= MAX_PUB_RANGES {
                return false;
            }
            if !check_subrange_contained_exec(
                nodes, num_vars, steps,
                prw.new_off_node, prw.new_len_node,
                prw.write_off_node, prw.write_len_node,
                prw.lo_ule_step,
                prw.new_end_node, prw.new_end_no_ovf_step,
                prw.write_end_node, prw.write_end_no_ovf_step,
                prw.hi_ule_step,
            ) {
                return false;
            }
            pub_ranges[orig_len] = new_pr;
            *pr_len = orig_len + 1;
            proof {
                let post_prs = pub_ranges@.subrange(0, *pr_len as int);
                assert forall|i: int| 0 <= i < post_prs.len() implies
                    spec_pub_range_wf(#[trigger] post_prs[i], regions@, nodes@.len() as int)
                by {
                    if i < (orig_len as int) {
                        assert(post_prs[i] == orig_prs[i]);
                    }
                };
                assert forall|i: int| 0 <= i < post_prs.len() implies (
                    spec_node_var_bound(nodes@, (#[trigger] post_prs[i]).off_node as nat) <= cur_var
                    && spec_node_var_bound(nodes@, post_prs[i].len_node as nat) <= cur_var
                ) by {
                    if i < (orig_len as int) {
                        assert(post_prs[i] == orig_prs[i]);
                    }
                };
                assert forall|j: int| 0 <= j < *pr_len implies
                    spec_pub_range_in_seq(#[trigger] pub_ranges@[j], orig_prs)
                        || pub_ranges@[j].region_idx == write_mc.region_idx
                by {
                    assert(pub_ranges@[j] == post_prs[j]);
                    if j < (orig_len as int) {
                        assert(orig_prs[j] == post_prs[j]);
                    }
                };
                assert forall|env: PubEnv, a: u64|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_addr_in_pub_ranges(nodes@, regions@, post_prs, env, a)
                    implies (
                        spec_addr_in_pub_ranges(nodes@, regions@, orig_prs, env, a)
                        || (
                            (spec_eval_node(nodes@, write_mc.addr_node as nat, env) as int) <= (a as int)
                            && (a as int) < (spec_eval_node(nodes@, write_mc.addr_node as nat, env) as int) + w.spec_bytes()
                        )
                    )
                by {
                    reveal(spec_addr_in_pub_ranges);
                    let j = choose|j: int| 0 <= j < post_prs.len()
                        && spec_addr_in_pub_range(nodes@, regions@, #[trigger] post_prs[j], env, a);
                    if j < (orig_len as int) {
                        assert(post_prs[j] == orig_prs[j]);
                        lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, j);
                    } else {
                        assert(post_prs[j] == new_pr);
                        assert(spec_mem_access_valid(nodes@, regions@, w, *write_mc, env));
                        lemma_eval_const_node(nodes@, prw.write_len_node as nat, wb_u64, env);
                        let rbase = spec_region_base(nodes@, reg, env);
                        let rlen = spec_region_len(nodes@, reg, env);
                        let w_ea = spec_eval_node(nodes@, write_mc.addr_node as nat, env);
                        let w_off = spec_eval_node(nodes@, prw.write_off_node as nat, env);
                        if write_mc.const_off.is_none() {
                            assert(w_ea == rbase.wrapping_add(w_off));
                            assert((w_ea + 0) as u64 == w_ea);
                            assert(spec_region_contains(rbase, rlen, w_ea));
                            assert(((rbase as int) + (w_off as int) > (u64::MAX as int)) ==> rbase.wrapping_add(w_off) < rbase) by (bit_vector);
                        }
                        assert((w_ea as int) == (rbase as int) + (w_off as int));
                        let _w_end = spec_eval_node(nodes@, prw.write_end_node as nat, env);
                        let _n_end = spec_eval_node(nodes@, prw.new_end_node as nat, env);
                        let _n_off = spec_eval_node(nodes@, prw.new_off_node as nat, env);
                        let _n_len = spec_eval_node(nodes@, prw.new_len_node as nat, env);
                    }
                };
            }
            true
        }
        crate::symbolic::cert::PubRangeWriteMode::Extend => {
            let ti = prw.target_range_idx as usize;
            if ti >= orig_len {
                return false;
            }
            let old_pr = pub_ranges[ti];
            if old_pr.region_idx != ridx || prw.new_off_node != old_pr.off_node {
                return false;
            }
            proof {
                assert(orig_prs[ti as int] == old_pr);
                assert(spec_pub_range_wf(old_pr, regions@, nodes@.len() as int));
            }
            if !check_nodes_ule_exec(nodes, steps, prw.lo_ule_step, old_pr.off_node, prw.write_off_node) {
                return false;
            }
            if !check_no_ovf_add64_exec(nodes, num_vars, steps, old_pr.off_node, old_pr.len_node, prw.old_end_node, prw.old_end_no_ovf_step) {
                return false;
            }
            if !check_nodes_ule_exec(nodes, steps, prw.mid_ule_step, prw.write_off_node, prw.old_end_node) {
                return false;
            }
            if !check_no_ovf_add64_exec(nodes, num_vars, steps, prw.write_off_node, prw.write_len_node, prw.write_end_node, prw.write_end_no_ovf_step) {
                return false;
            }
            if !check_no_ovf_add64_exec(nodes, num_vars, steps, old_pr.off_node, prw.new_len_node, prw.new_end_node, prw.new_end_no_ovf_step) {
                return false;
            }
            if !check_nodes_ule_exec(nodes, steps, prw.hi_ule_step, prw.new_end_node, prw.write_end_node) {
                return false;
            }
            pub_ranges[ti] = new_pr;
            proof {
                let post_prs = pub_ranges@.subrange(0, *pr_len as int);
                assert forall|i: int| 0 <= i < post_prs.len() implies
                    spec_pub_range_wf(#[trigger] post_prs[i], regions@, nodes@.len() as int)
                by {
                    if i != (ti as int) {
                        assert(post_prs[i] == orig_prs[i]);
                    }
                };
                assert forall|i: int| 0 <= i < post_prs.len() implies (
                    spec_node_var_bound(nodes@, (#[trigger] post_prs[i]).off_node as nat) <= cur_var
                    && spec_node_var_bound(nodes@, post_prs[i].len_node as nat) <= cur_var
                ) by {
                    if i != (ti as int) {
                        assert(post_prs[i] == orig_prs[i]);
                    }
                };
                assert forall|j: int| 0 <= j < *pr_len implies
                    spec_pub_range_in_seq(#[trigger] pub_ranges@[j], orig_prs)
                        || pub_ranges@[j].region_idx == write_mc.region_idx
                by {
                    assert(pub_ranges@[j] == post_prs[j]);
                    if j != (ti as int) {
                        assert(orig_prs[j] == post_prs[j]);
                    }
                };
                assert forall|env: PubEnv, a: u64|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_addr_in_pub_ranges(nodes@, regions@, post_prs, env, a)
                    implies (
                        spec_addr_in_pub_ranges(nodes@, regions@, orig_prs, env, a)
                        || (
                            (spec_eval_node(nodes@, write_mc.addr_node as nat, env) as int) <= (a as int)
                            && (a as int) < (spec_eval_node(nodes@, write_mc.addr_node as nat, env) as int) + w.spec_bytes()
                        )
                    )
                by {
                    reveal(spec_addr_in_pub_ranges);
                    let j = choose|j: int| 0 <= j < post_prs.len()
                        && spec_addr_in_pub_range(nodes@, regions@, #[trigger] post_prs[j], env, a);
                    if j != (ti as int) {
                        assert(post_prs[j] == orig_prs[j]);
                        lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, j);
                    } else {
                        assert(post_prs[j] == new_pr);
                        assert(spec_mem_access_valid(nodes@, regions@, w, *write_mc, env));
                        lemma_eval_const_node(nodes@, prw.write_len_node as nat, wb_u64, env);
                        let rbase = spec_region_base(nodes@, reg, env);
                        let rlen = spec_region_len(nodes@, reg, env);
                        let w_ea = spec_eval_node(nodes@, write_mc.addr_node as nat, env);
                        let w_off = spec_eval_node(nodes@, prw.write_off_node as nat, env);
                        if write_mc.const_off.is_none() {
                            assert(w_ea == rbase.wrapping_add(w_off));
                            assert((w_ea + 0) as u64 == w_ea);
                            assert(spec_region_contains(rbase, rlen, w_ea));
                            assert(((rbase as int) + (w_off as int) > (u64::MAX as int)) ==> rbase.wrapping_add(w_off) < rbase) by (bit_vector);
                        }
                        assert((w_ea as int) == (rbase as int) + (w_off as int));
                        let _w_end = spec_eval_node(nodes@, prw.write_end_node as nat, env);
                        let _n_end = spec_eval_node(nodes@, prw.new_end_node as nat, env);
                        let _n_off = spec_eval_node(nodes@, prw.new_off_node as nat, env);
                        let _n_len = spec_eval_node(nodes@, prw.new_len_node as nat, env);
                        let _o_end = spec_eval_node(nodes@, prw.old_end_node as nat, env);
                        let o_off = spec_eval_node(nodes@, old_pr.off_node as nat, env);
                        let o_len = spec_eval_node(nodes@, old_pr.len_node as nat, env);
                        assert((o_off as int) <= (w_off as int));
                        assert((_o_end as int) == (o_off as int) + (o_len as int));
                        assert((w_off as int) <= (_o_end as int));
                        assert((_w_end as int) == (w_off as int) + (wb_u64 as int));
                        assert((_n_end as int) == (o_off as int) + (_n_len as int));
                        assert((_n_end as int) <= (_w_end as int));
                        assert(spec_region_contains(rbase, rlen, a));
                        if (a as int) < (rbase as int) + (o_off as int) + (o_len as int) {
                            assert(spec_addr_in_pub_range(nodes@, regions@, old_pr, env, a));
                            lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, ti as int);
                        }
                    }
                };
            }
            true
        }
        crate::symbolic::cert::PubRangeWriteMode::Prepend => {
            let ti = prw.target_range_idx as usize;
            if ti >= orig_len {
                return false;
            }
            let old_pr = pub_ranges[ti];
            if old_pr.region_idx != ridx {
                return false;
            }
            proof {
                assert(orig_prs[ti as int] == old_pr);
                assert(spec_pub_range_wf(old_pr, regions@, nodes@.len() as int));
            }
            if !check_nodes_ule_exec(nodes, steps, prw.lo_ule_step, prw.write_off_node, prw.new_off_node) {
                return false;
            }
            if !check_no_ovf_add64_exec(nodes, num_vars, steps, prw.write_off_node, prw.write_len_node, prw.write_end_node, prw.write_end_no_ovf_step) {
                return false;
            }
            if !check_nodes_ule_exec(nodes, steps, prw.mid_ule_step, old_pr.off_node, prw.write_end_node) {
                return false;
            }
            if !check_no_ovf_add64_exec(nodes, num_vars, steps, prw.new_off_node, prw.new_len_node, prw.new_end_node, prw.new_end_no_ovf_step) {
                return false;
            }
            if !check_no_ovf_add64_exec(nodes, num_vars, steps, old_pr.off_node, old_pr.len_node, prw.old_end_node, prw.old_end_no_ovf_step) {
                return false;
            }
            if !check_nodes_ule_exec(nodes, steps, prw.hi_ule_step, prw.new_end_node, prw.old_end_node) {
                return false;
            }
            pub_ranges[ti] = new_pr;
            proof {
                let post_prs = pub_ranges@.subrange(0, *pr_len as int);
                assert forall|i: int| 0 <= i < post_prs.len() implies
                    spec_pub_range_wf(#[trigger] post_prs[i], regions@, nodes@.len() as int)
                by {
                    if i != (ti as int) {
                        assert(post_prs[i] == orig_prs[i]);
                    }
                };
                assert forall|i: int| 0 <= i < post_prs.len() implies (
                    spec_node_var_bound(nodes@, (#[trigger] post_prs[i]).off_node as nat) <= cur_var
                    && spec_node_var_bound(nodes@, post_prs[i].len_node as nat) <= cur_var
                ) by {
                    if i != (ti as int) {
                        assert(post_prs[i] == orig_prs[i]);
                    }
                };
                assert forall|j: int| 0 <= j < *pr_len implies
                    spec_pub_range_in_seq(#[trigger] pub_ranges@[j], orig_prs)
                        || pub_ranges@[j].region_idx == write_mc.region_idx
                by {
                    assert(pub_ranges@[j] == post_prs[j]);
                    if j != (ti as int) {
                        assert(orig_prs[j] == post_prs[j]);
                    }
                };
                assert forall|env: PubEnv, a: u64|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_addr_in_pub_ranges(nodes@, regions@, post_prs, env, a)
                    implies (
                        spec_addr_in_pub_ranges(nodes@, regions@, orig_prs, env, a)
                        || (
                            (spec_eval_node(nodes@, write_mc.addr_node as nat, env) as int) <= (a as int)
                            && (a as int) < (spec_eval_node(nodes@, write_mc.addr_node as nat, env) as int) + w.spec_bytes()
                        )
                    )
                by {
                    reveal(spec_addr_in_pub_ranges);
                    let j = choose|j: int| 0 <= j < post_prs.len()
                        && spec_addr_in_pub_range(nodes@, regions@, #[trigger] post_prs[j], env, a);
                    if j != (ti as int) {
                        assert(post_prs[j] == orig_prs[j]);
                        lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, j);
                    } else {
                        assert(post_prs[j] == new_pr);
                        assert(spec_mem_access_valid(nodes@, regions@, w, *write_mc, env));
                        lemma_eval_const_node(nodes@, prw.write_len_node as nat, wb_u64, env);
                        let rbase = spec_region_base(nodes@, reg, env);
                        let rlen = spec_region_len(nodes@, reg, env);
                        let w_ea = spec_eval_node(nodes@, write_mc.addr_node as nat, env);
                        let w_off = spec_eval_node(nodes@, prw.write_off_node as nat, env);
                        if write_mc.const_off.is_none() {
                            assert(w_ea == rbase.wrapping_add(w_off));
                            assert((w_ea + 0) as u64 == w_ea);
                            assert(spec_region_contains(rbase, rlen, w_ea));
                            assert(((rbase as int) + (w_off as int) > (u64::MAX as int)) ==> rbase.wrapping_add(w_off) < rbase) by (bit_vector);
                        }
                        assert((w_ea as int) == (rbase as int) + (w_off as int));
                        let _w_end = spec_eval_node(nodes@, prw.write_end_node as nat, env);
                        let _n_end = spec_eval_node(nodes@, prw.new_end_node as nat, env);
                        let _n_off = spec_eval_node(nodes@, prw.new_off_node as nat, env);
                        let _n_len = spec_eval_node(nodes@, prw.new_len_node as nat, env);
                        let _o_end = spec_eval_node(nodes@, prw.old_end_node as nat, env);
                        let o_off = spec_eval_node(nodes@, old_pr.off_node as nat, env);
                        let o_len = spec_eval_node(nodes@, old_pr.len_node as nat, env);
                        let n_off = spec_eval_node(nodes@, prw.new_off_node as nat, env);
                        let n_len = spec_eval_node(nodes@, prw.new_len_node as nat, env);
                        assert((w_off as int) <= (n_off as int));
                        assert((_w_end as int) == (w_off as int) + (wb_u64 as int));
                        assert((o_off as int) <= (_w_end as int));
                        assert((_n_end as int) == (n_off as int) + (n_len as int));
                        assert((_o_end as int) == (o_off as int) + (o_len as int));
                        assert((_n_end as int) <= (_o_end as int));
                        assert(spec_region_contains(rbase, rlen, a));
                        assert((a as int) < (rbase as int) + (n_off as int) + (n_len as int));
                        assert((n_off as int) + (n_len as int) <= (o_off as int) + (o_len as int));
                        if (a as int) >= (rbase as int) + (o_off as int) {
                            assert(spec_addr_in_pub_range(nodes@, regions@, old_pr, env, a));
                            lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, ti as int);
                        }
                    }
                };
            }
            true
        }
    }
}

// ============================================================================
// 5. `step_m3_inst_exec`: Single-Instruction M3 Transformer & Soundness Proof
// ============================================================================

pub open spec fn spec_m3_write_width_ok(inst: X86Inst, w_w: Width) -> bool {
    match inst {
        X86Inst::Push { .. } => w_w == Width::W64,
        X86Inst::Mov { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::AluUnary { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::Shift { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::DoubleShift { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::BitTest { set_bit: true, width, base: RegOrMem::Mem(_), .. }
        | X86Inst::Xchg { width, rm: RegOrMem::Mem(_), .. }
        | X86Inst::Xadd { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::Cmpxchg { width, dst: RegOrMem::Mem(_), .. } => w_w == width,
        X86Inst::AluBin { bin_op, width, dst: RegOrMem::Mem(_), .. } =>
            bin_op != AluOp::Cmp && bin_op != AluOp::Test && w_w == width,
        X86Inst::Setcc { dst: RegOrMem::Mem(_), .. } => w_w == Width::W8,
        _ => false,
    }
}

pub open spec fn spec_m3_write_addr_matches(
    inst: X86Inst,
    fallthrough: u64,
    w_w: Width,
    rel: SpecRelState,
    w_ea: u64,
) -> bool {
    match inst {
        X86Inst::Push { .. } =>
            w_w == Width::W64
            && spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64).is_some()
            && spec_word_to_public(spec_read_reg_rel(rel.regs, 4u8, Width::W64, true), Width::W64).unwrap().wrapping_sub(8u64) == w_ea,
        X86Inst::Mov { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::AluUnary { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::Shift { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::DoubleShift { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::BitTest { set_bit: true, width, base: RegOrMem::Mem(_), .. }
        | X86Inst::Xchg { width, rm: RegOrMem::Mem(_), .. }
        | X86Inst::Xadd { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::Cmpxchg { width, dst: RegOrMem::Mem(_), .. } => {
            let dst = match inst {
                X86Inst::Mov { dst, .. }
                | X86Inst::AluUnary { dst, .. }
                | X86Inst::Shift { dst, .. }
                | X86Inst::DoubleShift { dst, .. }
                | X86Inst::BitTest { base: dst, .. }
                | X86Inst::Xchg { rm: dst, .. }
                | X86Inst::Xadd { dst, .. }
                | X86Inst::Cmpxchg { dst, .. } => dst,
                _ => RegOrMem::Reg(0),
            };
            w_w == width
                && spec_resolve_rm_ct(rel, dst, w_w, fallthrough)
                    == Some((DstLoc::MemLoc(w_ea), Some((w_ea, spec_width_u8(w_w)))))
        }
        X86Inst::AluBin { bin_op, width, dst: RegOrMem::Mem(_), .. } => {
            let dst = match inst {
                X86Inst::AluBin { dst, .. } => dst,
                _ => RegOrMem::Reg(0),
            };
            bin_op != AluOp::Cmp
                && bin_op != AluOp::Test
                && w_w == width
                && spec_resolve_rm_ct(rel, dst, w_w, fallthrough)
                    == Some((DstLoc::MemLoc(w_ea), Some((w_ea, spec_width_u8(w_w)))))
        }
        X86Inst::Setcc { dst: RegOrMem::Mem(_), .. } => {
            let dst = match inst {
                X86Inst::Setcc { dst, .. } => dst,
                _ => RegOrMem::Reg(0),
            };
            w_w == Width::W8
                && spec_resolve_rm_ct(rel, dst, w_w, fallthrough)
                    == Some((DstLoc::MemLoc(w_ea), Some((w_ea, spec_width_u8(w_w)))))
        }
        _ => false,
    }
}

/// Returns `Some((write_width, mc_dst))` for every instruction accepted by `step_sym_inst`
/// that may write to memory.
pub fn m3_inst_write_mem_cert(inst: X86Inst, hint: &InstCertHint) -> (res: Option<(Width, MemAccessCert)>)
    ensures
        res.is_some() ==> spec_inst_writes_mem(inst),
        match res {
            None => true,
            Some((w_w, mc)) => spec_m3_write_width_ok(inst, w_w) && hint.mem_dst == Some(mc),
        },
{
    match inst {
        X86Inst::Mov { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::AluUnary { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::Shift { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::DoubleShift { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::BitTest { set_bit: true, width, base: RegOrMem::Mem(_), .. }
        | X86Inst::Xchg { width, rm: RegOrMem::Mem(_), .. }
        | X86Inst::Xadd { width, dst: RegOrMem::Mem(_), .. }
        | X86Inst::Cmpxchg { width, dst: RegOrMem::Mem(_), .. } => match hint.mem_dst {
            Some(mc) => Some((width, mc)),
            None => None,
        },
        X86Inst::AluBin { bin_op, width, dst: RegOrMem::Mem(_), .. } => {
            if matches!(bin_op, AluOp::Cmp | AluOp::Test) {
                None
            } else {
                match hint.mem_dst {
                    Some(mc) => Some((width, mc)),
                    None => None,
                }
            }
        }
        X86Inst::Setcc { dst: RegOrMem::Mem(_), .. } => match hint.mem_dst {
            Some(mc) => Some((Width::W8, mc)),
            None => None,
        },
        X86Inst::Push { .. } => match hint.mem_dst {
            Some(mc) => Some((Width::W64, mc)),
            None => None,
        },
        _ => None,
    }
}

pub open spec fn spec_m3_written_region(inst: X86Inst, hint: InstCertHint) -> Option<u8> {
    if !spec_inst_writes_mem(inst) {
        None
    } else {
        match hint.mem_dst {
            Some(mc) => Some(mc.region_idx),
            None => None,
        }
    }
}

pub fn m3_written_region_exec(inst: X86Inst, hint: &InstCertHint) -> (res: Option<u8>)
    ensures
        res == spec_m3_written_region(inst, *hint),
{
    if !inst_writes_mem_exec(inst) {
        None
    } else {
        match hint.mem_dst {
            Some(mc) => Some(mc.region_idx),
            None => None,
        }
    }
}

/// Spec mirror of [`m3_pub_load_mem_cert`].
pub open spec fn spec_m3_pub_load_mem_cert(inst: X86Inst, hint: InstCertHint) -> Option<(Width, MemAccessCert)> {
    match inst {
        X86Inst::Mov { width, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(_), .. } =>
            if dr < 16 {
                match hint.mem_src { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        X86Inst::Movzx { src_width, dst_width, dst_reg, src: RegOrMem::Mem(_), .. }
        | X86Inst::Movsx { src_width, dst_width, dst_reg, src: RegOrMem::Mem(_), .. } =>
            if dst_reg < 16 && src_width.spec_bytes() < dst_width.spec_bytes() {
                match hint.mem_src { Some(mc) => Some((src_width, mc)), None => None }
            } else { None },
        X86Inst::AluBin { bin_op: _, width, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(_), .. } =>
            if dr < 16 {
                match hint.mem_src { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        X86Inst::AluBin { bin_op, width, dst: RegOrMem::Mem(_), src_op, .. } =>
            if (match bin_op { AluOp::Cmp | AluOp::Test => true, _ => false })
                && (match src_op { Operand::Mem(_) => false, _ => true })
            {
                match hint.mem_dst { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        X86Inst::Cmovcc { width, dst_reg, src: RegOrMem::Mem(_), .. } =>
            if dst_reg < 16 && (match width { Width::W8 => false, _ => true }) {
                match hint.mem_src { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        X86Inst::Mul { width, form, .. } => {
            let src = match form {
                MulForm::OneOp { src } => src,
                MulForm::TwoOp { src, .. } => src,
                MulForm::ThreeOp { src, .. } => src,
            };
            if (match src { RegOrMem::Mem(_) => true, _ => false }) {
                match hint.mem_src { Some(mc) => Some((width, mc)), None => None }
            } else { None }
        }
        X86Inst::Pop { dst_reg } =>
            if dst_reg < 16 {
                match hint.mem_src { Some(mc) => Some((Width::W64, mc)), None => None }
            } else { None },
        X86Inst::Leave =>
            match hint.mem_src { Some(mc) => Some((Width::W64, mc)), None => None },
        X86Inst::BitTest { set_bit: false, width, base: RegOrMem::Mem(_), bit_off, .. } =>
            if (match bit_off { Operand::Mem(_) => false, _ => true }) {
                match hint.mem_dst { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        _ => None,
    }
}

/// Pure-read instruction memory load descriptor for Branch B (`pub_range_load: Some(prac)`).
pub fn m3_pub_load_mem_cert(inst: X86Inst, hint: &InstCertHint) -> (res: Option<(Width, MemAccessCert)>)
    ensures
        res == spec_m3_pub_load_mem_cert(inst, *hint),
        res.is_some() ==> !spec_inst_writes_mem(inst),
{
    match inst {
        X86Inst::Mov { width, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(_), .. } =>
            if dr < 16 {
                match hint.mem_src { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        X86Inst::Movzx { src_width, dst_width, dst_reg, src: RegOrMem::Mem(_), .. }
        | X86Inst::Movsx { src_width, dst_width, dst_reg, src: RegOrMem::Mem(_), .. } =>
            if dst_reg < 16 && src_width.byte_len() < dst_width.byte_len() {
                match hint.mem_src { Some(mc) => Some((src_width, mc)), None => None }
            } else { None },
        X86Inst::AluBin { bin_op: _, width, dst: RegOrMem::Reg(dr), src_op: Operand::Mem(_), .. } =>
            if dr < 16 {
                match hint.mem_src { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        X86Inst::AluBin { bin_op, width, dst: RegOrMem::Mem(_), src_op, .. } =>
            if (matches!(bin_op, AluOp::Cmp | AluOp::Test))
                && !matches!(src_op, Operand::Mem(_))
            {
                match hint.mem_dst { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        X86Inst::Cmovcc { width, dst_reg, src: RegOrMem::Mem(_), .. } =>
            if dst_reg < 16 && !matches!(width, Width::W8) {
                match hint.mem_src { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        X86Inst::Mul { width, form, .. } => {
            let src = match form {
                MulForm::OneOp { src } => src,
                MulForm::TwoOp { src, .. } => src,
                MulForm::ThreeOp { src, .. } => src,
            };
            if matches!(src, RegOrMem::Mem(_)) {
                match hint.mem_src { Some(mc) => Some((width, mc)), None => None }
            } else { None }
        }
        X86Inst::Pop { dst_reg } =>
            if dst_reg < 16 {
                match hint.mem_src { Some(mc) => Some((Width::W64, mc)), None => None }
            } else { None },
        X86Inst::Leave =>
            match hint.mem_src { Some(mc) => Some((Width::W64, mc)), None => None },
        X86Inst::BitTest { set_bit: false, width, base: RegOrMem::Mem(_), bit_off, .. } =>
            if !matches!(bit_off, Operand::Mem(_)) {
                match hint.mem_dst { Some(mc) => Some((width, mc)), None => None }
            } else { None },
        _ => None,
    }
}

pub open spec fn spec_m3_step_regions(regions: Seq<MemRegionSpec>, r_idx: u8) -> Seq<MemRegionSpec> {
    Seq::new(regions.len(), |r: int| if r == (r_idx as int) {
        MemRegionSpec { default_class: RegionDefault::PubUnknown, ..regions[r] }
    } else {
        regions[r]
    })
}

pub open spec fn spec_m3_strip_secret_ovs(overrides: Seq<TrackedMemByte>, r_idx: u8) -> Seq<TrackedMemByte> {
    spec_m3_strip_secret_ovs_rec(overrides, overrides, r_idx)
}

pub open spec fn spec_m3_strip_secret_ovs_rec(
    prefix: Seq<TrackedMemByte>,
    full_ovs: Seq<TrackedMemByte>,
    r_idx: u8,
) -> Seq<TrackedMemByte>
    decreases prefix.len(),
{
    if prefix.len() == 0 {
        Seq::empty()
    } else {
        let rest = spec_m3_strip_secret_ovs_rec(prefix.drop_last(), full_ovs, r_idx);
        let last = prefix[prefix.len() - 1];
        if last.region_idx == r_idx && (
            match last.val { AbsByte::Secret => true, _ => false }
            || match spec_lookup_override_opt(full_ovs, r_idx, last.off as int) {
                Some(AbsByte::Const(_)) | Some(AbsByte::PubExpr { .. }) => false,
                _ => true,
            }
        ) {
            rest
        } else {
            rest.push(last)
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub(crate) proof fn lemma_strip_secret_ovs_props(
    prefix: Seq<TrackedMemByte>,
    full_ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    num_regions: int,
    num_nodes: int,
    regions: Seq<MemRegionSpec>,
    q_r: u8,
    q_off: int,
)
    requires
        spec_overrides_wf(full_ovs, num_regions, num_nodes),
        spec_overrides_wf(prefix, num_regions, num_nodes),
        spec_overrides_default_compat(regions, prefix),
        regions.len() == num_regions,
        (r_idx as int) < num_regions,
        !regions[r_idx as int].is_dma,
        forall|k: int| 0 <= k < prefix.len() && (#[trigger] prefix[k]).region_idx == r_idx ==>
            match prefix[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        prefix.len() <= full_ovs.len(),
        forall|k: int| 0 <= k < prefix.len() ==> prefix[k] == full_ovs[k],
    ensures
        ({
            let out = spec_m3_strip_secret_ovs_rec(prefix, full_ovs, r_idx);
            let step_regs = spec_m3_step_regions(regions, r_idx);
            spec_overrides_wf(out, num_regions, num_nodes)
                && spec_overrides_default_compat(step_regs, out)
                && (forall|k: int| 0 <= k < out.len() ==>
                    exists|m: int| 0 <= m < prefix.len() && #[trigger] out[k] == prefix[m])
                && (q_r != r_idx ==> spec_lookup_override_opt(out, q_r, q_off) == spec_lookup_override_opt(prefix, q_r, q_off))
        }),
    decreases prefix.len(),
{
    if prefix.len() > 0 {
        let p_drop = prefix.drop_last();
        assert(spec_overrides_wf(p_drop, num_regions, num_nodes));
        assert(spec_overrides_default_compat(regions, p_drop));
        lemma_strip_secret_ovs_props(p_drop, full_ovs, r_idx, num_regions, num_nodes, regions, q_r, q_off);
        let rest = spec_m3_strip_secret_ovs_rec(p_drop, full_ovs, r_idx);
        let step_regs = spec_m3_step_regions(regions, r_idx);
        let last = prefix[prefix.len() - 1];
        if !(last.region_idx == r_idx && (
            match last.val { AbsByte::Secret => true, _ => false }
            || match spec_lookup_override_opt(full_ovs, r_idx, last.off as int) {
                Some(AbsByte::Const(_)) | Some(AbsByte::PubExpr { .. }) => false,
                _ => true,
            }
        )) {
            let out = rest.push(last);
            assert(out.drop_last() =~= rest);
            assert(spec_override_wf(last, num_regions, num_nodes));
            assert((last.region_idx as int) < regions.len());
            if last.region_idx == r_idx {
                assert(prefix[prefix.len() - 1].region_idx == r_idx);
                assert(spec_abs_byte_is_pub(last.val));
            } else {
                assert(step_regs[last.region_idx as int] == regions[last.region_idx as int]);
            }
            assert forall|k: int| 0 <= k < out.len() implies
                exists|m: int| 0 <= m < prefix.len() && #[trigger] out[k] == prefix[m]
            by {
                if k < (rest.len() as int) {
                    assert(out[k] == rest[k]);
                    let m = choose|m: int| 0 <= m < p_drop.len() && rest[k] == p_drop[m];
                    assert(out[k] == prefix[m]);
                } else {
                    assert(out[k] == prefix[prefix.len() - 1]);
                }
            };
        } else {
            let out = rest;
            assert(spec_m3_strip_secret_ovs_rec(prefix, full_ovs, r_idx) == rest);
            assert(prefix.drop_last() =~= p_drop);
            assert forall|k: int| 0 <= k < out.len() implies
                exists|m: int| 0 <= m < prefix.len() && #[trigger] out[k] == prefix[m]
            by {
                let m = choose|m: int| 0 <= m < p_drop.len() && rest[k] == p_drop[m];
                assert(out[k] == prefix[m]);
            };
        }
    }
}

pub(crate) proof fn lemma_strip_secret_ovs_final_lookup(
    full_ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    q_off: int,
)
    requires
        forall|k: int| 0 <= k < full_ovs.len() && (#[trigger] full_ovs[k]).region_idx == r_idx ==>
            match full_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
    ensures
        spec_lookup_override_opt(spec_m3_strip_secret_ovs(full_ovs, r_idx), r_idx, q_off) == (
            match spec_lookup_override_opt(full_ovs, r_idx, q_off) {
                Some(AbsByte::Const(c)) => Some(AbsByte::Const(c)),
                Some(AbsByte::PubExpr { node, byte_idx }) => Some(AbsByte::PubExpr { node, byte_idx }),
                _ => None,
            }
        ),
{
    lemma_strip_secret_ovs_final_lookup_rec(full_ovs, full_ovs, r_idx, q_off);
}

proof fn lemma_strip_secret_ovs_final_lookup_rec(
    prefix: Seq<TrackedMemByte>,
    full_ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    q_off: int,
)
    requires
        prefix.len() <= full_ovs.len(),
        forall|k: int| 0 <= k < prefix.len() ==> prefix[k] == full_ovs[k],
    ensures
        ({
            let out = spec_m3_strip_secret_ovs_rec(prefix, full_ovs, r_idx);
            let fv = spec_lookup_override_opt(full_ovs, r_idx, q_off);
            let ov = spec_lookup_override_opt(out, r_idx, q_off);
            (match fv { None | Some(AbsByte::Secret) | Some(AbsByte::Param(_)) | Some(AbsByte::CallerXmm(_)) => true, _ => false } ==> ov == None)
                && (match fv { Some(AbsByte::Const(_)) | Some(AbsByte::PubExpr { .. }) => true, _ => false } ==> (
                    spec_lookup_override_opt(prefix, r_idx, q_off) == fv ==> ov == fv
                ))
        }),
    decreases prefix.len(),
{
    if prefix.len() > 0 {
        let p_drop = prefix.drop_last();
        lemma_strip_secret_ovs_final_lookup_rec(p_drop, full_ovs, r_idx, q_off);
        let rest = spec_m3_strip_secret_ovs_rec(p_drop, full_ovs, r_idx);
        let last = prefix[prefix.len() - 1];
        let kept = !(last.region_idx == r_idx && (
            match last.val { AbsByte::Secret => true, _ => false }
            || match spec_lookup_override_opt(full_ovs, r_idx, last.off as int) {
                Some(AbsByte::Const(_)) | Some(AbsByte::PubExpr { .. }) => false,
                _ => true,
            }
        ));
        if kept {
            let out = rest.push(last);
            assert(out.drop_last() =~= rest);
        }
    }
}

pub(crate) proof fn lemma_eval_addr_matches_rel(
    rel: SpecRelState,
    env: Seq<u8>,
    s: SpecConcreteState,
    addr: MemAddr,
    fallthrough: u64,
)
    requires
        rel_matches(rel, env, s),
        spec_eval_addr_ct(rel, addr, fallthrough).is_some(),
    ensures
        spec_eval_addr_concrete(s, addr, fallthrough) == spec_eval_addr_ct(rel, addr, fallthrough),
{
    if !addr.rip_rel {
        if let Some(b) = addr.base {
            lemma_read_reg_rel_sound(rel, env, s, b, Width::W64, true);
        }
        if let Some((ix, _sc)) = addr.index {
            lemma_read_reg_rel_sound(rel, env, s, ix, Width::W64, true);
        }
    }
}

/// Checks that for any Branch B pure-read instruction accepted by `m3_pub_load_mem_cert`,
/// the concrete read address in `spec_resolve_rm_concrete` / `rsp` / `rbp` matches `mc.addr_node`.
#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
fn check_pub_load_addr_match_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    regs: &[AbsByte; 128],
    inst: X86Inst,
    fallthrough: u64,
    w_ld: Width,
    mc: &MemAccessCert,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(regs@, nodes@.len() as int),
        (mc.addr_node as usize) < nodes.len(),
        spec_m3_pub_load_mem_cert(inst, *hint) == Some((w_ld, *mc)),
    ensures
        ok ==> forall|env: PubEnv, rel: SpecRelState, param_env: Seq<u8>, s: SpecConcreteState|
            #![trigger rel_matches(rel, param_env, s), spec_instantiate_regs(nodes@, regs@, env)]
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && rel.regs == spec_instantiate_regs(nodes@, regs@, env)
                && rel_matches(rel, param_env, s)
            ==> ({
                let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                match inst {
                    X86Inst::Mov { src_op: Operand::Mem(addr), .. }
                    | X86Inst::AluBin { dst: RegOrMem::Reg(_), src_op: Operand::Mem(addr), .. } =>
                        spec_eval_addr_concrete(s, addr, fallthrough) == Some(ea),
                    X86Inst::Movzx { src: RegOrMem::Mem(addr), .. }
                    | X86Inst::Movsx { src: RegOrMem::Mem(addr), .. }
                    | X86Inst::Cmovcc { src: RegOrMem::Mem(addr), .. }
                    | X86Inst::AluBin { dst: RegOrMem::Mem(addr), .. }
                    | X86Inst::BitTest { base: RegOrMem::Mem(addr), .. } =>
                        spec_eval_addr_concrete(s, addr, fallthrough) == Some(ea),
                    X86Inst::Mul { form, .. } => {
                        let addr_opt = match form {
                            MulForm::OneOp { src: RegOrMem::Mem(a) }
                            | MulForm::TwoOp { src: RegOrMem::Mem(a), .. }
                            | MulForm::ThreeOp { src: RegOrMem::Mem(a), .. } => Some(a),
                            _ => None,
                        };
                        addr_opt.is_some() && spec_eval_addr_concrete(s, addr_opt.unwrap(), fallthrough) == Some(ea)
                    }
                    X86Inst::Pop { .. } =>
                        spec_read_reg_concrete(s.regs, 4u8, Width::W64, true) == ea,
                    X86Inst::Leave =>
                        spec_read_reg_concrete(s.regs, 5u8, Width::W64, true) == ea,
                    _ => false,
                }
            }),
{
    match inst {
        X86Inst::Mov { src_op: Operand::Mem(addr), .. }
        | X86Inst::AluBin { dst: RegOrMem::Reg(_), src_op: Operand::Mem(addr), .. }
        | X86Inst::Movzx { src: RegOrMem::Mem(addr), .. }
        | X86Inst::Movsx { src: RegOrMem::Mem(addr), .. }
        | X86Inst::Cmovcc { src: RegOrMem::Mem(addr), .. }
        | X86Inst::AluBin { dst: RegOrMem::Mem(addr), .. }
        | X86Inst::BitTest { base: RegOrMem::Mem(addr), .. } => {
            if !check_mem_addr_is_node(nodes, num_vars, steps, regs, addr, fallthrough, mc) {
                return false;
            }
            proof {
                assert forall|env: PubEnv, rel: SpecRelState, param_env: Seq<u8>, s: SpecConcreteState|
                    #![trigger rel_matches(rel, param_env, s), spec_instantiate_regs(nodes@, regs@, env)]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && rel.regs == spec_instantiate_regs(nodes@, regs@, env)
                        && rel_matches(rel, param_env, s)
                    implies spec_eval_addr_concrete(s, addr, fallthrough)
                        == Some(spec_eval_node(nodes@, mc.addr_node as nat, env))
                by {
                    lemma_eval_addr_matches_rel(rel, param_env, s, addr, fallthrough);
                };
            }
            true
        }
        X86Inst::Mul { form, .. } => {
            let addr = match form {
                MulForm::OneOp { src: RegOrMem::Mem(a) }
                | MulForm::TwoOp { src: RegOrMem::Mem(a), .. }
                | MulForm::ThreeOp { src: RegOrMem::Mem(a), .. } => a,
                _ => return false,
            };
            if !check_mem_addr_is_node(nodes, num_vars, steps, regs, addr, fallthrough, mc) {
                return false;
            }
            proof {
                assert forall|env: PubEnv, rel: SpecRelState, param_env: Seq<u8>, s: SpecConcreteState|
                    #![trigger rel_matches(rel, param_env, s), spec_instantiate_regs(nodes@, regs@, env)]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && rel.regs == spec_instantiate_regs(nodes@, regs@, env)
                        && rel_matches(rel, param_env, s)
                    implies spec_eval_addr_concrete(s, addr, fallthrough)
                        == Some(spec_eval_node(nodes@, mc.addr_node as nat, env))
                by {
                    lemma_eval_addr_matches_rel(rel, param_env, s, addr, fallthrough);
                };
            }
            true
        }
        X86Inst::Pop { .. } => {
            let Some(h_rsp) = hint.op1_pub else { return false; };
            let aw_rsp = read_reg_abs_exec(regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
            if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, h_rsp) {
                return false;
            }
            if !check_step_proves_eq(steps, mc.addr_eq_step, h_rsp.node, mc.addr_node) {
                return false;
            }
            proof {
                assert forall|env: PubEnv, rel: SpecRelState, param_env: Seq<u8>, s: SpecConcreteState|
                    #![trigger rel_matches(rel, param_env, s), spec_instantiate_regs(nodes@, regs@, env)]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && rel.regs == spec_instantiate_regs(nodes@, regs@, env)
                        && rel_matches(rel, param_env, s)
                    implies spec_read_reg_concrete(s.regs, 4u8, Width::W64, true)
                        == spec_eval_node(nodes@, mc.addr_node as nat, env)
                by {
                    let _ = spec_instantiate_word(nodes@, aw_rsp, env);
                    if h_rsp.node != mc.addr_node {
                        assert(spec_eval_constraint(nodes@, steps@[mc.addr_eq_step.unwrap() as int].out, env));
                    }
                    lemma_read_reg_rel_sound(rel, param_env, s, 4u8, Width::W64, true);
                };
            }
            true
        }
        X86Inst::Leave => {
            let Some(h_rbp) = hint.op1_pub else { return false; };
            let aw_rbp = read_reg_abs_exec(regs, 5, Width::W64, true, Ghost(nodes@.len() as int));
            if !check_word_pub_masked(nodes, num_vars, steps, aw_rbp, Width::W64, h_rbp) {
                return false;
            }
            if !check_step_proves_eq(steps, mc.addr_eq_step, h_rbp.node, mc.addr_node) {
                return false;
            }
            proof {
                assert forall|env: PubEnv, rel: SpecRelState, param_env: Seq<u8>, s: SpecConcreteState|
                    #![trigger rel_matches(rel, param_env, s), spec_instantiate_regs(nodes@, regs@, env)]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && rel.regs == spec_instantiate_regs(nodes@, regs@, env)
                        && rel_matches(rel, param_env, s)
                    implies spec_read_reg_concrete(s.regs, 5u8, Width::W64, true)
                        == spec_eval_node(nodes@, mc.addr_node as nat, env)
                by {
                    let _ = spec_instantiate_word(nodes@, aw_rbp, env);
                    if h_rbp.node != mc.addr_node {
                        assert(spec_eval_constraint(nodes@, steps@[mc.addr_eq_step.unwrap() as int].out, env));
                    }
                    lemma_read_reg_rel_sound(rel, param_env, s, 5u8, Width::W64, true);
                };
            }
            true
        }
        _ => false,
    }
}

/// Checks in Branch A that a memory-writing instruction's destination address equals `mc.addr_node`,
/// and checks `check_mem_access_in_bounds`.
#[verifier::spinoff_prover]
#[verifier::rlimit(35)]
fn check_branch_a_write_addr_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    regs: &[AbsByte; 128],
    inst: X86Inst,
    fallthrough: u64,
    w_w: Width,
    mc: &MemAccessCert,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(regs@, nodes@.len() as int),
        (mc.addr_node as usize) < nodes.len(),
        spec_m3_write_width_ok(inst, w_w),
    ensures
        ok ==> (
            (mc.region_idx as usize) < regions.len()
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                ==> #[trigger] spec_mem_access_valid(nodes@, regions@, w_w, *mc, env))
            && (forall|env: PubEnv, rel: SpecRelState|
                #![trigger spec_instantiate_regs(nodes@, regs@, env), rel.regs]
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && rel.regs == spec_instantiate_regs(nodes@, regs@, env)
                ==> spec_m3_write_addr_matches(
                    inst, fallthrough, w_w, rel, spec_eval_node(nodes@, mc.addr_node as nat, env),
                ))
        ),
{
    if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, w_w, mc) {
        return false;
    }
    match inst {
        X86Inst::Push { .. } => {
            let aw_rsp = read_reg_abs_exec(regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
            let Some(h_rsp) = hint.op1_pub else { return false; };
            if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, h_rsp) {
                return false;
            }
            let minus_8 = 0u64.wrapping_sub(8u64);
            if !check_node_is_offset64(nodes, num_vars, steps, h_rsp.node, minus_8, mc.raw_addr_node, mc.addr_node, mc.addr_eq_step) {
                return false;
            }
            proof {
                assert forall|env: PubEnv, rel: SpecRelState|
                    #![trigger spec_instantiate_regs(nodes@, regs@, env), rel.regs]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && rel.regs == spec_instantiate_regs(nodes@, regs@, env)
                    implies spec_m3_write_addr_matches(
                        inst, fallthrough, w_w, rel, spec_eval_node(nodes@, mc.addr_node as nat, env),
                    )
                by {
                    let _ = spec_instantiate_word(nodes@, aw_rsp, env);
                    let vrsp = spec_eval_node(nodes@, h_rsp.node as nat, env);
                    assert(vrsp.wrapping_add(0u64.wrapping_sub(8u64)) == vrsp.wrapping_sub(8u64)) by (bit_vector);
                };
            }
            true
        }
        X86Inst::Mov { dst: RegOrMem::Mem(addr), .. }
        | X86Inst::AluBin { dst: RegOrMem::Mem(addr), .. }
        | X86Inst::AluUnary { dst: RegOrMem::Mem(addr), .. }
        | X86Inst::Shift { dst: RegOrMem::Mem(addr), .. }
        | X86Inst::DoubleShift { dst: RegOrMem::Mem(addr), .. }
        | X86Inst::BitTest { base: RegOrMem::Mem(addr), .. }
        | X86Inst::Setcc { dst: RegOrMem::Mem(addr), .. }
        | X86Inst::Xchg { rm: RegOrMem::Mem(addr), .. }
        | X86Inst::Xadd { dst: RegOrMem::Mem(addr), .. }
        | X86Inst::Cmpxchg { dst: RegOrMem::Mem(addr), .. } => {
            if !check_mem_addr_is_node(nodes, num_vars, steps, regs, addr, fallthrough, mc) {
                return false;
            }
            proof {
                assert forall|env: PubEnv, rel: SpecRelState|
                    #![trigger spec_instantiate_regs(nodes@, regs@, env), rel.regs]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && rel.regs == spec_instantiate_regs(nodes@, regs@, env)
                    implies spec_m3_write_addr_matches(
                        inst, fallthrough, w_w, rel, spec_eval_node(nodes@, mc.addr_node as nat, env),
                    )
                by {
                    let _ = spec_eval_addr_ct(rel, addr, fallthrough);
                };
            }
            true
        }
        _ => false,
    }
}

/// Checks whether a Branch A `Mov { dst: Mem, src_op }` writes exclusively `Public` bytes.
fn check_is_all_pub_mov_store_exec(
    inst: X86Inst,
    regs: &[AbsByte; 128],
    Ghost(num_nodes): Ghost<int>,
) -> (b: bool)
    requires
        spec_abs_regs_wf(regs@, num_nodes),
    ensures
        b ==> match inst {
            X86Inst::Mov { width, has_rex, dst: RegOrMem::Mem(_), src_op } => match src_op {
                Operand::Imm(_) => true,
                Operand::Reg(sr) => sr < 16 && spec_abs_word_is_pub(spec_read_reg_abs(regs@, sr, width, has_rex), width),
                Operand::Mem(_) => false,
            },
            _ => false,
        },
{
    match inst {
        X86Inst::Mov { width, has_rex, dst: RegOrMem::Mem(_), src_op } => match src_op {
            Operand::Imm(_) => true,
            Operand::Reg(sr) => {
                if sr >= 16 {
                    return false;
                }
                let aw = read_reg_abs_exec(regs, sr, width, has_rex, Ghost(num_nodes));
                check_abs_word_is_pub(aw, width)
            }
            Operand::Mem(_) => false,
        },
        _ => false,
    }
}

/// Ensures no active override entry touches `AbsByte::Param(_)` on any region referenced by `pub_ranges[0..pr_len]`.
pub(crate) fn check_no_param_ov_on_pub_range_regions_exec(
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
) -> (ok: bool)
    requires
        ov_len <= overrides@.len(),
        pr_len <= MAX_PUB_RANGES,
    ensures
        ok ==> forall|oi: int, pj: int|
            0 <= oi < ov_len
                && 0 <= pj < pr_len
                && (#[trigger] overrides@[oi]).region_idx == (#[trigger] pub_ranges@[pj]).region_idx
            ==> (match overrides@[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
{
    if pr_len == 0 {
        return true;
    }
    let mut oi: usize = 0;
    while oi < ov_len
        invariant
            0 <= oi <= ov_len,
            ov_len <= overrides@.len(),
            pr_len <= MAX_PUB_RANGES,
            forall|k: int, pj: int|
                0 <= k < oi
                    && 0 <= pj < pr_len
                    && (#[trigger] overrides@[k]).region_idx == (#[trigger] pub_ranges@[pj]).region_idx
                ==> (match overrides@[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
        decreases ov_len - oi,
    {
        let ov = overrides[oi];
        if matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_)) {
            let mut pj: usize = 0;
            while pj < pr_len
                invariant
                    0 <= pj <= pr_len,
                    pr_len <= MAX_PUB_RANGES,
                    forall|q: int| 0 <= q < pj ==>
                        ov.region_idx != (#[trigger] pub_ranges@[q]).region_idx,
                decreases pr_len - pj,
            {
                if pub_ranges[pj].region_idx == ov.region_idx {
                    return false;
                }
                pj += 1;
            }
        }
        oi += 1;
    }
    true
}

pub(crate) proof fn lemma_write_mem_rel_frame(rel: SpecRelState, addr: u64, w: Width, sw: SecWord)
    requires
        spec_write_mem_rel(rel, addr, w, sw).is_some(),
    ensures
        (addr as int) + (spec_width_u8(w) as int) <= (u64::MAX as int) + 1,
        ({
            let m = spec_write_mem_rel(rel, addr, w, sw).unwrap();
            forall|a: u64| !((addr as int) <= (a as int) && (a as int) < (addr as int) + (spec_width_u8(w) as int)) ==>
                #[trigger] m[a] == rel.mem[a]
        }),
{
    reveal(spec_write_mem_rel);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_non_write_inst_obs_no_mem_write(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
)
    requires
        !spec_inst_writes_mem(inst),
        spec_step_inst_ct(inst, inst_len, rel_pre).is_some(),
    ensures
        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write == None,
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_raw_ct);
    match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            reveal(spec_step_mov_basic_ct);
            reveal(spec_step_mov_basic_obs_ct);
        }
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } => {
            reveal(spec_step_sext_lea_obs_ct);
        }
        X86Inst::AluBin { .. } => {
            reveal(spec_step_alu_bin_ct);
            reveal(spec_step_alu_bin_obs_ct);
        }
        X86Inst::AluUnary { .. } => {
            reveal(spec_step_alu_unary_ct);
            reveal(spec_step_alu_unary_obs_ct);
        }
        X86Inst::Shift { .. } => {
            reveal(spec_step_shift_ct);
            reveal(spec_step_shift_obs_ct);
        }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            reveal(spec_step_dshift_bt_ct);
            reveal(spec_step_dshift_bt_obs_ct);
        }
        X86Inst::Mul { .. } | X86Inst::Div { .. } => {
            reveal(spec_step_mul_div_obs_ct);
        }
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } => {
            reveal(spec_step_misc_cond_ct);
            reveal(spec_step_misc_cond_obs_ct);
        }
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave
        | X86Inst::Jmp { .. } | X86Inst::Jcc { .. } | X86Inst::Call { .. } | X86Inst::Ret => {
            reveal(spec_step_stack_branch_ct);
            reveal(spec_step_stack_branch_obs_ct);
        }
        X86Inst::PortIn { .. } | X86Inst::PortOut { .. } => {
            reveal(spec_step_port_io_obs_ct);
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            reveal(spec_step_rmw_ct);
            reveal(spec_step_rmw_obs_ct);
        }
        X86Inst::Cpuid | X86Inst::Rdtsc => {
            reveal(spec_step_cpuid_rdtsc_obs_ct);
        }
        X86Inst::Iretq => {
            reveal(spec_step_iret_obs_ct);
        }
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } => {
            reveal(spec_step_bmi2_adx_obs_ct);
        }
        X86Inst::Simd(_) => {
            reveal(crate::isa::simd::spec_step_simd_ct);
            reveal(crate::isa::simd::spec_step_simd_obs_ct);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_write_inst_obs_mem_write(
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    w_w: Width,
    w_ea: u64,
)
    requires
        spec_step_inst_ct(inst, inst_len, rel_pre).is_some(),
        spec_m3_write_addr_matches(inst, rel_pre.rip.wrapping_add(inst_len), w_w, rel_pre, w_ea),
    ensures
        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write == None
            || spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write == Some((w_ea, spec_width_u8(w_w))),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_obs_raw_ct);
    match inst {
        X86Inst::Mov { .. } => {
            reveal(spec_step_mov_basic_ct);
            reveal(spec_step_mov_basic_obs_ct);
        }
        X86Inst::AluBin { .. } => {
            reveal(spec_step_alu_bin_ct);
            reveal(spec_step_alu_bin_obs_ct);
        }
        X86Inst::AluUnary { .. } => {
            reveal(spec_step_alu_unary_ct);
            reveal(spec_step_alu_unary_obs_ct);
        }
        X86Inst::Shift { .. } => {
            reveal(spec_step_shift_ct);
            reveal(spec_step_shift_obs_ct);
        }
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } => {
            reveal(spec_step_dshift_bt_ct);
            reveal(spec_step_dshift_bt_obs_ct);
        }
        X86Inst::Setcc { .. } => {
            reveal(spec_step_misc_cond_ct);
            reveal(spec_step_misc_cond_obs_ct);
        }
        X86Inst::Push { .. } => {
            reveal(spec_step_stack_branch_ct);
            reveal(spec_step_stack_branch_obs_ct);
        }
        X86Inst::Xchg { .. } | X86Inst::Xadd { .. } | X86Inst::Cmpxchg { .. } => {
            reveal(spec_step_rmw_ct);
            reveal(spec_step_rmw_obs_ct);
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_all_pub_mov_writes_public(
    nodes: Seq<SymNode>,
    regs: Seq<AbsByte>,
    env: PubEnv,
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    w_w: Width,
    w_ea: u64,
    a: u64,
)
    requires
        spec_abs_regs_wf(regs, nodes.len() as int),
        rel_pre.regs == spec_instantiate_regs(nodes, regs, env),
        spec_step_inst_ct(inst, inst_len, rel_pre).is_some(),
        spec_m3_write_addr_matches(inst, rel_pre.rip.wrapping_add(inst_len), w_w, rel_pre, w_ea),
        match inst {
            X86Inst::Mov { width, has_rex, dst: RegOrMem::Mem(_), src_op } => match src_op {
                Operand::Imm(_) => true,
                Operand::Reg(sr) =>
                    sr < 16 && spec_abs_word_is_pub(spec_read_reg_abs(regs, sr, width, has_rex), width),
                Operand::Mem(_) => false,
            },
            _ => false,
        },
        (w_ea as int) <= (a as int) && (a as int) < (w_ea as int) + w_w.spec_bytes(),
    ensures
        match spec_step_inst_ct(inst, inst_len, rel_pre).unwrap().mem[a] {
            SecByte::Public(_) => true,
            _ => false,
        },
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_mov_basic_ct);
    reveal(spec_write_loc_ct);
    reveal(spec_write_mem_rel);
    reveal(spec_read_reg_rel);
    if let X86Inst::Mov { width, has_rex, dst, src_op } = inst {
        let fallthrough = rel_pre.rip.wrapping_add(inst_len);
        let (_, _) = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough).unwrap();
        let (sw, _) = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap();
        let m = spec_write_mem_rel(rel_pre, w_ea, width, sw).unwrap();
        let k = (a as int) - (w_ea as int);
        assert((w_ea + k) as u64 == a);
        match src_op {
            Operand::Imm(_) => {}
            Operand::Reg(sr) => {
                let aw = spec_read_reg_abs(regs, sr, width, has_rex);
                assert(spec_abs_byte_is_pub(aw.bytes[k]));
                let sw_inst = spec_instantiate_word(nodes, aw, env);
                if k == 0 {
                    assert(sw.bytes[0] == sw_inst.bytes[0]);
                } else if k == 1 {
                    assert(sw.bytes[1] == sw_inst.bytes[1]);
                } else if k == 2 {
                    assert(sw.bytes[2] == sw_inst.bytes[2]);
                } else if k == 3 {
                    assert(sw.bytes[3] == sw_inst.bytes[3]);
                } else if k == 4 {
                    assert(sw.bytes[4] == sw_inst.bytes[4]);
                } else if k == 5 {
                    assert(sw.bytes[5] == sw_inst.bytes[5]);
                } else if k == 6 {
                    assert(sw.bytes[6] == sw_inst.bytes[6]);
                } else {
                    assert(k == 7);
                    assert(sw.bytes[7] == sw_inst.bytes[7]);
                }
            }
            Operand::Mem(_) => {}
        }
        if k == 0 {
            assert(m[a] == sw.bytes[0]);
        } else if k == 1 {
            assert(m[a] == sw.bytes[1]);
        } else if k == 2 {
            assert(m[a] == sw.bytes[2]);
        } else if k == 3 {
            assert(m[a] == sw.bytes[3]);
        } else if k == 4 {
            assert(m[a] == sw.bytes[4]);
        } else if k == 5 {
            assert(m[a] == sw.bytes[5]);
        } else if k == 6 {
            assert(m[a] == sw.bytes[6]);
        } else {
            assert(k == 7);
            assert(m[a] == sw.bytes[7]);
        }
    }
}

proof fn lemma_step_regions_same_perms(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    r_idx: u8,
    env: PubEnv,
)
    ensures
        forall|a: u64|
            #![auto]
            spec_region_addr_readable(nodes, spec_m3_step_regions(regions, r_idx), env, a)
                == spec_region_addr_readable(nodes, regions, env, a)
            && spec_region_addr_writable(nodes, spec_m3_step_regions(regions, r_idx), env, a)
                == spec_region_addr_writable(nodes, regions, env, a)
            && spec_region_addr_sink(nodes, spec_m3_step_regions(regions, r_idx), env, a)
                == spec_region_addr_sink(nodes, regions, env, a)
            && spec_region_addr_dma(nodes, spec_m3_step_regions(regions, r_idx), env, a)
                == spec_region_addr_dma(nodes, regions, env, a),
{
    let sr = spec_m3_step_regions(regions, r_idx);
    assert forall|a: u64|
        spec_region_addr_readable(nodes, sr, env, a) == spec_region_addr_readable(nodes, regions, env, a)
        && spec_region_addr_writable(nodes, sr, env, a) == spec_region_addr_writable(nodes, regions, env, a)
        && spec_region_addr_sink(nodes, sr, env, a) == spec_region_addr_sink(nodes, regions, env, a)
        && spec_region_addr_dma(nodes, sr, env, a) == spec_region_addr_dma(nodes, regions, env, a)
    by {
        if spec_region_addr_readable(nodes, sr, env, a) {
            let r = choose|r: int| 0 <= r < sr.len() && spec_region_contains(spec_region_base(nodes, #[trigger] sr[r], env), spec_region_len(nodes, sr[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_readable(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, sr[r], env), spec_region_len(nodes, sr[r], env), a));
        }
        if spec_region_addr_writable(nodes, sr, env, a) {
            let r = choose|r: int| 0 <= r < sr.len() && spec_region_is_writable((#[trigger] sr[r]).kind) && spec_region_contains(spec_region_base(nodes, sr[r], env), spec_region_len(nodes, sr[r], env), a);
            assert(spec_region_is_writable(regions[r].kind) && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_writable(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_is_writable(sr[r].kind) && spec_region_contains(spec_region_base(nodes, sr[r], env), spec_region_len(nodes, sr[r], env), a));
        }
        if spec_region_addr_sink(nodes, sr, env, a) {
            let r = choose|r: int| 0 <= r < sr.len() && (#[trigger] sr[r]).is_sink && spec_region_contains(spec_region_base(nodes, sr[r], env), spec_region_len(nodes, sr[r], env), a);
            assert(regions[r].is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_sink(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(sr[r].is_sink && spec_region_contains(spec_region_base(nodes, sr[r], env), spec_region_len(nodes, sr[r], env), a));
        }
        if spec_region_addr_dma(nodes, sr, env, a) {
            let r = choose|r: int| 0 <= r < sr.len() && (#[trigger] sr[r]).is_dma && spec_region_contains(spec_region_base(nodes, sr[r], env), spec_region_len(nodes, sr[r], env), a);
            assert(regions[r].is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_dma(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(sr[r].is_dma && spec_region_contains(spec_region_base(nodes, sr[r], env), spec_region_len(nodes, sr[r], env), a));
        }
    };
}


/// Computes the post-instruction `PubEnv` corresponding to `env`.
pub open spec fn spec_m3_post_env(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    old_core: SymCoreState,
    old_ovs: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    post_cur_var: u16,
    bound_load: Option<FreshLoadBind>,
    used_pub_r_idx: Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    env: PubEnv,
) -> PubEnv {
    if spec_is_ext_nonterm_inst(inst) {
        let k_bound = ((post_cur_var as int) - (pre_cur_var as int)) as nat;
        spec_bind_ext_vars_env(env, pre_cur_var, spec_ext_step_vals(inst, k_bound, ext))
    } else {
        match used_pub_r_idx {
            Some(r_idx) => match bound_load {
                None => env,
                Some(flb) => spec_bind_fresh_load_env(
                    nodes,
                    spec_m3_step_regions(regions, r_idx),
                    spec_m3_strip_secret_ovs(old_ovs, r_idx),
                    flb,
                    env,
                ),
            },
            None => {
                let env_ld = match bound_load {
                    None => env,
                    Some(flb) => spec_bind_fresh_load_env(nodes, regions, old_ovs, flb, env),
                };
                let rel_pre = spec_instantiate_rel(
                    nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ld,
                );
                match spec_step_inst_ct(inst, inst_len, rel_pre) {
                    Some(rel_step) => spec_sync_rw_pub_mem(env_ld, rel_step.mem),
                    None => env_ld,
                }
            }
        }
    }
}


#[verifier::spinoff_prover]
#[verifier::rlimit(70)]
fn step_m3_ext_inst_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    var_bounds: &[u16; MAX_BLOCK_NODES],
    bound_load: &mut Option<FreshLoadBind>,
    used_pub_r_idx: &mut Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
    m3_inst: &M3InstCert<'_>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        num_vars < 65535,
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_regions_wf(regions@, nodes@.len() as int),
        regions@.len() <= MAX_M3_REGIONS,
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
        *old(bound_load) == None,
        spec_is_ext_nonterm_inst(inst),
        hint.st_promote.is_none(),
        !(matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }) && hint.res_hi_node.is_some()),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && *final(pr_len) <= MAX_PUB_RANGES
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions@, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (*old(cur_var) as int) <= (*final(cur_var) as int)
            && ((*final(cur_var) > *old(cur_var)) ==> (
                (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
                && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
                && spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), old(overrides)@.subrange(0, *old(ov_len) as int), *old(cur_var),
                )
                && spec_pub_ranges_var_bounds_ok(
                    nodes@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), *old(cur_var),
                )
            ))
            && (if spec_is_ext_nonterm_inst(inst) {
                *final(bound_load) == None
                    && *final(used_pub_r_idx) == None
                    && spec_ext_vars_decl_ok(bctx, *old(cur_var), *final(cur_var))
            } else {
                match *final(used_pub_r_idx) {
                    None => spec_load_bind_step_ok(
                        nodes@, regions@, rdata_base, rdata@, steps@,
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        bctx, *old(cur_var), *final(cur_var), None, *final(bound_load),
                    ),
                    Some(r_idx) => (r_idx as int) < regions@.len()
                        && match *final(bound_load) {
                            None => *final(cur_var) == *old(cur_var),
                            Some(flb) => flb.inv_idx.is_none()
                                && flb.var_idx == *old(cur_var)
                                && (*old(cur_var) as int) < 65535
                                && (*final(cur_var) as int) == (*old(cur_var) as int) + 1
                                && (bctx.num_entry_vars as int) <= (flb.var_idx as int)
                                && (flb.var_idx as int) - (bctx.num_entry_vars as int) < bctx.fresh_vars@.len()
                                && bctx.fresh_vars@[(flb.var_idx - bctx.num_entry_vars) as int] == FreshVarDecl::Unconstrained,
                        },
                }
            })
            && (forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext, s1),
                    eval_inst_ext_spec(inst, inst_len, ext, s2),
                    spec_m3_post_env(
                        nodes@, regions@, *old(core),
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env2,
                        s2,
                    )
                ]
                ({
                    let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let old_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
                    let post_prs = final(pub_ranges)@.subrange(0, *final(pr_len) as int);
                    let env_ext = spec_m3_post_env(
                        nodes@, regions@, *old(core), old_ovs,
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    );
                    let env_ld = env_ext;
                    (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ld)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_ld)
                        && ((*final(cur_var) > *old(cur_var)) ==> env.vars.len() >= (*final(cur_var) as nat))
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env1,
                            s1,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env2,
                            s2,
                        )
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2))
                    ==> ({
                        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                        let post_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, post_ovs, env_ext,
                        );
                        let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.rip == final(core).rip
                            && opt2.unwrap().0.rip == final(core).rip
                            && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                            && opt1.unwrap().0.mem == s1.mem
                            && opt2.unwrap().0.mem == s2.mem
                    })
                }))
        ),
{
    let ghost old_core = *core;
    let ghost old_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost old_prs = pub_ranges@.subrange(0, *pr_len as int);
    let ghost pre_cur_var = *cur_var;
    if m3_inst.pub_range_load.is_some() {
        return false;
    }
    *used_pub_r_idx = None;
    if !check_state_var_bounds_exec(nodes, regions, core, overrides, *ov_len, var_bounds, *cur_var) {
        return false;
    }
    proof {
        assert forall|k: int| 0 <= k < (*pr_len as int) implies
            (#[trigger] pub_ranges@[k]).off_node < nodes@.len()
            && pub_ranges@[k].len_node < nodes@.len()
        by {
            assert(pub_ranges@.subrange(0, *pr_len as int)[k] == pub_ranges@[k]);
        };
    }
    if !check_pub_ranges_var_bounds_exec(pub_ranges, *pr_len, var_bounds, *cur_var, Ghost(nodes@)) {
        return false;
    }
    if !step_sym_ext_inst(
        nodes, num_vars, regions, steps, rdata_base, rdata,
        core, overrides, *ov_len, bctx, cur_var, inst, inst_len, hint,
    ) {
        return false;
    }
    proof {
        let k_bound = ((*cur_var as int) - (pre_cur_var as int)) as nat;
        let ghost post_ovs = overrides@.subrange(0, *ov_len as int);
        let ghost post_prs = pub_ranges@.subrange(0, *pr_len as int);
        assert(post_ovs =~= old_ovs);
        assert(post_prs =~= old_prs);
        assert forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger
                eval_inst_ext_spec(inst, inst_len, ext, s1),
                eval_inst_ext_spec(inst, inst_len, ext, s2),
                spec_m3_post_env(
                    nodes@, regions@, old_core, old_ovs,
                    pre_cur_var, *cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                    ),
                    param_env1,
                    s1,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                    ),
                    param_env2,
                    s2,
                )
            ]
            ({
                let env_ext = spec_m3_post_env(
                    nodes@, regions@, old_core, old_ovs,
                    pre_cur_var, *cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                );
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ext)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_ext)
                    && ((*cur_var > pre_cur_var) ==> env.vars.len() >= (*cur_var as nat))
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env,
                            spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                        ),
                        param_env1,
                        s1,
                    )
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env,
                            spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                        ),
                        param_env2,
                        s2,
                    )
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2)
            })
            implies ({
                let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                let env_ext = spec_m3_post_env(
                    nodes@, regions@, old_core, old_ovs,
                    pre_cur_var, *cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                );
                let rel_post = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, post_ovs, env_ext);
                let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                opt1.is_some()
                    && opt2.is_some()
                    && opt1.unwrap().1 == opt2.unwrap().1
                    && opt1.unwrap().0.rip == core.rip
                    && opt2.unwrap().0.rip == core.rip
                    && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                    && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                    && opt1.unwrap().0.mem == s1.mem
                    && opt2.unwrap().0.mem == s2.mem
            })
        by {
            let env_ext = spec_m3_post_env(
                nodes@, regions@, old_core, old_ovs,
                pre_cur_var, *cur_var, *bound_load, *used_pub_r_idx,
                inst, inst_len, ext, env,
            );
            let rel_pre_e = spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
            let rel_w_e = spec_with_pub_ranges(nodes@, regions@, old_prs, env_ext, rel_pre_e);
            if *cur_var > pre_cur_var {
                lemma_m3_instantiate_rel_var_bound_eq(
                    nodes@, num_vars as int, regions@, old_prs, old_core, old_ovs, pre_cur_var, env, env_ext,
                );
            } else {
                assert(spec_ext_step_vals(inst, k_bound, ext).len() == 0);
                assert(env_ext.vars =~= env.vars);
                assert(env_ext == env);
            }
            lemma_with_pub_ranges_subsumes_base(nodes@, regions@, old_prs, env_ext, rel_pre_e);
            lemma_rel_subsumes_matches(rel_pre_e, rel_w_e, param_env1, s1);
            lemma_rel_subsumes_matches(rel_pre_e, rel_w_e, param_env2, s2);
            assert(spec_ext_env_ok(pre_cur_var, k_bound, inst, ext, env_ext));
            let rel_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre_e).unwrap();
            lemma_step_ext_ct_single_refinement(inst, inst_len, ext, rel_pre_e, rel_step, param_env1, s1);
            lemma_step_ext_ct_single_refinement(inst, inst_len, ext, rel_pre_e, rel_step, param_env2, s2);
            let (s1_n, o1) = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap();
            let (s2_n, o2) = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap();
            assert(o1 == o2);
            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1);
            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2);
            assert(spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre_e).mem_write.is_none()) by {
                reveal(spec_step_obs_ext_ct);
                reveal(spec_step_obs_raw_ct);
            };
            assert(s1_n.mem == s1.mem && s2_n.mem == s2.mem);
            let rel_post = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, post_ovs, env_ext);
            let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
            lemma_rel_subsumes_matches(rel_post, rel_step, param_env1, s1_n);
            lemma_rel_subsumes_matches(rel_post, rel_step, param_env2, s2_n);
            assert forall|a: u64| #[trigger] rel_w_post.mem_readable[a] implies (
                sec_byte_matches(rel_w_post.mem[a], param_env1, s1_n.mem[a])
                && sec_byte_matches(rel_w_post.mem[a], param_env2, s2_n.mem[a])
            ) by {
                lemma_all_u64_contains(a);
                if post_prs.len() > 0 && rel_post.mem[a] == SecByte::Secret && spec_addr_in_pub_ranges(nodes@, regions@, post_prs, env_ext, a) {
                    assert(rel_pre_e.mem[a] == SecByte::Secret);
                    assert(rel_w_e.mem[a] == SecByte::Public(env_ext.rw_pub_mem[a]));
                }
            };
        };
    }
    true
}

#[verifier::opaque]
pub open spec fn spec_m3_nonwritten_regions_preserved(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    written_region: Option<u8>,
    env_ext: PubEnv,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    s1_n: SpecConcreteState,
    s2_n: SpecConcreteState,
) -> bool {
    forall|r: int, a: u64|
        #![trigger regions[r], s1.mem[a]]
        0 <= r < regions.len()
            && regions[r].kind == RegionKind::BufferRw
            && written_region != Some(r as u8)
            && spec_region_contains(
                spec_region_base(nodes, regions[r], env_ext),
                spec_region_len(nodes, regions[r], env_ext),
                a,
            )
        ==> s1_n.mem[a] == s1.mem[a] && s2_n.mem[a] == s2.mem[a]
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) proof fn lemma_step_m3_branch_a_nonwritten_mem(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    inst: X86Inst,
    inst_len: u64,
    hint: InstCertHint,
    wm_opt: Option<(Width, MemAccessCert)>,
    ext: ExtStepInput,
    env_ld: PubEnv,
    env_ext: PubEnv,
    rel_pre_ld: SpecRelState,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    s1_n: SpecConcreteState,
    s2_n: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_ld),
        env_ext.vars == env_ld.vars,
        env_ext.pub_mem == env_ld.pub_mem,
        eval_inst_ext_spec(inst, inst_len, ext, s1) == Some((s1_n, spec_step_obs_ct(inst, inst_len, rel_pre_ld))),
        eval_inst_ext_spec(inst, inst_len, ext, s2) == Some((s2_n, spec_step_obs_ct(inst, inst_len, rel_pre_ld))),
        wm_opt is None ==> (
            !spec_inst_writes_mem(inst)
            && spec_m3_written_region(inst, hint) is None
            && spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write is None
        ),
        wm_opt matches Some((w_w, mc_dst)) ==> (
            (mc_dst.region_idx as int) < regions.len()
            && spec_m3_written_region(inst, hint) == Some(mc_dst.region_idx)
            && spec_mem_access_valid(nodes, regions, w_w, mc_dst, env_ld)
            && (spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write is None
                || spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write == Some((spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld), spec_width_u8(w_w))))
        ),
    ensures
        spec_m3_nonwritten_regions_preserved(
            nodes, regions, spec_m3_written_region(inst, hint), env_ext, s1, s2, s1_n, s2_n,
        ),
{
    reveal(spec_m3_nonwritten_regions_preserved);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1);
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2);
    let t1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap();
    let t2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap();
    assert(t1.0 == s1_n && t1.1 == spec_step_obs_ct(inst, inst_len, rel_pre_ld));
    assert(t2.0 == s2_n && t2.1 == spec_step_obs_ct(inst, inst_len, rel_pre_ld));
    assert(t1.1.mem_write == spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write);
    assert(t2.1.mem_write == spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write);
    assert forall|r: int, a: u64|
        #![trigger regions[r], s1.mem[a]]
        0 <= r < regions.len()
            && regions[r].kind == RegionKind::BufferRw
            && spec_m3_written_region(inst, hint) != Some(r as u8)
            && spec_region_contains(
                spec_region_base(nodes, regions[r], env_ext),
                spec_region_len(nodes, regions[r], env_ext),
                a,
            )
        implies s1_n.mem[a] == s1.mem[a] && s2_n.mem[a] == s2.mem[a]
    by {
        match wm_opt {
            None => {
                assert(t1.1.mem_write is None && t2.1.mem_write is None);
                assert(t1.0.mem == s1.mem && t2.0.mem == s2.mem);
            }
            Some((w_w, mc_dst)) => {
                let mc_r = mc_dst.region_idx as int;
                assert(r != mc_r);
                assert(spec_region_wf(regions[r], nodes.len() as int));
                assert(spec_region_wf(regions[mc_r], nodes.len() as int));
                lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_ext, env_ld);
                lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_ext, env_ld);
                assert(spec_region_contains(
                    spec_region_base(nodes, regions[r], env_ld),
                    spec_region_len(nodes, regions[r], env_ld),
                    a,
                ));
                assert(!spec_regions_may_overlap(regions[r].kind, regions[mc_r].kind));
                assert(spec_ranges_disjoint(
                    spec_region_base(nodes, regions[r], env_ld),
                    spec_region_len(nodes, regions[r], env_ld) as nat,
                    spec_region_base(nodes, regions[mc_r], env_ld),
                    spec_region_len(nodes, regions[mc_r], env_ld) as nat,
                ));
                let w_ea = spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld);
                assert(spec_width_u8(w_w) == (w_w.spec_bytes() as u8));
                if (w_ea as int) <= (a as int) && (a as int) < (w_ea as int) + (spec_width_u8(w_w) as int) {
                    let k = (a as int) - (w_ea as int);
                    let ak_chk = ((spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld) + k) as u64);
                    assert(ak_chk == a);
                    assert(spec_region_contains(
                        spec_region_base(nodes, regions[mc_r], env_ld),
                        spec_region_len(nodes, regions[mc_r], env_ld),
                        ak_chk,
                    ));
                    assert(false);
                }
                assert(t1.0.mem[a] == s1.mem[a] && t2.0.mem[a] == s2.mem[a]);
            }
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_step_m3_branch_a_post_mem_matches(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    old_core: SymCoreState,
    old_ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    post_prs: Seq<PubMemRange>,
    wm_opt: Option<(Width, MemAccessCert)>,
    all_pub_mov: bool,
    inst: X86Inst,
    inst_len: u64,
    fallthrough: u64,
    ext: ExtStepInput,
    env_ld: PubEnv,
    env_ext: PubEnv,
    rel_pre_ld: SpecRelState,
    rel_w_ld: SpecRelState,
    rel_step: SpecRelState,
    rel_post: SpecRelState,
    rel_w_post: SpecRelState,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    s1_n: SpecConcreteState,
    s2_n: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_pub_ranges_wf(old_prs, regions, nodes.len() as int),
        spec_pub_ranges_wf(post_prs, regions, nodes.len() as int),
        spec_overrides_wf(old_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_default_compat(regions, old_ovs),
        spec_abs_regs_wf(old_core.regs@, nodes.len() as int),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_ld),
        env_ext.vars == env_ld.vars,
        env_ext.pub_mem == env_ld.pub_mem,
        env_ext == spec_sync_rw_pub_mem(env_ld, rel_step.mem),
        rel_pre_ld == spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ld),
        rel_pre_ld.rip.wrapping_add(inst_len) == fallthrough,
        rel_w_ld == spec_with_pub_ranges(nodes, regions, old_prs, env_ld, rel_pre_ld),
        rel_w_post == spec_with_pub_ranges(nodes, regions, post_prs, env_ext, rel_post),
        spec_step_inst_ct(inst, inst_len, rel_pre_ld) == Some(rel_step),
        rel_subsumes(rel_post, rel_step),
        rel_matches(rel_post, param_env1, s1_n),
        rel_matches(rel_post, param_env2, s2_n),
        rel_matches(rel_step, param_env1, s1_n),
        rel_matches(rel_step, param_env2, s2_n),
        rel_matches(rel_w_ld, param_env1, s1),
        rel_matches(rel_w_ld, param_env2, s2),
        eval_inst_ext_spec(inst, inst_len, ext, s1) == Some((s1_n, spec_step_obs_ct(inst, inst_len, rel_pre_ld))),
        eval_inst_ext_spec(inst, inst_len, ext, s2) == Some((s2_n, spec_step_obs_ct(inst, inst_len, rel_pre_ld))),
        wm_opt is None ==> spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write is None,
        wm_opt matches Some((w_w, mc_dst)) ==> (
            spec_mem_access_valid(nodes, regions, w_w, mc_dst, env_ld)
            && (spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write is None
                || spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write == Some((spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld), spec_width_u8(w_w))))
            && (all_pub_mov ==> (
                (match inst {
                    X86Inst::Mov { width, has_rex, dst: RegOrMem::Mem(_), src_op } => match src_op {
                        Operand::Imm(_) => true,
                        Operand::Reg(sr) =>
                            sr < 16 && spec_abs_word_is_pub(spec_read_reg_abs(old_core.regs@, sr, width, has_rex), width),
                        Operand::Mem(_) => false,
                    },
                    _ => false,
                })
                && spec_m3_write_addr_matches(inst, fallthrough, w_w, rel_pre_ld, spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld))
            ))
            && (!all_pub_mov ==> (
                forall|k: int| 0 <= k < w_w.spec_bytes() ==>
                    !spec_addr_in_pub_ranges(nodes, regions, post_prs, env_ld, #[trigger] ((spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld) + k) as u64))
            ))
        ),
        forall|oi: int, pj: int|
            0 <= oi < old_ovs.len()
                && 0 <= pj < post_prs.len()
                && (#[trigger] old_ovs[oi]).region_idx == (#[trigger] post_prs[pj]).region_idx
            ==> match old_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        (wm_opt is None || all_pub_mov) ==> (
            forall|a: u64|
                #[trigger] spec_addr_in_pub_ranges(nodes, regions, post_prs, env_ld, a)
                    && (match wm_opt {
                        Some((w_w, mc_dst)) => !((spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld) as int) <= (a as int)
                            && (a as int) < (spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld) as int) + w_w.spec_bytes()),
                        None => true,
                    })
                ==> spec_addr_in_pub_ranges(nodes, regions, old_prs, env_ld, a)
        ),
        (!all_pub_mov && wm_opt.is_some()) ==> (
            forall|j: int| 0 <= j < post_prs.len() ==> #[trigger] spec_pub_range_in_seq(post_prs[j], old_prs)
        ),
    ensures
        forall|a: u64| #[trigger] rel_w_post.mem_readable[a] ==> (
            sec_byte_matches(rel_w_post.mem[a], param_env1, s1_n.mem[a])
            && sec_byte_matches(rel_w_post.mem[a], param_env2, s2_n.mem[a])
        ),
{
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1);
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2);
    lemma_step_ct_mem_write_frame(inst, inst_len, rel_pre_ld);
    let t1 = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap();
    let t2 = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap();
    assert(t1.0 == s1_n && t2.0 == s2_n);
    assert(t1.1.mem_write == spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write);
    assert(t2.1.mem_write == spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write);
    assert forall|a: u64| #[trigger] rel_w_post.mem_readable[a] implies (
        sec_byte_matches(rel_w_post.mem[a], param_env1, s1_n.mem[a])
        && sec_byte_matches(rel_w_post.mem[a], param_env2, s2_n.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        reveal(spec_addr_in_pub_ranges);
        if post_prs.len() > 0 && rel_post.mem[a] == SecByte::Secret && spec_addr_in_pub_ranges(nodes, regions, post_prs, env_ext, a) {
            assert(sec_byte_subsumes(rel_post.mem[a], rel_step.mem[a]));
            match rel_step.mem[a] {
                SecByte::Public(v) => {
                    assert(env_ext.rw_pub_mem[a] == v);
                    assert(rel_step.mem_readable[a]);
                    assert(sec_byte_matches(rel_step.mem[a], param_env1, s1_n.mem[a]));
                    assert(sec_byte_matches(rel_step.mem[a], param_env2, s2_n.mem[a]));
                }
                _ => {
                    let j = choose|j: int| 0 <= j < post_prs.len()
                        && spec_addr_in_pub_range(nodes, regions, #[trigger] post_prs[j], env_ext, a);
                    let pr_j = post_prs[j];
                    let r = pr_j.region_idx as int;
                    assert(spec_pub_range_wf(pr_j, regions, nodes.len() as int));
                    assert(spec_region_wf(regions[r], nodes.len() as int));
                    lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_ext, env_ld);
                    lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_ext, env_ld);
                    lemma_eval_node_same_sym(nodes, pr_j.off_node as nat, env_ext, env_ld);
                    lemma_eval_node_same_sym(nodes, pr_j.len_node as nat, env_ext, env_ld);
                    assert(spec_addr_in_pub_range(nodes, regions, pr_j, env_ld, a));
                    lemma_addr_in_pub_ranges_same_sym(nodes, regions, post_prs, env_ext, env_ld, a);
                    if let Some((w_w, mc_dst)) = wm_opt {
                        let w_ea = spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld);
                        if (w_ea as int) <= (a as int) && (a as int) < (w_ea as int) + w_w.spec_bytes() {
                            let k = (a as int) - (w_ea as int);
                            let ak_chk = ((spec_eval_node(nodes, mc_dst.addr_node as nat, env_ld) + k) as u64);
                            assert(ak_chk == a);
                            if all_pub_mov {
                                lemma_all_pub_mov_writes_public(
                                    nodes, old_core.regs@, env_ld, inst, inst_len, rel_pre_ld, w_w, w_ea, a,
                                );
                                assert(false);
                            } else {
                                assert(!spec_addr_in_pub_ranges(nodes, regions, post_prs, env_ld, ak_chk));
                                assert(false);
                            }
                        }
                    }
                    assert(rel_step.mem[a] == rel_pre_ld.mem[a]);
                    assert(t1.0.mem[a] == s1.mem[a] && t2.0.mem[a] == s2.mem[a]);
                    assert(s1_n.mem[a] == s1.mem[a] && s2_n.mem[a] == s2.mem[a]);
                    lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, old_ovs, env_ld, r, a, 0);
                    let off = (a as int) - (spec_region_base(nodes, regions[r], env_ld) as int);
                    if let Some(ab) = spec_lookup_override_opt(old_ovs, r as u8, off) {
                        lemma_lookup_override_some_in_seq(old_ovs, r as u8, off, ab);
                        let oi = choose|oi: int| 0 <= oi < old_ovs.len()
                            && (#[trigger] old_ovs[oi]).region_idx == (r as u8)
                            && (old_ovs[oi].off as int) == off
                            && old_ovs[oi].val == ab;
                        assert(old_ovs[oi].region_idx == post_prs[j].region_idx);
                        assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
                    }
                    assert(rel_pre_ld.mem[a] == SecByte::Secret);
                    if wm_opt.is_none() || all_pub_mov {
                        assert(spec_addr_in_pub_ranges(nodes, regions, post_prs, env_ld, a));
                        assert(spec_addr_in_pub_ranges(nodes, regions, old_prs, env_ld, a));
                    } else {
                        assert(spec_pub_range_in_seq(post_prs[j], old_prs));
                        let m = choose|m: int| 0 <= m < old_prs.len() && #[trigger] old_prs[m] == post_prs[j];
                        assert(spec_addr_in_pub_range(nodes, regions, old_prs[m], env_ld, a));
                        lemma_addr_in_pub_range_implies_in_ranges(nodes, regions, old_prs, env_ld, a, m);
                    }
                    assert(rel_w_ld.mem[a] == SecByte::Public(env_ld.rw_pub_mem[a]));
                    assert(rel_w_ld.mem_readable[a]);
                    assert(s1.mem[a] == env_ld.rw_pub_mem[a] && s2.mem[a] == env_ld.rw_pub_mem[a]);
                    assert(env_ext.rw_pub_mem[a] == env_ld.rw_pub_mem[a]);
                }
            }
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(180)]
fn step_m3_branch_a_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    var_bounds: &[u16; MAX_BLOCK_NODES],
    bound_load: &mut Option<FreshLoadBind>,
    used_pub_r_idx: &mut Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
    m3_inst: &M3InstCert<'_>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        num_vars < 65535,
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_regions_wf(regions@, nodes@.len() as int),
        regions@.len() <= MAX_M3_REGIONS,
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
        *old(bound_load) == None,
        !spec_is_ext_nonterm_inst(inst),
        m3_inst.pub_range_load.is_none(),
        hint.st_promote.is_none(),
        !(matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }) && hint.res_hi_node.is_some()),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && *final(pr_len) <= MAX_PUB_RANGES
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions@, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (*old(cur_var) as int) <= (*final(cur_var) as int)
            && ((*final(cur_var) > *old(cur_var)) ==> (
                (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
                && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
                && spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), old(overrides)@.subrange(0, *old(ov_len) as int), *old(cur_var),
                )
                && spec_pub_ranges_var_bounds_ok(
                    nodes@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), *old(cur_var),
                )
            ))
            && *final(used_pub_r_idx) == None
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), None, *final(bound_load),
            )
            && (forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext, s1),
                    eval_inst_ext_spec(inst, inst_len, ext, s2),
                    spec_m3_post_env(
                        nodes@, regions@, *old(core),
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env2,
                        s2,
                    )
                ]
                ({
                    let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let old_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
                    let post_prs = final(pub_ranges)@.subrange(0, *final(pr_len) as int);
                    let env_ext = spec_m3_post_env(
                        nodes@, regions@, *old(core), old_ovs,
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    );
                    let env_ld = match *final(bound_load) {
                        None => env,
                        Some(flb) => spec_bind_fresh_load_env(nodes@, regions@, old_ovs, flb, env),
                    };
                    (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ld)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_ld)
                        && ((*final(cur_var) > *old(cur_var)) ==> env.vars.len() >= (*final(cur_var) as nat))
                        && spec_fresh_load_env_ok(nodes@, regions@, old_ovs, *final(bound_load), env_ld)
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env1,
                            s1,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env2,
                            s2,
                        )
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2))
                    ==> ({
                        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                        let post_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, post_ovs, env_ext,
                        );
                        let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.rip == final(core).rip
                            && opt2.unwrap().0.rip == final(core).rip
                            && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                            && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                            && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                            && spec_m3_nonwritten_regions_preserved(
                                nodes@, regions@, spec_m3_written_region(inst, *hint),
                                env_ext, s1, s2, opt1.unwrap().0, opt2.unwrap().0,
                            )
                    })
                }))
        ),
{
    let ghost old_core = *core;
    let ghost old_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost old_prs = pub_ranges@.subrange(0, *pr_len as int);
    let ghost pre_cur_var = *cur_var;
    let fallthrough = core.rip.wrapping_add(inst_len);

    *used_pub_r_idx = None;
    let pre_cur_var_exec = *cur_var;
    if !check_state_var_bounds_exec(nodes, regions, core, overrides, *ov_len, var_bounds, *cur_var) {
        return false;
    }
    proof {
        assert forall|k: int| 0 <= k < (*pr_len as int) implies
            (#[trigger] pub_ranges@[k]).off_node < nodes@.len()
            && pub_ranges@[k].len_node < nodes@.len()
        by {
            assert(pub_ranges@.subrange(0, *pr_len as int)[k] == pub_ranges@[k]);
        };
    }
    if !check_pub_ranges_var_bounds_exec(pub_ranges, *pr_len, var_bounds, *cur_var, Ghost(nodes@)) {
        return false;
    }
    let wm_opt = m3_inst_write_mem_cert(inst, hint);
    if inst_writes_mem_exec(inst) && wm_opt.is_none() {
        return false;
    }
    let pre_regs = core.regs;
    proof {
        assert(pre_regs@ == old_core.regs@);
    }
    let mut all_pub_mov = false;
    if let Some((w_w, mc_dst)) = wm_opt {
        if (mc_dst.addr_node as usize) >= nodes.len() {
            return false;
        }
        if !check_branch_a_write_addr_exec(
            nodes, num_vars, regions, rdata_base, rdata, steps, &pre_regs,
            inst, fallthrough, w_w, &mc_dst, hint,
        ) {
            return false;
        }
        all_pub_mov = check_is_all_pub_mov_store_exec(inst, &pre_regs, Ghost(nodes@.len() as int));
        if all_pub_mov {
            if let Some(ref prw) = m3_inst.pub_range_write {
                if !apply_pub_range_write_exec(
                    nodes, num_vars, regions, rdata_base, rdata, steps,
                    var_bounds, pre_cur_var_exec, pub_ranges, pr_len, w_w, &mc_dst, prw,
                ) {
                    return false;
                }
            }
        } else {
            if m3_inst.pub_range_write.is_some() {
                return false;
            }
            if !filter_pub_ranges_after_secret_store_exec(
                nodes, num_vars, regions, rdata_base, rdata, steps,
                pub_ranges, pr_len, w_w, &mc_dst, m3_inst.secret_store_survive,
            ) {
                return false;
            }
        }
    } else if m3_inst.pub_range_write.is_some() {
        return false;
    }
    if !check_no_param_ov_on_pub_range_regions_exec(overrides, *ov_len, pub_ranges, *pr_len) {
        return false;
    }
    let ghost prs_after_filter = pub_ranges@.subrange(0, *pr_len as int);
    proof {
        assert forall|oi: int, pj: int|
            0 <= oi < old_ovs.len()
                && 0 <= pj < prs_after_filter.len()
                && (#[trigger] old_ovs[oi]).region_idx == (#[trigger] prs_after_filter[pj]).region_idx
            implies match old_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }
        by {
            assert(overrides@[oi] == old_ovs[oi]);
            assert(pub_ranges@[pj] == prs_after_filter[pj]);
        };
    }
    if !step_sym_inst(
        nodes, num_vars, regions, steps, rdata_base, rdata,
        core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint,
    ) {
        return false;
    }
    if let Some(flb) = *bound_load {
        if (flb.addr_node as usize) >= nodes.len()
            || var_bounds[flb.addr_node as usize] > pre_cur_var_exec
        {
            return false;
        }
    }
    proof {
        let ghost post_prs = pub_ranges@.subrange(0, *pr_len as int);
        let ghost post_ovs = overrides@.subrange(0, *ov_len as int);
        assert forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger
                eval_inst_ext_spec(inst, inst_len, ext, s1),
                eval_inst_ext_spec(inst, inst_len, ext, s2),
                spec_m3_post_env(
                    nodes@, regions@, old_core, old_ovs,
                    pre_cur_var, *cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                    ),
                    param_env1,
                    s1,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                    ),
                    param_env2,
                    s2,
                )
            ]
            ({
                let env_ld = match *bound_load {
                    None => env,
                    Some(flb) => spec_bind_fresh_load_env(nodes@, regions@, old_ovs, flb, env),
                };
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ld)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_ld)
                    && ((*cur_var > pre_cur_var) ==> env.vars.len() >= (*cur_var as nat))
                    && spec_fresh_load_env_ok(nodes@, regions@, old_ovs, *bound_load, env_ld)
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env,
                            spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                        ),
                        param_env1,
                        s1,
                    )
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env,
                            spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                        ),
                        param_env2,
                        s2,
                    )
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2)
            })
            implies ({
                let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                let env_ext = spec_m3_post_env(
                    nodes@, regions@, old_core, old_ovs,
                    pre_cur_var, *cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                );
                let rel_post = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, post_ovs, env_ext);
                let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                opt1.is_some()
                    && opt2.is_some()
                    && opt1.unwrap().1 == opt2.unwrap().1
                    && opt1.unwrap().0.rip == core.rip
                    && opt2.unwrap().0.rip == core.rip
                    && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                    && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                    && spec_m3_nonwritten_regions_preserved(
                        nodes@, regions@, spec_m3_written_region(inst, *hint),
                        env_ext, s1, s2, opt1.unwrap().0, opt2.unwrap().0,
                    )
            })
        by {
            let env_ld = match *bound_load {
                None => env,
                Some(flb) => spec_bind_fresh_load_env(nodes@, regions@, old_ovs, flb, env),
            };
            if let Some(flb) = *bound_load {
                lemma_m3_instantiate_rel_var_bound_eq(
                    nodes@, num_vars as int, regions@, old_prs, old_core, old_ovs, pre_cur_var, env, env_ld,
                );
                assert forall|r: int| 0 <= r < regions@.len() implies (
                    spec_region_base(nodes@, #[trigger] regions@[r], env_ld)
                        == spec_region_base(nodes@, regions@[r], env)
                    && spec_region_len(nodes@, regions@[r], env_ld)
                        == spec_region_len(nodes@, regions@[r], env)
                ) by {
                    assert(spec_region_wf(regions@[r], nodes@.len() as int));
                    lemma_eval_node_var_bound(nodes@, num_vars as int, regions@[r].base_node as nat, pre_cur_var as nat, env_ld, env);
                    lemma_eval_node_var_bound(nodes@, num_vars as int, regions@[r].len_node as nat, pre_cur_var as nat, env_ld, env);
                };
                lemma_region_invs_hold_region_eq(nodes@, regions@, bctx.region_invs@, env, env_ld, s1);
                lemma_region_invs_hold_region_eq(nodes@, regions@, bctx.region_invs@, env, env_ld, s2);
            }
            let rel_pre_ld = spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ld);
            let rel_w_ld = spec_with_pub_ranges(nodes@, regions@, old_prs, env_ld, rel_pre_ld);
            assert(spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, *bound_load, env_ld));
            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre_ld).unwrap();
            let env_ext = spec_sync_rw_pub_mem(env_ld, rel_step.mem);
            assert(env_ext == spec_m3_post_env(
                nodes@, regions@, old_core, old_ovs,
                pre_cur_var, *cur_var, *bound_load, *used_pub_r_idx,
                inst, inst_len, ext, env,
            ));
            lemma_with_pub_ranges_subsumes_base(nodes@, regions@, old_prs, env_ld, rel_pre_ld);
            lemma_rel_subsumes_matches(rel_pre_ld, rel_w_ld, param_env1, s1);
            lemma_rel_subsumes_matches(rel_pre_ld, rel_w_ld, param_env2, s2);
            lemma_step_ext_single_refinement(inst, inst_len, ext, rel_pre_ld, rel_step, param_env1, s1);
            lemma_step_ext_single_refinement(inst, inst_len, ext, rel_pre_ld, rel_step, param_env2, s2);
            let (s1_n, o1) = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap();
            let (s2_n, o2) = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap();
            assert(o1 == o2);
            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1);
            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2);
            lemma_step_ct_mem_write_frame(inst, inst_len, rel_pre_ld);
            let rel_post = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, post_ovs, env_ext);
            let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
            lemma_rel_subsumes_matches(rel_post, rel_step, param_env1, s1_n);
            lemma_rel_subsumes_matches(rel_post, rel_step, param_env2, s2_n);

            assert(spec_rel_step_preserves_invs(
                nodes@, regions@, bctx.region_invs@, env_ld, env_ext, rel_pre_ld, rel_step, inst, inst_len,
            ));
            assert(eval_inst_ext_spec(inst, inst_len, ext, s1) == Some((s1_n, spec_step_obs_ct(inst, inst_len, rel_pre_ld))));
            assert(eval_inst_ext_spec(inst, inst_len, ext, s2) == Some((s2_n, spec_step_obs_ct(inst, inst_len, rel_pre_ld))));
            assert(rel_matches(rel_step, param_env1, s1_n));
            assert(rel_matches(rel_step, param_env2, s2_n));
            assert(spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, s1_n));
            assert(spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, s2_n));

            if let Some((w_w, mc_dst)) = wm_opt {
                assert(spec_mem_access_valid(nodes@, regions@, w_w, mc_dst, env_ld));
                let w_ea = spec_eval_node(nodes@, mc_dst.addr_node as nat, env_ld);
                assert(rel_pre_ld.regs == spec_instantiate_regs(nodes@, pre_regs@, env_ld));
                assert(rel_pre_ld.rip.wrapping_add(inst_len) == fallthrough);
                assert(spec_m3_write_addr_matches(inst, fallthrough, w_w, rel_pre_ld, w_ea));
                lemma_write_inst_obs_mem_write(inst, inst_len, rel_pre_ld, w_w, w_ea);
                assert(spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write == None
                    || spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write == Some((w_ea, spec_width_u8(w_w))));
            } else {
                lemma_non_write_inst_obs_no_mem_write(inst, inst_len, rel_pre_ld);
                assert(spec_step_obs_raw_ct(inst, inst_len, rel_pre_ld).mem_write == None);
            }

            if !all_pub_mov && wm_opt.is_some() {
                assert forall|j: int| 0 <= j < post_prs.len() implies #[trigger] spec_pub_range_in_seq(post_prs[j], old_prs) by {
                    assert(post_prs[j] == pub_ranges@[j]);
                };
            }
            lemma_step_m3_branch_a_post_mem_matches(
                nodes@, regions@, rdata_base, rdata@, old_core, old_ovs, old_prs, post_prs,
                wm_opt, all_pub_mov, inst, inst_len, fallthrough, ext, env_ld, env_ext,
                rel_pre_ld, rel_w_ld, rel_step, rel_post, rel_w_post, param_env1, param_env2,
                s1, s2, s1_n, s2_n,
            );
            lemma_step_m3_branch_a_nonwritten_mem(
                nodes@, regions@, rdata_base, rdata@, inst, inst_len, *hint, wm_opt,
                ext, env_ld, env_ext, rel_pre_ld, s1, s2, s1_n, s2_n,
            );
            assert(eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0 == s1_n);
            assert(eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0 == s2_n);
        };
    }
    true
}

pub open spec fn spec_m3_branch_b_mod_state(
    s: SpecConcreteState,
    rel_w_pre: SpecRelState,
    rel_step_pre: SpecRelState,
    env_ext: PubEnv,
) -> SpecConcreteState {
    SpecConcreteState {
        mem: Map::new(
            spec_all_u64_set(),
            |a: u64| if rel_w_pre.mem[a] == SecByte::Secret
                && rel_step_pre.mem[a] == SecByte::Public(env_ext.rw_pub_mem[a])
            {
                env_ext.rw_pub_mem[a]
            } else {
                s.mem[a]
            },
        ),
        ..s
    }
}

pub open spec fn spec_m3_pub_load_concrete_addr_eq(
    inst: X86Inst,
    fallthrough: u64,
    s: SpecConcreteState,
    ea: u64,
) -> bool {
    match inst {
        X86Inst::Mov { src_op: Operand::Mem(addr), .. }
        | X86Inst::AluBin { dst: RegOrMem::Reg(_), src_op: Operand::Mem(addr), .. } =>
            spec_eval_addr_concrete(s, addr, fallthrough) == Some(ea),
        X86Inst::Movzx { src: RegOrMem::Mem(addr), .. }
        | X86Inst::Movsx { src: RegOrMem::Mem(addr), .. }
        | X86Inst::Cmovcc { src: RegOrMem::Mem(addr), .. }
        | X86Inst::AluBin { dst: RegOrMem::Mem(addr), .. }
        | X86Inst::BitTest { base: RegOrMem::Mem(addr), .. } =>
            spec_eval_addr_concrete(s, addr, fallthrough) == Some(ea),
        X86Inst::Mul { form, .. } => {
            let addr_opt = match form {
                MulForm::OneOp { src: RegOrMem::Mem(a) }
                | MulForm::TwoOp { src: RegOrMem::Mem(a), .. }
                | MulForm::ThreeOp { src: RegOrMem::Mem(a), .. } => Some(a),
                _ => None,
            };
            addr_opt.is_some() && spec_eval_addr_concrete(s, addr_opt.unwrap(), fallthrough) == Some(ea)
        }
        X86Inst::Pop { .. } =>
            spec_read_reg_concrete(s.regs, 4u8, Width::W64, true) == ea,
        X86Inst::Leave =>
            spec_read_reg_concrete(s.regs, 5u8, Width::W64, true) == ea,
        _ => false,
    }
}

#[verifier::opaque]
pub open spec fn spec_m3_word_in_pub_range(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    pr: PubMemRange,
    env: PubEnv,
    ea: u64,
    w: Width,
) -> bool {
    (ea as int) + w.spec_bytes() <= (u64::MAX as int) + 1
        && spec_addr_in_pub_range(nodes, regions, pr, env, (ea + 0) as u64)
        && (w.spec_bytes() >= 2 ==> spec_addr_in_pub_range(nodes, regions, pr, env, (ea + 1) as u64))
        && (w.spec_bytes() >= 4 ==> (
            spec_addr_in_pub_range(nodes, regions, pr, env, (ea + 2) as u64)
            && spec_addr_in_pub_range(nodes, regions, pr, env, (ea + 3) as u64)
        ))
        && (w.spec_bytes() >= 8 ==> (
            spec_addr_in_pub_range(nodes, regions, pr, env, (ea + 4) as u64)
            && spec_addr_in_pub_range(nodes, regions, pr, env, (ea + 5) as u64)
            && spec_addr_in_pub_range(nodes, regions, pr, env, (ea + 6) as u64)
            && spec_addr_in_pub_range(nodes, regions, pr, env, (ea + 7) as u64)
        ))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) proof fn lemma_m3_branch_b_pre_env_ok(
    nodes: Seq<SymNode>,
    num_vars: int,
    regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    region_invs: Seq<RegionValInv>,
    old_core: SymCoreState,
    old_ovs: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    post_cur_var: u16,
    bound_load: Option<FreshLoadBind>,
    r_idx: u8,
    env: PubEnv,
    env_ext: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        (r_idx as int) < regions.len(),
        !regions[r_idx as int].is_dma,
        spec_region_uses_overrides(regions[r_idx as int].kind),
        spec_overrides_wf(old_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_default_compat(regions, old_ovs),
        forall|k: int| 0 <= k < old_ovs.len() && (#[trigger] old_ovs[k]).region_idx == r_idx ==>
            match old_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        env_ext == match bound_load {
            None => env,
            Some(flb) => spec_bind_fresh_load_env(
                nodes, spec_m3_step_regions(regions, r_idx), spec_m3_strip_secret_ovs(old_ovs, r_idx), flb, env,
            ),
        },
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, env),
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, env_ext),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_ext),
        (post_cur_var > pre_cur_var) ==> (
            spec_state_var_bounds_ok(nodes, regions, old_core, old_ovs, pre_cur_var)
            && env.vars.len() >= (post_cur_var as nat)
        ),
        match bound_load {
            None => post_cur_var == pre_cur_var,
            Some(flb) => flb.inv_idx.is_none()
                && flb.var_idx == pre_cur_var
                && (post_cur_var as int) == (pre_cur_var as int) + 1
                && (flb.addr_node as int) < nodes.len()
                && spec_node_var_bound(nodes, flb.addr_node as nat) <= pre_cur_var
                && spec_bound_load_valid(
                    nodes, spec_m3_step_regions(regions, r_idx), rdata_base, rdata, steps,
                    spec_m3_strip_secret_ovs(old_ovs, r_idx), region_invs, flb,
                ),
        },
    ensures
        spec_regions_wf(spec_m3_step_regions(regions, r_idx), nodes.len() as int),
        spec_regions_env_valid(nodes, spec_m3_step_regions(regions, r_idx), rdata_base, rdata, env_ext),
        spec_step_env_ok(
            nodes, spec_m3_step_regions(regions, r_idx), steps, rdata_base, rdata,
            spec_m3_strip_secret_ovs(old_ovs, r_idx), bound_load, env_ext,
        ),
{
    let step_regions = spec_m3_step_regions(regions, r_idx);
    let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
    lemma_strip_secret_ovs_props(
        old_ovs, old_ovs, r_idx, regions.len() as int, nodes.len() as int, regions, 0u8, 0int,
    );
    assert(spec_regions_wf(step_regions, nodes.len() as int)) by {
        assert forall|r: int| 0 <= r < regions.len() implies
            spec_region_wf(#[trigger] step_regions[r], nodes.len() as int)
        by {
            assert(spec_region_wf(regions[r], nodes.len() as int));
        };
    };
    assert(spec_regions_env_valid(nodes, step_regions, rdata_base, rdata, env_ext)) by {
        assert forall|r: int| 0 <= r < regions.len() implies (
            spec_region_base(nodes, #[trigger] step_regions[r], env_ext) == spec_region_base(nodes, regions[r], env_ext)
            && spec_region_len(nodes, step_regions[r], env_ext) == spec_region_len(nodes, regions[r], env_ext)
        ) by {
            assert(spec_region_wf(regions[r], nodes.len() as int));
        };
    };
    if let Some(flb) = bound_load {
        assert forall|k: int| 0 <= k < step_ovs_orig.len() implies
            #[trigger] spec_abs_byte_var_bound_ok(nodes, step_ovs_orig[k].val, pre_cur_var)
        by {
            let m = choose|m: int| 0 <= m < old_ovs.len() && step_ovs_orig[k] == old_ovs[m];
            assert(spec_abs_byte_var_bound_ok(nodes, old_ovs[m].val, pre_cur_var));
        };
        assert forall|r: int| 0 <= r < step_regions.len() implies (
            spec_node_var_bound(nodes, (#[trigger] step_regions[r]).base_node as nat) <= pre_cur_var
            && spec_node_var_bound(nodes, step_regions[r].len_node as nat) <= pre_cur_var
            && (match step_regions[r].kind {
                RegionKind::StackRetAddr { ret_node } => spec_node_var_bound(nodes, ret_node as nat) <= pre_cur_var,
                _ => true,
            })
        ) by {
            assert(step_regions[r].base_node == regions[r].base_node);
            assert(step_regions[r].len_node == regions[r].len_node);
            assert(step_regions[r].kind == regions[r].kind);
        };
        lemma_eval_node_var_bound(nodes, num_vars, flb.addr_node as nat, pre_cur_var as nat, env_ext, env);
        let ea_flb = spec_eval_node(nodes, flb.addr_node as nat, env);
        assert(spec_eval_node(nodes, flb.addr_node as nat, env_ext) == ea_flb);
        assert forall|k: int| 0 <= k < 8 implies
            spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env_ext, #[trigger] ((ea_flb + k) as u64), 0)
                == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, (ea_flb + k) as u64, 0)
        by {
            lemma_scan_region_byte_var_bound_m3(
                nodes, num_vars, step_regions, step_ovs_orig,
                pre_cur_var, env_ext, env, (ea_flb + k) as u64, 0,
            );
        };
        assert((ea_flb + 0) as u64 == ea_flb);
        assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env_ext, (ea_flb + 0) as u64, 0) == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, (ea_flb + 0) as u64, 0));
        assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env_ext, (ea_flb + 1) as u64, 0) == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, (ea_flb + 1) as u64, 0));
        assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env_ext, (ea_flb + 2) as u64, 0) == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, (ea_flb + 2) as u64, 0));
        assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env_ext, (ea_flb + 3) as u64, 0) == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, (ea_flb + 3) as u64, 0));
        assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env_ext, (ea_flb + 4) as u64, 0) == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, (ea_flb + 4) as u64, 0));
        assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env_ext, (ea_flb + 5) as u64, 0) == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, (ea_flb + 5) as u64, 0));
        assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env_ext, (ea_flb + 6) as u64, 0) == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, (ea_flb + 6) as u64, 0));
        assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env_ext, (ea_flb + 7) as u64, 0) == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, (ea_flb + 7) as u64, 0));
        assert(spec_fresh_load_env_ok(nodes, step_regions, step_ovs_orig, Some(flb), env_ext));
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) proof fn lemma_m3_branch_b_pre_matches(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    old_core: SymCoreState,
    old_ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    r_idx: u8,
    env_ext: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        (r_idx as int) < regions.len(),
        !regions[r_idx as int].is_dma,
        spec_region_uses_overrides(regions[r_idx as int].kind),
        spec_overrides_wf(old_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_default_compat(regions, old_ovs),
        forall|k: int| 0 <= k < old_ovs.len() && (#[trigger] old_ovs[k]).region_idx == r_idx ==>
            match old_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        spec_pub_ranges_wf(old_prs, regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_ext),
        spec_regions_env_valid(nodes, spec_m3_step_regions(regions, r_idx), rdata_base, rdata, env_ext),
        ({
            let rel_pre_base = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
            let rel_w_pre = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_pre_base);
            rel_matches(rel_w_pre, param_env1, s1) && rel_matches(rel_w_pre, param_env2, s2)
        }),
    ensures
        ({
            let step_regions = spec_m3_step_regions(regions, r_idx);
            let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
            let rel_pre_base = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
            let rel_w_pre = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_pre_base);
            let rel_step_pre = spec_instantiate_rel(nodes, step_regions, old_core.regs@, old_core.flags, old_core.rip, step_ovs_orig, env_ext);
            rel_matches(rel_step_pre, param_env1, spec_m3_branch_b_mod_state(s1, rel_w_pre, rel_step_pre, env_ext))
                && rel_matches(rel_step_pre, param_env2, spec_m3_branch_b_mod_state(s2, rel_w_pre, rel_step_pre, env_ext))
        }),
{
    let step_regions = spec_m3_step_regions(regions, r_idx);
    let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
    let rel_pre_base = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
    let rel_w_pre = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_pre_base);
    let rel_step_pre = spec_instantiate_rel(nodes, step_regions, old_core.regs@, old_core.flags, old_core.rip, step_ovs_orig, env_ext);
    let s1_mod = spec_m3_branch_b_mod_state(s1, rel_w_pre, rel_step_pre, env_ext);
    let s2_mod = spec_m3_branch_b_mod_state(s2, rel_w_pre, rel_step_pre, env_ext);

    lemma_strip_secret_ovs_props(
        old_ovs, old_ovs, r_idx, regions.len() as int, nodes.len() as int, regions, 0u8, 0int,
    );
    lemma_step_regions_same_perms(nodes, regions, r_idx, env_ext);
    assert(rel_step_pre.regs =~= rel_w_pre.regs);
    assert(rel_step_pre.mem_readable =~= rel_w_pre.mem_readable);
    assert(rel_step_pre.mem_writable =~= rel_w_pre.mem_writable);
    assert(rel_step_pre.mem_sink =~= rel_w_pre.mem_sink);
    assert(rel_step_pre.mem_dma =~= rel_w_pre.mem_dma);
    assert forall|a: u64| #[trigger] rel_step_pre.mem_readable[a] implies (
        sec_byte_matches(rel_step_pre.mem[a], param_env1, s1_mod.mem[a])
        && sec_byte_matches(rel_step_pre.mem[a], param_env2, s2_mod.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        lemma_with_pub_ranges_subsumes_base(nodes, regions, old_prs, env_ext, rel_pre_base);
        let rr = choose|rr: int| 0 <= rr < regions.len() && spec_region_contains(
            spec_region_base(nodes, #[trigger] regions[rr], env_ext),
            spec_region_len(nodes, regions[rr], env_ext),
            a,
        );
        lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, old_ovs, env_ext, rr, a, 0);
        lemma_scan_region_byte_exact(nodes, step_regions, rdata_base, rdata, step_ovs_orig, env_ext, rr, a, 0);
        if rr != (r_idx as int) {
            if region_uses_overrides_spec_val(regions[rr].kind) {
                let off = (a as int) - (spec_region_base(nodes, regions[rr], env_ext) as int);
                lemma_strip_secret_ovs_props(old_ovs, old_ovs, r_idx, regions.len() as int, nodes.len() as int, regions, rr as u8, off);
            }
            assert(rel_step_pre.mem[a] == rel_pre_base.mem[a]);
        } else {
            let off = (a as int) - (spec_region_base(nodes, regions[rr], env_ext) as int);
            lemma_strip_secret_ovs_final_lookup(old_ovs, r_idx, off);
            if let Some(ab) = spec_lookup_override_opt(old_ovs, r_idx, off) {
                lemma_lookup_override_some_in_seq(old_ovs, r_idx, off, ab);
                assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
            }
            if rel_w_pre.mem[a] == rel_step_pre.mem[a] {
                assert(sec_byte_matches(rel_w_pre.mem[a], param_env1, s1.mem[a]));
            }
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_m3_branch_b_read_local_mem(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    old_core: SymCoreState,
    old_ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    inst: X86Inst,
    inst_len: u64,
    hint: InstCertHint,
    w_ld: Width,
    mc_ld: MemAccessCert,
    prac: PubRangeAccessCert,
    r_idx: u8,
    env_ext: PubEnv,
    ext: ExtStepInput,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        (r_idx as int) < regions.len(),
        spec_region_uses_overrides(regions[r_idx as int].kind),
        spec_overrides_wf(old_ovs, regions.len() as int, nodes.len() as int),
        forall|k: int| 0 <= k < old_ovs.len() && (#[trigger] old_ovs[k]).region_idx == r_idx ==>
            match old_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        spec_pub_ranges_wf(old_prs, regions, nodes.len() as int),
        (prac.pub_range_idx as int) < old_prs.len(),
        old_prs[prac.pub_range_idx as int].region_idx == r_idx,
        (mc_ld.addr_node as int) < nodes.len(),
        spec_m3_pub_load_mem_cert(inst, hint) == Some((w_ld, mc_ld)),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_ext),
        spec_mem_access_valid(nodes, regions, w_ld, mc_ld, env_ext),
        ({
            let step_regions = spec_m3_step_regions(regions, r_idx);
            let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
            let rel_pre_base = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
            let rel_w_pre = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_pre_base);
            let rel_step_pre = spec_instantiate_rel(nodes, step_regions, old_core.regs@, old_core.flags, old_core.rip, step_ovs_orig, env_ext);
            let s1_mod = spec_m3_branch_b_mod_state(s1, rel_w_pre, rel_step_pre, env_ext);
            let s2_mod = spec_m3_branch_b_mod_state(s2, rel_w_pre, rel_step_pre, env_ext);
            let ea = spec_eval_node(nodes, mc_ld.addr_node as nat, env_ext);
            let fallthrough = old_core.rip.wrapping_add(inst_len);
            (ea as int) + w_ld.spec_bytes() <= (u64::MAX as int) + 1
                && spec_m3_word_in_pub_range(nodes, regions, old_prs[prac.pub_range_idx as int], env_ext, ea, w_ld)
                && s1.rip == old_core.rip
                && s2.rip == old_core.rip
                && spec_m3_pub_load_concrete_addr_eq(inst, fallthrough, s1, ea)
                && spec_m3_pub_load_concrete_addr_eq(inst, fallthrough, s2, ea)
                && eval_inst_ext_spec(inst, inst_len, ext, s1_mod).is_some()
                && eval_inst_ext_spec(inst, inst_len, ext, s2_mod).is_some()
        }),
    ensures
        ({
            let step_regions = spec_m3_step_regions(regions, r_idx);
            let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
            let rel_pre_base = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
            let rel_w_pre = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_pre_base);
            let rel_step_pre = spec_instantiate_rel(nodes, step_regions, old_core.regs@, old_core.flags, old_core.rip, step_ovs_orig, env_ext);
            let s1_mod = spec_m3_branch_b_mod_state(s1, rel_w_pre, rel_step_pre, env_ext);
            let s2_mod = spec_m3_branch_b_mod_state(s2, rel_w_pre, rel_step_pre, env_ext);
            let (s1m_n, o1m) = eval_inst_ext_spec(inst, inst_len, ext, s1_mod).unwrap();
            let (s2m_n, o2m) = eval_inst_ext_spec(inst, inst_len, ext, s2_mod).unwrap();
            eval_inst_ext_spec(inst, inst_len, ext, s1).is_some()
                && eval_inst_ext_spec(inst, inst_len, ext, s2).is_some()
                && ({
                    let (s1_n, o1) = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap();
                    let (s2_n, o2) = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap();
                    o1 == o1m
                        && o2 == o2m
                        && s1_n.regs == s1m_n.regs && s1_n.flags == s1m_n.flags
                        && s1_n.if_flag == s1m_n.if_flag && s1_n.rip == s1m_n.rip
                        && s1_n.irq_handler_rip == s1m_n.irq_handler_rip
                        && s1_n.mem == s1.mem && s1_n.mem_readable == s1.mem_readable
                        && s1_n.mem_writable == s1.mem_writable && s1_n.mem_sink == s1.mem_sink
                        && s1_n.mem_dma == s1.mem_dma
                        && s2_n.regs == s2m_n.regs && s2_n.flags == s2m_n.flags
                        && s2_n.if_flag == s2m_n.if_flag && s2_n.rip == s2m_n.rip
                        && s2_n.irq_handler_rip == s2m_n.irq_handler_rip
                        && s2_n.mem == s2.mem && s2_n.mem_readable == s2.mem_readable
                        && s2_n.mem_writable == s2.mem_writable && s2_n.mem_sink == s2.mem_sink
                        && s2_n.mem_dma == s2.mem_dma
                })
        }),
{
    let step_regions = spec_m3_step_regions(regions, r_idx);
    let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
    let rel_pre_base = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
    let rel_w_pre = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_pre_base);
    let rel_step_pre = spec_instantiate_rel(nodes, step_regions, old_core.regs@, old_core.flags, old_core.rip, step_ovs_orig, env_ext);
    let s1_mod = spec_m3_branch_b_mod_state(s1, rel_w_pre, rel_step_pre, env_ext);
    let s2_mod = spec_m3_branch_b_mod_state(s2, rel_w_pre, rel_step_pre, env_ext);

    let ea = spec_eval_node(nodes, mc_ld.addr_node as nat, env_ext);
    let pr = old_prs[prac.pub_range_idx as int];
    reveal(spec_m3_word_in_pub_range);
    assert forall|k: int|
        #![trigger s1.mem[(ea + k) as u64]]
        #![trigger s2.mem[(ea + k) as u64]]
        0 <= k < w_ld.spec_bytes()
    implies (
        s1.mem[(ea + k) as u64] == s1_mod.mem[(ea + k) as u64]
        && s2.mem[(ea + k) as u64] == s2_mod.mem[(ea + k) as u64]
    ) by {
        let ak = (ea + k) as u64;
        if k == 0 {
            assert(ak == (ea + 0) as u64);
        } else if k == 1 {
            assert(ak == (ea + 1) as u64);
        } else if k == 2 {
            assert(ak == (ea + 2) as u64);
        } else if k == 3 {
            assert(ak == (ea + 3) as u64);
        } else if k == 4 {
            assert(ak == (ea + 4) as u64);
        } else if k == 5 {
            assert(ak == (ea + 5) as u64);
        } else if k == 6 {
            assert(ak == (ea + 6) as u64);
        } else {
            assert(k == 7);
            assert(ak == (ea + 7) as u64);
        }
        lemma_all_u64_contains(ak);
        assert(spec_addr_in_pub_range(nodes, regions, pr, env_ext, ak));
        lemma_addr_in_pub_range_implies_in_ranges(nodes, regions, old_prs, env_ext, ak, prac.pub_range_idx as int);
        lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, old_ovs, env_ext, r_idx as int, ak, 0);
        let off = (ak as int) - (spec_region_base(nodes, regions[r_idx as int], env_ext) as int);
        if let Some(ab) = spec_lookup_override_opt(old_ovs, r_idx, off) {
            lemma_lookup_override_some_in_seq(old_ovs, r_idx, off, ab);
            assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
        }
        if rel_pre_base.mem[ak] == SecByte::Secret {
            assert(rel_w_pre.mem[ak] == SecByte::Public(env_ext.rw_pub_mem[ak]));
        }
    };
    lemma_eval_pure_read_local_mem(inst, inst_len, ext, s1, s1_mod, w_ld, ea);
    lemma_eval_pure_read_local_mem(inst, inst_len, ext, s2, s2_mod, w_ld, ea);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) proof fn lemma_m3_post_pre_mem_eq(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    pre_regs: Seq<AbsByte>,
    pre_flags: SymFlags,
    pre_rip: u64,
    post_regs: Seq<AbsByte>,
    post_flags: SymFlags,
    post_rip: u64,
    ovs: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    env: PubEnv,
)
    ensures
        ({
            let rel_pre = spec_instantiate_rel(nodes, regions, pre_regs, pre_flags, pre_rip, ovs, env);
            let rel_post = spec_instantiate_rel(nodes, regions, post_regs, post_flags, post_rip, ovs, env);
            let rel_w_pre = spec_with_pub_ranges(nodes, regions, prs, env, rel_pre);
            let rel_w_post = spec_with_pub_ranges(nodes, regions, prs, env, rel_post);
            rel_w_post.mem == rel_w_pre.mem
                && rel_w_post.mem_readable == rel_w_pre.mem_readable
                && rel_w_post.mem_writable == rel_w_pre.mem_writable
                && rel_w_post.mem_sink == rel_w_pre.mem_sink
                && rel_w_post.mem_dma == rel_w_pre.mem_dma
        }),
{
    let rel_pre = spec_instantiate_rel(nodes, regions, pre_regs, pre_flags, pre_rip, ovs, env);
    let rel_post = spec_instantiate_rel(nodes, regions, post_regs, post_flags, post_rip, ovs, env);
    let rel_w_pre = spec_with_pub_ranges(nodes, regions, prs, env, rel_pre);
    let rel_w_post = spec_with_pub_ranges(nodes, regions, prs, env, rel_post);
    assert(rel_post.mem =~= rel_pre.mem);
    assert(rel_w_post.mem =~= rel_w_pre.mem);
    assert(rel_w_post.mem_readable =~= rel_w_pre.mem_readable);
    assert(rel_w_post.mem_writable =~= rel_w_pre.mem_writable);
    assert(rel_w_post.mem_sink =~= rel_w_pre.mem_sink);
    assert(rel_w_post.mem_dma =~= rel_w_pre.mem_dma);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) proof fn lemma_m3_post_core_same_sym(
    nodes: Seq<SymNode>,
    step_regions: Seq<MemRegionSpec>,
    regions: Seq<MemRegionSpec>,
    regs: Seq<AbsByte>,
    flags: SymFlags,
    rip: u64,
    step_ovs_final: Seq<TrackedMemByte>,
    old_ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    env_step_sync: PubEnv,
    env_ext: PubEnv,
)
    requires
        regs.len() == 128,
        env_step_sync.vars == env_ext.vars,
        env_step_sync.pub_mem == env_ext.pub_mem,
    ensures
        ({
            let rel_step_sync = spec_instantiate_rel(nodes, step_regions, regs, flags, rip, step_ovs_final, env_step_sync);
            let rel_post = spec_instantiate_rel(nodes, regions, regs, flags, rip, old_ovs, env_ext);
            let rel_w_post = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post);
            rel_w_post.regs == rel_step_sync.regs
                && rel_w_post.flags == rel_step_sync.flags
                && rel_w_post.if_flag == rel_step_sync.if_flag
                && rel_w_post.rip == rel_step_sync.rip
                && rel_w_post.rip == rip
                && rel_w_post.irq_handler_rip == None
        }),
{
    let rel_step_sync = spec_instantiate_rel(nodes, step_regions, regs, flags, rip, step_ovs_final, env_step_sync);
    let rel_post = spec_instantiate_rel(nodes, regions, regs, flags, rip, old_ovs, env_ext);
    let rel_w_post = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post);
    assert forall|m: int| 0 <= m < 128 implies #[trigger] rel_step_sync.regs[m] == rel_post.regs[m] by {
        if let AbsByte::PubExpr { node, .. } = regs[m] {
            lemma_eval_node_same_sym(nodes, node as nat, env_step_sync, env_ext);
        }
    };
    assert(rel_step_sync.regs =~= rel_post.regs);
    if let AbsFlag::Sym(n) = flags.cf { lemma_eval_node_same_sym(nodes, n as nat, env_step_sync, env_ext); }
    if let AbsFlag::Sym(n) = flags.pf { lemma_eval_node_same_sym(nodes, n as nat, env_step_sync, env_ext); }
    if let AbsFlag::Sym(n) = flags.af { lemma_eval_node_same_sym(nodes, n as nat, env_step_sync, env_ext); }
    if let AbsFlag::Sym(n) = flags.zf { lemma_eval_node_same_sym(nodes, n as nat, env_step_sync, env_ext); }
    if let AbsFlag::Sym(n) = flags.sf { lemma_eval_node_same_sym(nodes, n as nat, env_step_sync, env_ext); }
    if let AbsFlag::Sym(n) = flags.of { lemma_eval_node_same_sym(nodes, n as nat, env_step_sync, env_ext); }
    if let AbsFlag::Sym(n) = flags.df { lemma_eval_node_same_sym(nodes, n as nat, env_step_sync, env_ext); }
    if let AbsFlag::Sym(n) = flags.if_flag { lemma_eval_node_same_sym(nodes, n as nat, env_step_sync, env_ext); }
    assert(rel_w_post.regs == rel_step_sync.regs);
    assert(rel_w_post.flags == rel_step_sync.flags);
    assert(rel_w_post.if_flag == rel_step_sync.if_flag);
    assert(rel_w_post.rip == rel_step_sync.rip && rel_w_post.rip == rip && rel_w_post.irq_handler_rip == None);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_eval_non_simd_preserves_ymm_len(
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    s: SpecConcreteState,
)
    requires
        match inst {
            X86Inst::Mov { .. } | X86Inst::Movzx { .. } | X86Inst::Movsx { .. }
            | X86Inst::Cmovcc { .. } | X86Inst::AluBin { .. } | X86Inst::BitTest { .. }
            | X86Inst::Mul { .. } | X86Inst::Pop { .. } | X86Inst::Leave => true,
            _ => false,
        },
        s.ymm.len() == 512,
        eval_inst_ext_spec(inst, inst_len, ext, s).is_some(),
    ensures
        eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0.ymm == s.ymm,
{
    reveal(eval_inst_ext_spec);
    reveal(eval_inst_raw_spec);
    match inst {
        X86Inst::Mov { .. } | X86Inst::Movzx { .. } => {
            assert(eval_mov_basic_spec(inst, inst_len, s).unwrap().0.ymm == s.ymm) by {
                reveal(eval_mov_basic_spec);
                reveal(spec_write_loc_concrete);
            };
        }
        X86Inst::Movsx { .. } => {
            assert(eval_sext_lea_spec(inst, inst_len, s).unwrap().0.ymm == s.ymm) by {
                reveal(eval_sext_lea_spec);
                reveal(spec_write_loc_concrete);
            };
        }
        X86Inst::AluBin { .. } => {
            assert(eval_alu_bin_spec(inst, inst_len, ext, s).unwrap().0.ymm == s.ymm) by {
                reveal(eval_alu_bin_spec);
                reveal(spec_write_loc_concrete);
            };
        }
        X86Inst::BitTest { .. } => {
            assert(eval_dshift_bt_spec(inst, inst_len, ext, s).unwrap().0.ymm == s.ymm) by {
                reveal(eval_dshift_bt_spec);
                reveal(spec_write_loc_concrete);
            };
        }
        X86Inst::Mul { .. } => {
            assert(eval_mul_div_spec(inst, inst_len, ext, s).unwrap().0.ymm == s.ymm) by {
                reveal(eval_mul_div_spec);
            };
        }
        X86Inst::Cmovcc { .. } => {
            assert(eval_misc_cond_spec(inst, inst_len, s).unwrap().0.ymm == s.ymm) by {
                reveal(eval_misc_cond_spec);
                reveal(spec_write_loc_concrete);
            };
        }
        X86Inst::Pop { .. } | X86Inst::Leave => {
            assert(eval_stack_branch_spec(inst, inst_len, s).unwrap().0.ymm == s.ymm) by {
                reveal(eval_stack_branch_spec);
                reveal(spec_write_loc_concrete);
            };
        }
        _ => {}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) proof fn lemma_rel_matches_combine_regs_mem(
    rel_target: SpecRelState,
    rel_regs_src: SpecRelState,
    rel_mem_src: SpecRelState,
    rel_step: SpecRelState,
    s_orig: SpecConcreteState,
    s_step: SpecConcreteState,
    s_out: SpecConcreteState,
    param_env: Seq<u8>,
)
    requires
        rel_target.regs == rel_regs_src.regs,
        rel_target.flags == rel_regs_src.flags,
        rel_target.if_flag == rel_regs_src.if_flag,
        rel_target.rip == rel_regs_src.rip,
        rel_target.ymm == rel_regs_src.ymm,
        rel_target.ymm == None,
        rel_target.irq_handler_rip == None,
        rel_target.mem == rel_mem_src.mem,
        rel_target.mem_readable == rel_mem_src.mem_readable,
        rel_target.mem_writable == rel_mem_src.mem_writable,
        rel_target.mem_sink == rel_mem_src.mem_sink,
        rel_target.mem_dma == rel_mem_src.mem_dma,
        rel_subsumes(rel_regs_src, rel_step),
        rel_matches(rel_step, param_env, s_step),
        rel_matches(rel_mem_src, param_env, s_orig),
        s_out.regs == s_step.regs,
        s_out.flags == s_step.flags,
        s_out.if_flag == s_step.if_flag,
        s_out.rip == s_step.rip,
        s_out.irq_handler_rip == s_step.irq_handler_rip,
        s_out.ymm.len() == 512,
        s_out.mem == s_orig.mem,
        s_out.mem_readable == s_orig.mem_readable,
        s_out.mem_writable == s_orig.mem_writable,
        s_out.mem_sink == s_orig.mem_sink,
        s_out.mem_dma == s_orig.mem_dma,
    ensures
        s_out.rip == rel_target.rip,
        rel_matches(rel_target, param_env, s_out),
{
    lemma_rel_subsumes_matches(rel_regs_src, rel_step, param_env, s_step);
    assert forall|i: int| 0 <= i < 128 implies sec_byte_matches(#[trigger] rel_target.regs[i], param_env, s_out.regs[i]) by {
        assert(rel_target.regs[i] == rel_regs_src.regs[i]);
    };
    assert forall|a: u64| #[trigger] rel_target.mem_readable[a] implies (
        s_out.mem_dma[a] == rel_target.mem_dma[a]
        && sec_byte_matches(rel_target.mem[a], param_env, s_out.mem[a])
    ) by {
        assert(rel_mem_src.mem_readable[a]);
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(75)]
proof fn lemma_m3_branch_b_sound(
    nodes: Seq<SymNode>,
    num_vars: int,
    regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    region_invs: Seq<RegionValInv>,
    old_core: SymCoreState,
    old_ovs: Seq<TrackedMemByte>,
    old_prs: Seq<PubMemRange>,
    post_core: SymCoreState,
    step_ovs_final: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    post_cur_var: u16,
    bound_load: Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: InstCertHint,
    w_ld: Width,
    mc_ld: MemAccessCert,
    prac: PubRangeAccessCert,
    r_idx: u8,
    env: PubEnv,
    ext: ExtStepInput,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        (r_idx as int) < regions.len(),
        !regions[r_idx as int].is_dma,
        spec_region_uses_overrides(regions[r_idx as int].kind),
        spec_overrides_wf(old_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_default_compat(regions, old_ovs),
        forall|k: int| 0 <= k < old_ovs.len() && (#[trigger] old_ovs[k]).region_idx == r_idx ==>
            match old_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        spec_pub_ranges_wf(old_prs, regions, nodes.len() as int),
        (prac.pub_range_idx as int) < old_prs.len(),
        old_prs[prac.pub_range_idx as int].region_idx == r_idx,
        mc_ld.region_idx == r_idx,
        (mc_ld.addr_node as int) < nodes.len(),
        spec_m3_pub_load_mem_cert(inst, hint) == Some((w_ld, mc_ld)),
        !spec_inst_writes_mem(inst),
        ({
            let step_regions = spec_m3_step_regions(regions, r_idx);
            let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
            let env_ext = match bound_load {
                None => env,
                Some(flb) => spec_bind_fresh_load_env(nodes, step_regions, step_ovs_orig, flb, env),
            };
            let rel_pre_base = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
            let rel_w_pre = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_pre_base);
            let rel_step_pre = spec_instantiate_rel(nodes, step_regions, old_core.regs@, old_core.flags, old_core.rip, step_ovs_orig, env_ext);
            let ea = spec_eval_node(nodes, mc_ld.addr_node as nat, env_ext);
            let fallthrough = old_core.rip.wrapping_add(inst_len);
            spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                && spec_steps_hold_prefix(nodes, steps, steps.len() as int, env_ext)
                && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_ext)
                && ((post_cur_var > pre_cur_var) ==> (
                    spec_state_var_bounds_ok(nodes, regions, old_core, old_ovs, pre_cur_var)
                    && spec_pub_ranges_var_bounds_ok(nodes, old_prs, pre_cur_var)
                    && env.vars.len() >= (post_cur_var as nat)
                ))
                && (match bound_load {
                    None => post_cur_var == pre_cur_var,
                    Some(flb) => flb.inv_idx.is_none()
                        && flb.var_idx == pre_cur_var
                        && (post_cur_var as int) == (pre_cur_var as int) + 1
                        && (flb.addr_node as int) < nodes.len()
                        && spec_node_var_bound(nodes, flb.addr_node as nat) <= pre_cur_var
                        && spec_bound_load_valid(nodes, step_regions, rdata_base, rdata, steps, step_ovs_orig, region_invs, flb),
                })
                && spec_mem_access_valid(nodes, regions, w_ld, mc_ld, env_ext)
                && (ea as int) + w_ld.spec_bytes() <= (u64::MAX as int) + 1
                && spec_m3_word_in_pub_range(nodes, regions, old_prs[prac.pub_range_idx as int], env_ext, ea, w_ld)
                && rel_matches(rel_w_pre, param_env1, s1)
                && rel_matches(rel_w_pre, param_env2, s2)
                && spec_m3_pub_load_concrete_addr_eq(inst, fallthrough, s1, ea)
                && spec_m3_pub_load_concrete_addr_eq(inst, fallthrough, s2, ea)
                && (spec_step_env_ok(
                    nodes, step_regions, steps, rdata_base, rdata, step_ovs_orig, bound_load, env_ext,
                ) ==> spec_rel_step_post_ok(
                    nodes, step_regions, region_invs, post_core, step_ovs_final,
                    inst, inst_len, env_ext, rel_step_pre, spec_step_inst_ct(inst, inst_len, rel_step_pre),
                ))
        }),
    ensures
        ({
            let step_regions = spec_m3_step_regions(regions, r_idx);
            let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
            let env_ext = match bound_load {
                None => env,
                Some(flb) => spec_bind_fresh_load_env(nodes, step_regions, step_ovs_orig, flb, env),
            };
            let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
            let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
            let rel_post = spec_instantiate_rel(nodes, regions, post_core.regs@, post_core.flags, post_core.rip, old_ovs, env_ext);
            let rel_w_post = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post);
            opt1.is_some()
                && opt2.is_some()
                && opt1.unwrap().1 == opt2.unwrap().1
                && opt1.unwrap().0.rip == post_core.rip
                && opt2.unwrap().0.rip == post_core.rip
                && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                && opt1.unwrap().0.mem == s1.mem
                && opt2.unwrap().0.mem == s2.mem
        }),
{
    let step_regions = spec_m3_step_regions(regions, r_idx);
    let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
    let env_ext = match bound_load {
        None => env,
        Some(flb) => spec_bind_fresh_load_env(nodes, step_regions, step_ovs_orig, flb, env),
    };
    let rel_pre_base = spec_instantiate_rel(nodes, regions, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
    let rel_w_pre = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_pre_base);
    let rel_step_pre = spec_instantiate_rel(nodes, step_regions, old_core.regs@, old_core.flags, old_core.rip, step_ovs_orig, env_ext);
    let s1_mod = spec_m3_branch_b_mod_state(s1, rel_w_pre, rel_step_pre, env_ext);
    let s2_mod = spec_m3_branch_b_mod_state(s2, rel_w_pre, rel_step_pre, env_ext);

    lemma_m3_branch_b_pre_env_ok(
        nodes, num_vars, regions, steps, rdata_base, rdata, region_invs,
        old_core, old_ovs, pre_cur_var, post_cur_var, bound_load, r_idx, env, env_ext,
    );
    lemma_m3_branch_b_pre_matches(
        nodes, regions, rdata_base, rdata, old_core, old_ovs, old_prs,
        r_idx, env_ext, param_env1, param_env2, s1, s2,
    );

    let rel_step = spec_step_inst_ct(inst, inst_len, rel_step_pre).unwrap();
    let env_step_sync = spec_sync_rw_pub_mem(env_ext, rel_step.mem);
    assert(spec_rel_step_post_ok(
        nodes, step_regions, region_invs, post_core, step_ovs_final,
        inst, inst_len, env_ext, rel_step_pre, Some(rel_step),
    ));
    lemma_step_ct_mem_write_frame(inst, inst_len, rel_step_pre);
    lemma_non_write_inst_obs_no_mem_write(inst, inst_len, rel_step_pre);
    assert(rel_step.mem == rel_step_pre.mem);
    lemma_step_ext_single_refinement(inst, inst_len, ext, rel_step_pre, rel_step, param_env1, s1_mod);
    lemma_step_ext_single_refinement(inst, inst_len, ext, rel_step_pre, rel_step, param_env2, s2_mod);
    let (s1m_n, o1m) = eval_inst_ext_spec(inst, inst_len, ext, s1_mod).unwrap();
    let (s2m_n, o2m) = eval_inst_ext_spec(inst, inst_len, ext, s2_mod).unwrap();
    assert(o1m == o2m);

    lemma_m3_branch_b_read_local_mem(
        nodes, regions, rdata_base, rdata, old_core, old_ovs, old_prs,
        inst, inst_len, hint, w_ld, mc_ld, prac, r_idx, env_ext, ext, s1, s2,
    );
    let (s1_n, o1) = eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap();
    let (s2_n, o2) = eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap();
    assert(o1 == o2);
    lemma_eval_non_simd_preserves_ymm_len(inst, inst_len, ext, s1);
    lemma_eval_non_simd_preserves_ymm_len(inst, inst_len, ext, s2);

    let rel_step_sync = spec_instantiate_rel(nodes, step_regions, post_core.regs@, post_core.flags, post_core.rip, step_ovs_final, env_step_sync);
    assert(rel_subsumes(rel_step_sync, rel_step));
    lemma_m3_post_pre_mem_eq(
        nodes, regions, old_core.regs@, old_core.flags, old_core.rip,
        post_core.regs@, post_core.flags, post_core.rip, old_ovs, old_prs, env_ext,
    );
    lemma_m3_post_core_same_sym(
        nodes, step_regions, regions, post_core.regs@, post_core.flags, post_core.rip,
        step_ovs_final, old_ovs, old_prs, env_step_sync, env_ext,
    );
    let rel_post = spec_instantiate_rel(nodes, regions, post_core.regs@, post_core.flags, post_core.rip, old_ovs, env_ext);
    let rel_w_post = spec_with_pub_ranges(nodes, regions, old_prs, env_ext, rel_post);
    lemma_rel_matches_combine_regs_mem(rel_w_post, rel_step_sync, rel_w_pre, rel_step, s1, s1m_n, s1_n, param_env1);
    lemma_rel_matches_combine_regs_mem(rel_w_post, rel_step_sync, rel_w_pre, rel_step, s2, s2m_n, s2_n, param_env2);
}

pub(crate) const MAX_M3_STEP_OVS: usize = crate::symbolic::step::MAX_OVERRIDES;

/// Builds the temporary Branch-B region and stripped-override view promoting `r_idx` to `PubUnknown`.
#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
pub(crate) fn build_m3_pub_src_view_exec(
    regions: &[MemRegionSpec],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    r_idx: u8,
    num_nodes: Ghost<int>,
    step_regions_arr: &mut [MemRegionSpec; MAX_M3_REGIONS],
    step_ovs_arr: &mut [TrackedMemByte; MAX_M3_STEP_OVS],
    step_ov_len: &mut usize,
) -> (ok: bool)
    requires
        spec_regions_wf(regions@, num_nodes@),
        regions@.len() <= MAX_M3_REGIONS,
        (r_idx as usize) < regions@.len(),
        !regions@[r_idx as int].is_dma,
        spec_region_uses_overrides(regions@[r_idx as int].kind),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, num_nodes@),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
    ensures
        final(step_regions_arr)@.len() == MAX_M3_REGIONS,
        final(step_ovs_arr)@.len() == MAX_M3_STEP_OVS,
        ok ==> ({
            let ovs = overrides@.subrange(0, ov_len as int);
            let step_regions = final(step_regions_arr)@.subrange(0, regions@.len() as int);
            *final(step_ov_len) <= MAX_M3_STEP_OVS
            && step_regions == spec_m3_step_regions(regions@, r_idx)
            && final(step_ovs_arr)@.subrange(0, *final(step_ov_len) as int) == spec_m3_strip_secret_ovs(ovs, r_idx)
            && spec_regions_wf(step_regions, num_nodes@)
            && spec_overrides_wf(
                final(step_ovs_arr)@.subrange(0, *final(step_ov_len) as int),
                step_regions.len() as int,
                num_nodes@,
            )
            && spec_overrides_default_compat(
                step_regions,
                final(step_ovs_arr)@.subrange(0, *final(step_ov_len) as int),
            )
            && (forall|k: int| 0 <= k < ovs.len() && (#[trigger] ovs[k]).region_idx == r_idx ==>
                match ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true })
        }),
{
    let n_regs = regions.len();
    let mut ri: usize = 0;
    while ri < n_regs
        invariant
            0 <= ri <= n_regs,
            n_regs == regions@.len(),
            n_regs <= MAX_M3_REGIONS,
            step_regions_arr@.len() == MAX_M3_REGIONS,
            forall|k: int| 0 <= k < ri ==>
                #[trigger] step_regions_arr@[k] == spec_m3_step_regions(regions@, r_idx)[k],
        decreases n_regs - ri,
    {
        let mut reg = regions[ri];
        if ri == (r_idx as usize) {
            reg.default_class = RegionDefault::PubUnknown;
        }
        step_regions_arr[ri] = reg;
        ri += 1;
    }

    if ov_len > MAX_M3_STEP_OVS {
        return false;
    }
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    *step_ov_len = 0;
    let mut oi: usize = 0;
    while oi < ov_len
        invariant
            0 <= oi <= ov_len,
            ov_len <= overrides@.len(),
            ov_len <= MAX_M3_STEP_OVS,
            ovs == overrides@.subrange(0, ov_len as int),
            *step_ov_len <= oi,
            step_ovs_arr@.len() == MAX_M3_STEP_OVS,
            forall|k: int| 0 <= k < oi && (#[trigger] ovs[k]).region_idx == r_idx ==>
                match ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
            step_ovs_arr@.subrange(0, *step_ov_len as int)
                == spec_m3_strip_secret_ovs_rec(ovs.subrange(0, oi as int), ovs, r_idx),
        decreases ov_len - oi,
    {
        let ov = overrides[oi];
        let keep = if ov.region_idx == r_idx {
            if matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_)) {
                return false;
            }
            if matches!(ov.val, AbsByte::Secret) {
                false
            } else {
                match lookup_override_opt_exec(overrides, ov_len, r_idx, ov.off) {
                    Some(AbsByte::Const(_)) | Some(AbsByte::PubExpr { .. }) => true,
                    _ => false,
                }
            }
        } else {
            true
        };
        proof {
            let next_p = ovs.subrange(0, (oi + 1) as int);
            assert(next_p.drop_last() =~= ovs.subrange(0, oi as int));
        }
        if keep {
            step_ovs_arr[*step_ov_len] = ov;
            *step_ov_len += 1;
        }
        oi += 1;
    }
    proof {
        let step_regions = step_regions_arr@.subrange(0, n_regs as int);
        assert(step_regions =~= spec_m3_step_regions(regions@, r_idx));
        assert(ovs.subrange(0, ov_len as int) =~= ovs);
        assert(step_ovs_arr@.subrange(0, *step_ov_len as int) == spec_m3_strip_secret_ovs(ovs, r_idx));
        lemma_strip_secret_ovs_props(
            ovs, ovs, r_idx, regions@.len() as int, num_nodes@, regions@, 0u8, 0int,
        );
        assert forall|r: int| 0 <= r < regions@.len() implies
            spec_region_wf(#[trigger] step_regions[r], num_nodes@)
        by {
            assert(spec_region_wf(regions@[r], num_nodes@));
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn step_m3_branch_b_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    var_bounds: &[u16; MAX_BLOCK_NODES],
    bound_load: &mut Option<FreshLoadBind>,
    used_pub_r_idx: &mut Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
    prac: PubRangeAccessCert,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        num_vars < 65535,
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_regions_wf(regions@, nodes@.len() as int),
        regions@.len() <= MAX_M3_REGIONS,
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
        *old(bound_load) == None,
        !spec_is_ext_nonterm_inst(inst),
        hint.st_promote.is_none(),
        !(matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }) && hint.res_hi_node.is_some()),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && *final(pr_len) <= MAX_PUB_RANGES
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions@, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (*old(cur_var) as int) <= (*final(cur_var) as int)
            && ((*final(cur_var) > *old(cur_var)) ==> (
                (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
                && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
                && spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), old(overrides)@.subrange(0, *old(ov_len) as int), *old(cur_var),
                )
                && spec_pub_ranges_var_bounds_ok(
                    nodes@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), *old(cur_var),
                )
            ))
            && match *final(used_pub_r_idx) {
                Some(r_idx) => (r_idx as int) < regions@.len()
                    && match *final(bound_load) {
                        None => *final(cur_var) == *old(cur_var),
                        Some(flb) => flb.inv_idx.is_none()
                            && flb.var_idx == *old(cur_var)
                            && (*old(cur_var) as int) < 65535
                            && (*final(cur_var) as int) == (*old(cur_var) as int) + 1
                            && (bctx.num_entry_vars as int) <= (flb.var_idx as int)
                            && (flb.var_idx as int) - (bctx.num_entry_vars as int) < bctx.fresh_vars@.len()
                            && bctx.fresh_vars@[(flb.var_idx - bctx.num_entry_vars) as int] == FreshVarDecl::Unconstrained,
                    },
                None => false,
            }
            && (forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext, s1),
                    eval_inst_ext_spec(inst, inst_len, ext, s2),
                    spec_m3_post_env(
                        nodes@, regions@, *old(core),
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env2,
                        s2,
                    )
                ]
                ({
                    let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let old_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
                    let post_prs = final(pub_ranges)@.subrange(0, *final(pr_len) as int);
                    let env_ext = spec_m3_post_env(
                        nodes@, regions@, *old(core), old_ovs,
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    );
                    let env_ld = match *final(used_pub_r_idx) {
                        Some(r_idx) => match *final(bound_load) {
                            None => env,
                            Some(flb) => spec_bind_fresh_load_env(
                                nodes@,
                                spec_m3_step_regions(regions@, r_idx),
                                spec_m3_strip_secret_ovs(old_ovs, r_idx),
                                flb,
                                env,
                            ),
                        },
                        None => env,
                    };
                    (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ld)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_ld)
                        && ((*final(cur_var) > *old(cur_var)) ==> env.vars.len() >= (*final(cur_var) as nat))
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env1,
                            s1,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env2,
                            s2,
                        )
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2))
                    ==> ({
                        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                        let post_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, post_ovs, env_ext,
                        );
                        let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.rip == final(core).rip
                            && opt2.unwrap().0.rip == final(core).rip
                            && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                            && opt1.unwrap().0.mem == s1.mem
                            && opt2.unwrap().0.mem == s2.mem
                    })
                }))
        ),
{
    let ghost old_core = *core;
    let ghost old_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost old_prs = pub_ranges@.subrange(0, *pr_len as int);
    let ghost pre_cur_var = *cur_var;
    let fallthrough = core.rip.wrapping_add(inst_len);

    let Some((w_ld, mc_ld)) = m3_pub_load_mem_cert(inst, hint) else {
        return false;
    };
    if (mc_ld.addr_node as usize) >= nodes.len() {
        return false;
    }
    if !check_pub_load_addr_match_exec(
        nodes, num_vars, steps, &core.regs, inst, fallthrough, w_ld, &mc_ld, hint,
    ) {
        return false;
    }
    if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, w_ld, &mc_ld) {
        return false;
    }
    if !check_pub_range_access_exec(
        nodes, num_vars, regions, rdata_base, rdata, steps, pub_ranges, *pr_len, w_ld, &mc_ld, &prac,
    ) {
        return false;
    }
    let r_idx = mc_ld.region_idx;
    if (r_idx as usize) >= regions.len() || regions[r_idx as usize].is_dma {
        return false;
    }
    if !region_uses_overrides_exec(regions[r_idx as usize].kind) {
        return false;
    }

    let n_regs = regions.len();
    let mut step_regions_arr = [MemRegionSpec {
        kind: RegionKind::BufferRw,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
        base_node: 0,
        len_node: 0,
    }; MAX_M3_REGIONS];
    let n_ovs = *ov_len;
    let mut step_ovs_arr = [TrackedMemByte { region_idx: 0, off: 0, val: AbsByte::Const(0) }; MAX_M3_STEP_OVS];
    let mut step_ov_len: usize = 0;
    if !build_m3_pub_src_view_exec(
        regions, overrides, n_ovs, r_idx, Ghost(nodes@.len() as int),
        &mut step_regions_arr, &mut step_ovs_arr, &mut step_ov_len,
    ) {
        return false;
    }

    if !check_state_var_bounds_exec(nodes, regions, core, overrides, n_ovs, var_bounds, *cur_var) {
        return false;
    }
    proof {
        assert forall|k: int| 0 <= k < (*pr_len as int) implies
            (#[trigger] pub_ranges@[k]).off_node < nodes@.len()
            && pub_ranges@[k].len_node < nodes@.len()
        by {
            assert(pub_ranges@.subrange(0, *pr_len as int)[k] == pub_ranges@[k]);
        };
    }
    if !check_pub_ranges_var_bounds_exec(pub_ranges, *pr_len, var_bounds, *cur_var, Ghost(nodes@)) {
        return false;
    }

    let step_regions = &step_regions_arr[0..n_regs];
    let pre_cur_var_exec = *cur_var;
    proof {
        assert(step_regions@ =~= step_regions_arr@.subrange(0, n_regs as int));
        assert forall|i: int| 0 <= i < bctx.region_invs@.len() implies
            #[trigger] spec_region_inv_basic_wf(bctx.region_invs@[i], step_regions@, nodes@)
        by {
            assert(spec_region_inv_basic_wf(bctx.region_invs@[i], regions@, nodes@));
        };
    }
    if !step_sym_inst(
        nodes, num_vars, step_regions, steps, rdata_base, rdata,
        core, &mut step_ovs_arr, &mut step_ov_len, bctx, cur_var, bound_load, inst, inst_len, hint,
    ) {
        return false;
    }
    if let Some(flb) = *bound_load {
        if flb.inv_idx.is_some()
            || (flb.addr_node as usize) >= nodes.len()
            || var_bounds[flb.addr_node as usize] > pre_cur_var_exec
        {
            return false;
        }
    }
    *used_pub_r_idx = Some(r_idx);
    proof {
        let ghost step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, r_idx);
        let ghost step_ovs_final = step_ovs_arr@.subrange(0, step_ov_len as int);
        let ghost post_ovs = overrides@.subrange(0, *ov_len as int);
        let ghost post_prs = pub_ranges@.subrange(0, *pr_len as int);
        assert(post_ovs =~= old_ovs);
        assert(post_prs =~= old_prs);
        assert forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger
                eval_inst_ext_spec(inst, inst_len, ext, s1),
                eval_inst_ext_spec(inst, inst_len, ext, s2),
                spec_m3_post_env(
                    nodes@, regions@, old_core, old_ovs,
                    pre_cur_var, *cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                    ),
                    param_env1,
                    s1,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes@, regions@, old_prs, env,
                        spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                    ),
                    param_env2,
                    s2,
                )
            ]
            ({
                let env_ld = match *bound_load {
                    None => env,
                    Some(flb) => spec_bind_fresh_load_env(
                        nodes@, spec_m3_step_regions(regions@, r_idx), step_ovs_orig, flb, env,
                    ),
                };
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ld)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_ld)
                    && ((*cur_var > pre_cur_var) ==> env.vars.len() >= (*cur_var as nat))
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env,
                            spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                        ),
                        param_env1,
                        s1,
                    )
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old_prs, env,
                            spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env),
                        ),
                        param_env2,
                        s2,
                    )
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                    && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2)
            })
            implies ({
                let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                let env_ext = spec_m3_post_env(
                    nodes@, regions@, old_core, old_ovs,
                    pre_cur_var, *cur_var, *bound_load, *used_pub_r_idx,
                    inst, inst_len, ext, env,
                );
                let rel_post = spec_instantiate_rel(nodes@, regions@, core.regs@, core.flags, core.rip, post_ovs, env_ext);
                let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                opt1.is_some()
                    && opt2.is_some()
                    && opt1.unwrap().1 == opt2.unwrap().1
                    && opt1.unwrap().0.rip == core.rip
                    && opt2.unwrap().0.rip == core.rip
                    && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                    && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                    && opt1.unwrap().0.mem == s1.mem
                    && opt2.unwrap().0.mem == s2.mem
            })
        by {
            let env_ext = match *bound_load {
                None => env,
                Some(flb) => spec_bind_fresh_load_env(
                    nodes@, spec_m3_step_regions(regions@, r_idx), step_ovs_orig, flb, env,
                ),
            };
            if let Some(flb) = *bound_load {
                lemma_m3_instantiate_rel_var_bound_eq(
                    nodes@, num_vars as int, regions@, old_prs, old_core, old_ovs, pre_cur_var, env, env_ext,
                );
            }
            assert(step_regions@ == spec_m3_step_regions(regions@, r_idx));
            let rel_pre_base = spec_instantiate_rel(nodes@, regions@, old_core.regs@, old_core.flags, old_core.rip, old_ovs, env_ext);
            let rel_w_pre = spec_with_pub_ranges(nodes@, regions@, old_prs, env_ext, rel_pre_base);
            let rel_step_pre = spec_instantiate_rel(nodes@, step_regions@, old_core.regs@, old_core.flags, old_core.rip, step_ovs_orig, env_ext);
            let _ = spec_instantiate_regs(nodes@, old_core.regs@, env_ext);
            assert(spec_mem_access_valid(nodes@, regions@, w_ld, mc_ld, env_ext));
            let pr = pub_ranges@[prac.pub_range_idx as int];
            assert(old_prs[prac.pub_range_idx as int] == pr);
            let ea_ld = spec_eval_node(nodes@, mc_ld.addr_node as nat, env_ext);
            assert(forall|k: int| 0 <= k < w_ld.spec_bytes() ==>
                spec_addr_in_pub_range(nodes@, regions@, pr, env_ext, #[trigger] ((spec_eval_node(nodes@, mc_ld.addr_node as nat, env_ext) + k) as u64)));
            assert(spec_addr_in_pub_range(nodes@, regions@, pr, env_ext, ((ea_ld + 0) as u64)));
            if w_ld.spec_bytes() >= 2 {
                assert(spec_addr_in_pub_range(nodes@, regions@, pr, env_ext, ((ea_ld + 1) as u64)));
            }
            if w_ld.spec_bytes() >= 4 {
                assert(spec_addr_in_pub_range(nodes@, regions@, pr, env_ext, ((ea_ld + 2) as u64)));
                assert(spec_addr_in_pub_range(nodes@, regions@, pr, env_ext, ((ea_ld + 3) as u64)));
            }
            if w_ld.spec_bytes() >= 8 {
                assert(spec_addr_in_pub_range(nodes@, regions@, pr, env_ext, ((ea_ld + 4) as u64)));
                assert(spec_addr_in_pub_range(nodes@, regions@, pr, env_ext, ((ea_ld + 5) as u64)));
                assert(spec_addr_in_pub_range(nodes@, regions@, pr, env_ext, ((ea_ld + 6) as u64)));
                assert(spec_addr_in_pub_range(nodes@, regions@, pr, env_ext, ((ea_ld + 7) as u64)));
            }
            reveal(spec_m3_word_in_pub_range);
            assert(spec_m3_word_in_pub_range(nodes@, regions@, pr, env_ext, ea_ld, w_ld));
            assert(rel_matches(rel_w_pre, param_env1, s1));
            assert(rel_matches(rel_w_pre, param_env2, s2));
            assert(spec_region_uses_overrides(regions@[r_idx as int].kind));
            assert(spec_m3_pub_load_concrete_addr_eq(inst, fallthrough, s1, ea_ld));
            assert(spec_m3_pub_load_concrete_addr_eq(inst, fallthrough, s2, ea_ld));
            assert(spec_step_env_ok(
                nodes@, step_regions@, steps@, rdata_base, rdata@, step_ovs_orig, *bound_load, env_ext,
            ) ==> spec_rel_step_post_ok(
                nodes@, step_regions@, bctx.region_invs@, *core, step_ovs_final,
                inst, inst_len, env_ext, rel_step_pre, spec_step_inst_ct(inst, inst_len, rel_step_pre),
            ));
            lemma_m3_branch_b_sound(
                nodes@, num_vars as int, regions@, steps@, rdata_base, rdata@, bctx.region_invs@,
                old_core, old_ovs, old_prs, *core, step_ovs_final, pre_cur_var, *cur_var,
                *bound_load, inst, inst_len, *hint, w_ld, mc_ld, prac, r_idx,
                env, ext, param_env1, param_env2, s1, s2,
            );
        };
    }
    true
}


/// Checks & symbolically steps one M3 non-terminator instruction across BOTH Branch A
/// (unmodified `step_sym_ext_inst` / `step_sym_inst` with store overlap filtering and `spec_sync_rw_pub_mem`)
/// and Branch B (`pub_range_load == Some(prac)` on a released `PubMemRange` inside a non-public default region).
#[verifier::rlimit(60)]
pub fn step_m3_inst_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    var_bounds: &[u16; MAX_BLOCK_NODES],
    bound_load: &mut Option<FreshLoadBind>,
    used_pub_r_idx: &mut Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
    m3_inst: &M3InstCert<'_>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        num_vars < 65535,
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_regions_wf(regions@, nodes@.len() as int),
        regions@.len() <= MAX_M3_REGIONS,
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
        *old(bound_load) == None,
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && *final(pr_len) <= MAX_PUB_RANGES
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions@, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (*old(cur_var) as int) <= (*final(cur_var) as int)
            && ((*final(cur_var) > *old(cur_var)) ==> (
                (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
                && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
                && spec_state_var_bounds_ok(
                    nodes@, regions@, *old(core), old(overrides)@.subrange(0, *old(ov_len) as int), *old(cur_var),
                )
                && spec_pub_ranges_var_bounds_ok(
                    nodes@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), *old(cur_var),
                )
            ))
            && (if spec_is_ext_nonterm_inst(inst) {
                *final(bound_load) == None
                    && *final(used_pub_r_idx) == None
                    && spec_ext_vars_decl_ok(bctx, *old(cur_var), *final(cur_var))
            } else {
                match *final(used_pub_r_idx) {
                    None => spec_load_bind_step_ok(
                        nodes@, regions@, rdata_base, rdata@, steps@,
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        bctx, *old(cur_var), *final(cur_var), None, *final(bound_load),
                    ),
                    Some(r_idx) => (r_idx as int) < regions@.len()
                        && match *final(bound_load) {
                            None => *final(cur_var) == *old(cur_var),
                            Some(flb) => flb.inv_idx.is_none()
                                && flb.var_idx == *old(cur_var)
                                && (*old(cur_var) as int) < 65535
                                && (*final(cur_var) as int) == (*old(cur_var) as int) + 1
                                && (bctx.num_entry_vars as int) <= (flb.var_idx as int)
                                && (flb.var_idx as int) - (bctx.num_entry_vars as int) < bctx.fresh_vars@.len()
                                && bctx.fresh_vars@[(flb.var_idx - bctx.num_entry_vars) as int] == FreshVarDecl::Unconstrained,
                        },
                }
            })
            && (forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext, s1),
                    eval_inst_ext_spec(inst, inst_len, ext, s2),
                    spec_m3_post_env(
                        nodes@, regions@, *old(core),
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env2,
                        s2,
                    )
                ]
                ({
                    let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let old_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
                    let post_prs = final(pub_ranges)@.subrange(0, *final(pr_len) as int);
                    let env_ext = spec_m3_post_env(
                        nodes@, regions@, *old(core), old_ovs,
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    );
                    let env_ld = if spec_is_ext_nonterm_inst(inst) {
                        env_ext
                    } else {
                        match *final(used_pub_r_idx) {
                            Some(r_idx) => match *final(bound_load) {
                                None => env,
                                Some(flb) => spec_bind_fresh_load_env(
                                    nodes@,
                                    spec_m3_step_regions(regions@, r_idx),
                                    spec_m3_strip_secret_ovs(old_ovs, r_idx),
                                    flb,
                                    env,
                                ),
                            },
                            None => match *final(bound_load) {
                                None => env,
                                Some(flb) => spec_bind_fresh_load_env(nodes@, regions@, old_ovs, flb, env),
                            },
                        }
                    };
                    (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ld)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env_ld)
                        && ((*final(cur_var) > *old(cur_var)) ==> env.vars.len() >= (*final(cur_var) as nat))
                        && ((*final(used_pub_r_idx) == None && !spec_is_ext_nonterm_inst(inst)) ==>
                            spec_fresh_load_env_ok(nodes@, regions@, old_ovs, *final(bound_load), env_ld))
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env1,
                            s1,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env2,
                            s2,
                        )
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s1)
                        && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env, s2))
                    ==> ({
                        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                        let post_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, post_ovs, env_ext,
                        );
                        let rel_w_post = spec_with_pub_ranges(nodes@, regions@, post_prs, env_ext, rel_post);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.rip == final(core).rip
                            && opt2.unwrap().0.rip == final(core).rip
                            && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                            && (if *final(used_pub_r_idx) == None && !spec_is_ext_nonterm_inst(inst) {
                                spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                                && spec_region_invs_hold(nodes@, regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                            } else {
                                opt1.unwrap().0.mem == s1.mem && opt2.unwrap().0.mem == s2.mem
                            })
                            && (forall|r: int, a: u64|
                                #![trigger regions@[r], s1.mem[a]]
                                0 <= r < regions@.len()
                                    && regions@[r].kind == RegionKind::BufferRw
                                    && spec_m3_written_region(inst, *hint) != Some(r as u8)
                                    && spec_region_contains(
                                        spec_region_base(nodes@, regions@[r], env_ext),
                                        spec_region_len(nodes@, regions@[r], env_ext),
                                        a,
                                    )
                                ==> opt1.unwrap().0.mem[a] == s1.mem[a] && opt2.unwrap().0.mem[a] == s2.mem[a])
                    })
                }))
        ),
{
    if hint.st_promote.is_some() {
        return false;
    }
    if matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }) && hint.res_hi_node.is_some() {
        return false;
    }
    if is_ext_nonterm_inst(inst) {
        if m3_inst.pub_range_write.is_some() {
            return false;
        }
        return step_m3_ext_inst_exec(
            nodes, num_vars, regions, steps, rdata_base, rdata,
            core, overrides, ov_len, pub_ranges, pr_len, bctx, cur_var, var_bounds,
            bound_load, used_pub_r_idx, inst, inst_len, hint, m3_inst,
        );
    }
    match m3_inst.pub_range_load {
        None => {
            if m3_inst.pub_range_write.is_none() {
                if let X86Inst::Shift {
                    sh_op,
                    width,
                    has_rex,
                    dst: RegOrMem::Reg(r),
                    count: ShiftCount::Imm(raw_c),
                } = inst
                {
                    let is_lr = matches!(sh_op, ShiftOp::Shl | ShiftOp::Shr);
                    let is_w = matches!(width, Width::W16 | Width::W32 | Width::W64);
                    let masked = raw_c & shift_mask(width);
                    let w_bits = width.byte_len() * 8;
                    if is_lr && is_w && r < 16 && masked > 0 && (masked % 8) == 0 && (masked as usize) < w_bits {
                        let old_w = read_reg_abs_exec(&core.regs, r, width, has_rex, Ghost(nodes@.len() as int));
                        if !check_abs_word_is_pub(old_w, width) {
                            return step_m3_shift_imm_byte_zero_exec(
                                nodes, regions, core, overrides, ov_len, pub_ranges, pr_len,
                                bctx, *cur_var, bound_load, used_pub_r_idx, inst, inst_len, m3_inst,
                            );
                        }
                    }
                }
                if let X86Inst::AluBin {
                    bin_op,
                    width,
                    has_rex,
                    dst: RegOrMem::Reg(r1),
                    src_op,
                } = inst
                {
                    if matches!(bin_op, AluOp::Test | AluOp::And)
                        && r1 < 16
                        && (matches!(src_op, Operand::Reg(r2) if r2 < 16) || matches!(src_op, Operand::Imm(_)))
                    {
                        let aw_dst = read_reg_abs_exec(&core.regs, r1, width, has_rex, Ghost(nodes@.len() as int));
                        let dst_zero = is_const_zero_word_exec(aw_dst, width);
                        let (src_zero, src_pub) = match src_op {
                            Operand::Reg(r2) => {
                                let aw_src = read_reg_abs_exec(&core.regs, r2, width, has_rex, Ghost(nodes@.len() as int));
                                (is_const_zero_word_exec(aw_src, width), check_abs_word_is_pub(aw_src, width))
                            }
                            Operand::Imm(imm) => ((imm & width_mask(width)) == 0, true),
                            Operand::Mem(_) => (false, false),
                        };
                        if (dst_zero || src_zero) && (!check_abs_word_is_pub(aw_dst, width) || !src_pub) {
                            return step_m3_alu_zero_exec(
                                nodes, regions, core, overrides, ov_len, pub_ranges, pr_len,
                                bctx, *cur_var, bound_load, used_pub_r_idx, inst, inst_len, m3_inst,
                            );
                        }
                    }
                }
                if let X86Inst::Mov {
                    width,
                    dst: RegOrMem::Reg(dr),
                    src_op: Operand::Mem(_),
                    ..
                } = inst
                {
                    if matches!(width, Width::W16 | Width::W32 | Width::W64) && dr < 16 {
                        if let Some(mc) = hint.mem_src {
                            if let (Some(c_off), Some(_vn)) = (mc.const_off, mc.load_pub_node) {
                                if c_off <= u32::MAX - 8
                                    && mc.inv_val_cert.is_none()
                                    && mc.sub_range.is_none()
                                    && mc.stride_slot.is_none()
                                    && (mc.region_idx as usize) < regions.len()
                                {
                                    let reg = regions[mc.region_idx as usize];
                                    if !reg.is_dma
                                        && region_uses_overrides_exec(reg.kind)
                                        && matches!(
                                            reg.default_class,
                                            RegionDefault::StridedPubPrefix { .. } | RegionDefault::StridedSecretRanges { .. }
                                        )
                                        && check_region_default_is_pub(reg.default_class, c_off)
                                    {
                                        let wb = width.byte_len();
                                        let all_pub = check_region_default_is_pub(reg.default_class, c_off)
                                            && (wb < 2 || check_region_default_is_pub(reg.default_class, c_off + 1))
                                            && (wb < 4 || (
                                                check_region_default_is_pub(reg.default_class, c_off + 2)
                                                && check_region_default_is_pub(reg.default_class, c_off + 3)
                                            ))
                                            && (wb < 8 || (
                                                check_region_default_is_pub(reg.default_class, c_off + 4)
                                                && check_region_default_is_pub(reg.default_class, c_off + 5)
                                                && check_region_default_is_pub(reg.default_class, c_off + 6)
                                                && check_region_default_is_pub(reg.default_class, c_off + 7)
                                            ));
                                        if !all_pub {
                                            return step_m3_mixed_pub_prefix_load_exec(
                                                nodes, num_vars, regions, steps, rdata_base, rdata,
                                                core, overrides, ov_len, pub_ranges, pr_len, bctx, cur_var, var_bounds,
                                                bound_load, used_pub_r_idx, inst, inst_len, hint, m3_inst,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let ok = step_m3_branch_a_exec(
                nodes, num_vars, regions, steps, rdata_base, rdata,
                core, overrides, ov_len, pub_ranges, pr_len, bctx, cur_var, var_bounds,
                bound_load, used_pub_r_idx, inst, inst_len, hint, m3_inst,
            );
            proof {
                if ok {
                    reveal(spec_m3_nonwritten_regions_preserved);
                }
            }
            ok
        }
        Some(prac) => {
            if m3_inst.pub_range_write.is_some() {
                return false;
            }
            step_m3_branch_b_exec(
                nodes, num_vars, regions, steps, rdata_base, rdata,
                core, overrides, ov_len, pub_ranges, pr_len, bctx, cur_var, var_bounds,
                bound_load, used_pub_r_idx, inst, inst_len, hint, prac,
            )
        }
    }
}

pub open spec fn region_uses_overrides_spec_val(k: RegionKind) -> bool {
    spec_region_uses_overrides(k)
}


// ============================================================================
// 5. Rule B4: Dynamic `PubMemRange` Merge & Override Promotion (`PubRangeOp`)
// ============================================================================

/// Proves `rel_subsumes` between `spec_with_pub_ranges` states whenever any `Secret` byte
/// covered by `post_prs` is already covered by `pre_prs`.
pub(crate) proof fn lemma_with_pub_ranges_subsumes_of_secret_subset(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    ovs: Seq<TrackedMemByte>,
    pre_prs: Seq<PubMemRange>,
    post_prs: Seq<PubMemRange>,
    env: PubEnv,
    rel_base: SpecRelState,
)
    requires
        rel_base.regs.len() == 128,
        match rel_base.ymm { None => true, Some(ry) => ry.len() == 512 },
        rel_base.mem == Map::new(
            spec_all_u64_set(),
            |a: u64| spec_scan_region_byte(nodes, regions, ovs, env, a, 0),
        ),
        forall|a: u64|
            spec_scan_region_byte(nodes, regions, ovs, env, a, 0) == SecByte::Secret
                && #[trigger] spec_addr_in_pub_ranges(nodes, regions, post_prs, env, a)
            ==> spec_addr_in_pub_ranges(nodes, regions, pre_prs, env, a),
    ensures
        rel_subsumes(
            spec_with_pub_ranges(nodes, regions, post_prs, env, rel_base),
            spec_with_pub_ranges(nodes, regions, pre_prs, env, rel_base),
        ),
{
    reveal(spec_addr_in_pub_ranges);
    let rel_pre = spec_with_pub_ranges(nodes, regions, pre_prs, env, rel_base);
    let rel_post = spec_with_pub_ranges(nodes, regions, post_prs, env, rel_base);
    assert(rel_post.regs =~= rel_pre.regs);
    assert(rel_post.flags == rel_pre.flags);
    assert(rel_post.mem_readable =~= rel_pre.mem_readable);
    assert(rel_post.mem_writable =~= rel_pre.mem_writable);
    assert(rel_post.mem_sink =~= rel_pre.mem_sink);
    assert(rel_post.mem_dma =~= rel_pre.mem_dma);
    assert forall|a: u64| #[trigger] rel_pre.mem_readable[a] implies sec_byte_subsumes(rel_post.mem[a], rel_pre.mem[a]) by {
        lemma_all_u64_contains(a);
        if post_prs.len() > 0 && rel_base.mem[a] == SecByte::Secret
            && spec_addr_in_pub_ranges(nodes, regions, post_prs, env, a)
        {
            assert(spec_addr_in_pub_ranges(nodes, regions, pre_prs, env, a));
            assert(pre_prs.len() > 0);
            assert(rel_post.mem[a] == rel_pre.mem[a]);
        }
    };
}

/// Applies one verified `PubRangeOp` (`Merge` or `PromoteOvs`) to `pub_ranges[0..*pr_len]`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) fn apply_one_pub_range_op_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    op: PubRangeOp,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_regions_wf(regions@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
    ensures
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(pr_len) <= MAX_PUB_RANGES
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions@, nodes@.len() as int)
            && (forall|env: PubEnv, a: u64|
                spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_scan_region_byte(nodes@, regions@, overrides@.subrange(0, ov_len as int), env, a, 0)
                        == SecByte::Secret
                    && #[trigger] spec_addr_in_pub_ranges(
                        nodes@,
                        regions@,
                        final(pub_ranges)@.subrange(0, *final(pr_len) as int),
                        env,
                        a,
                    )
                ==> spec_addr_in_pub_ranges(
                    nodes@,
                    regions@,
                    old(pub_ranges)@.subrange(0, *old(pr_len) as int),
                    env,
                    a,
                ))
        ),
{
    let orig_len = *pr_len;
    let ghost orig_prs = old(pub_ranges)@.subrange(0, orig_len as int);
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    match op {
        PubRangeOp::Merge {
            idx_a,
            idx_b,
            new_off_node,
            new_len_node,
            end_a_node,
            end_a_no_ovf_step,
            end_b_node,
            end_b_no_ovf_step,
            new_end_node,
            new_end_no_ovf_step,
            ba_lo_ule_step,
            ab_overlap_ule_step,
            new_hi_ule_step,
        } => {
            let ia = idx_a as usize;
            let ib = idx_b as usize;
            if ia == ib || ia >= orig_len || ib >= orig_len {
                return false;
            }
            let pr_a = pub_ranges[ia];
            let pr_b = pub_ranges[ib];
            if pr_a.region_idx != pr_b.region_idx {
                return false;
            }
            if (new_off_node as usize) >= nodes.len()
                || (new_len_node as usize) >= nodes.len()
                || (end_a_node as usize) >= nodes.len()
                || (end_b_node as usize) >= nodes.len()
                || (new_end_node as usize) >= nodes.len()
            {
                return false;
            }
            if new_off_node != pr_a.off_node {
                return false;
            }
            proof {
                assert(orig_prs[ia as int] == pr_a);
                assert(orig_prs[ib as int] == pr_b);
                assert(spec_pub_range_wf(pr_a, regions@, nodes@.len() as int));
                assert(spec_pub_range_wf(pr_b, regions@, nodes@.len() as int));
            }
            if !check_nodes_ule_exec(nodes, steps, ba_lo_ule_step, pr_a.off_node, pr_b.off_node) {
                return false;
            }
            if !check_no_ovf_add64_exec(
                nodes, num_vars, steps, pr_a.off_node, pr_a.len_node, end_a_node, end_a_no_ovf_step,
            ) {
                return false;
            }
            if !check_nodes_ule_exec(nodes, steps, ab_overlap_ule_step, pr_b.off_node, end_a_node) {
                return false;
            }
            if !check_no_ovf_add64_exec(
                nodes, num_vars, steps, pr_b.off_node, pr_b.len_node, end_b_node, end_b_no_ovf_step,
            ) {
                return false;
            }
            if !check_no_ovf_add64_exec(
                nodes, num_vars, steps, new_off_node, new_len_node, new_end_node, new_end_no_ovf_step,
            ) {
                return false;
            }
            if !check_nodes_ule_exec(nodes, steps, new_hi_ule_step, new_end_node, end_b_node) {
                return false;
            }
                    let new_pr = PubMemRange {
                region_idx: pr_a.region_idx,
                off_node: new_off_node,
                len_node: new_len_node,
            };
            pub_ranges[ia] = new_pr;
            let last = orig_len - 1;
            if ib != last {
                let last_pr = pub_ranges[last];
                pub_ranges[ib] = last_pr;
            }
            *pr_len = last;
            proof {
                let post_prs = pub_ranges@.subrange(0, *pr_len as int);
                assert(spec_pub_range_wf(new_pr, regions@, nodes@.len() as int));
                assert forall|i: int| 0 <= i < post_prs.len() implies
                    spec_pub_range_wf(#[trigger] post_prs[i], regions@, nodes@.len() as int)
                by {
                    if ib != last && i == (ib as int) {
                        if ia == last {
                            assert(post_prs[i] == new_pr);
                        } else {
                            assert(post_prs[i] == orig_prs[last as int]);
                        }
                    } else if i == (ia as int) {
                        assert(post_prs[i] == new_pr);
                    } else {
                        assert(post_prs[i] == orig_prs[i]);
                    }
                };
                assert forall|env: PubEnv, a: u64|
                    spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_scan_region_byte(nodes@, regions@, ovs, env, a, 0) == SecByte::Secret
                        && #[trigger] spec_addr_in_pub_ranges(nodes@, regions@, post_prs, env, a)
                    implies spec_addr_in_pub_ranges(nodes@, regions@, orig_prs, env, a)
                by {
                    reveal(spec_addr_in_pub_ranges);
                    let j = choose|j: int| 0 <= j < post_prs.len()
                        && spec_addr_in_pub_range(nodes@, regions@, #[trigger] post_prs[j], env, a);
                    if (ib != last && j == (ib as int) && ia == last) || (j == (ia as int) && (ib == last || j != (ib as int))) {
                        assert(post_prs[j] == new_pr);
                        let reg = regions@[pr_a.region_idx as int];
                        let base = spec_region_base(nodes@, reg, env);
                        let off_a = spec_eval_node(nodes@, pr_a.off_node as nat, env) as int;
                        let len_a = spec_eval_node(nodes@, pr_a.len_node as nat, env) as int;
                        let off_b = spec_eval_node(nodes@, pr_b.off_node as nat, env) as int;
                        let len_b = spec_eval_node(nodes@, pr_b.len_node as nat, env) as int;
                        let end_a = spec_eval_node(nodes@, end_a_node as nat, env) as int;
                        let end_b = spec_eval_node(nodes@, end_b_node as nat, env) as int;
                        let new_off = spec_eval_node(nodes@, new_off_node as nat, env) as int;
                        let new_len = spec_eval_node(nodes@, new_len_node as nat, env) as int;
                        let new_end = spec_eval_node(nodes@, new_end_node as nat, env) as int;
                        assert(new_off == off_a);
                        assert(end_a == off_a + len_a);
                        assert(end_b == off_b + len_b);
                        assert(new_end == new_off + new_len);
                        assert(off_a <= off_b && off_b <= end_a && new_end <= end_b);
                        let rel_off = (a as int) - (base as int);
                        assert(new_off <= rel_off && rel_off < new_end);
                        if rel_off < end_a {
                            assert(spec_addr_in_pub_range(nodes@, regions@, pr_a, env, a));
                            lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, ia as int);
                        } else {
                            assert(spec_addr_in_pub_range(nodes@, regions@, pr_b, env, a));
                            lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, ib as int);
                        }
                    } else if ib != last && j == (ib as int) {
                        assert(post_prs[j] == orig_prs[last as int]);
                        lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, last as int);
                    } else {
                        assert(post_prs[j] == orig_prs[j]);
                        lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, j);
                    }
                };
            }
            true
        }
        PubRangeOp::PromoteOvs {
            region_idx,
            const_off,
            const_len,
            new_off_node,
            new_len_node,
            const_end_node,
            region_end_bound_step,
        } => {
            if orig_len >= MAX_PUB_RANGES {
                return false;
            }
            let ridx = region_idx as usize;
            if ridx >= regions.len() {
                return false;
            }
            let reg = regions[ridx];
            if !region_uses_overrides_exec(reg.kind) || reg.is_dma {
                return false;
            }
            if const_len == 0
                || const_off > (u32::MAX as u64)
                || const_len > (u32::MAX as u64)
                || const_off > (u32::MAX as u64) - const_len
                || (const_len as usize) > ov_len
            {
                return false;
            }
            let const_end = const_off + const_len;
            if (new_off_node as usize) >= nodes.len()
                || (new_len_node as usize) >= nodes.len()
                || (const_end_node as usize) >= nodes.len()
            {
                return false;
            }
            let off_ok = match nodes[new_off_node as usize] {
                SymNode::Const(c) => c == const_off,
                _ => false,
            };
            let len_ok = match nodes[new_len_node as usize] {
                SymNode::Const(c) => c == const_len,
                _ => false,
            };
            let end_ok = match nodes[const_end_node as usize] {
                SymNode::Const(c) => c == const_end,
                _ => false,
            };
            if !off_ok || !len_ok || !end_ok {
                return false;
            }
            proof {
                assert(spec_region_wf(reg, nodes@.len() as int));
            }
            if !check_nodes_ule_exec(nodes, steps, region_end_bound_step, const_end_node, reg.len_node) {
                return false;
            }
            // Reject if any active override on `region_idx` has `AbsByte::Param(_)`.
            let mut oi: usize = 0;
            while oi < ov_len
                invariant
                    0 <= oi <= ov_len,
                    ov_len <= overrides@.len(),
                    ovs == overrides@.subrange(0, ov_len as int),
                    forall|q: int| 0 <= q < oi && (#[trigger] ovs[q]).region_idx == region_idx
                        ==> (match ovs[q].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
                decreases ov_len - oi,
            {
                let ov = overrides[oi];
                let is_param = match ov.val {
                    AbsByte::Param(_) | AbsByte::CallerXmm(_) => true,
                    _ => false,
                };
                if ov.region_idx == region_idx && is_param {
                    return false;
                }
                oi += 1;
            }
            // Require every byte in `[const_off, const_off + const_len)` to have a non-secret override.
            let mut k: u64 = 0;
            while k < const_len
                invariant
                    0 <= k <= const_len,
                    const_off + const_len <= u32::MAX as u64,
                    ov_len <= overrides@.len(),
                    ovs == overrides@.subrange(0, ov_len as int),
                    forall|off: int| (const_off as int) <= off && off < (const_off as int) + (k as int) ==>
                        (match #[trigger] spec_lookup_override_opt(ovs, region_idx, off) {
                            Some(AbsByte::Const(_)) | Some(AbsByte::PubExpr { .. }) => true,
                            _ => false,
                        }),
                decreases const_len - k,
            {
                let off_u32 = (const_off + k) as u32;
                let got = lookup_override_opt_exec(overrides, ov_len, region_idx, off_u32);
                let byte_pub = match got {
                    Some(AbsByte::Const(_)) | Some(AbsByte::PubExpr { .. }) => true,
                    _ => false,
                };
                if !byte_pub {
                    return false;
                }
                k += 1;
            }
            let new_pr = PubMemRange {
                region_idx,
                off_node: new_off_node,
                len_node: new_len_node,
            };
            pub_ranges[orig_len] = new_pr;
            *pr_len = orig_len + 1;
            proof {
                let post_prs = pub_ranges@.subrange(0, *pr_len as int);
                assert(spec_pub_range_wf(new_pr, regions@, nodes@.len() as int));
                assert forall|i: int| 0 <= i < post_prs.len() implies
                    spec_pub_range_wf(#[trigger] post_prs[i], regions@, nodes@.len() as int)
                by {
                    if i == (orig_len as int) {
                        assert(post_prs[i] == new_pr);
                    } else {
                        assert(post_prs[i] == orig_prs[i]);
                    }
                };
                assert forall|env: PubEnv, a: u64|
                    spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_scan_region_byte(nodes@, regions@, ovs, env, a, 0) == SecByte::Secret
                        && #[trigger] spec_addr_in_pub_ranges(nodes@, regions@, post_prs, env, a)
                    implies spec_addr_in_pub_ranges(nodes@, regions@, orig_prs, env, a)
                by {
                    reveal(spec_addr_in_pub_ranges);
                    let j = choose|j: int| 0 <= j < post_prs.len()
                        && spec_addr_in_pub_range(nodes@, regions@, #[trigger] post_prs[j], env, a);
                    if j < (orig_len as int) {
                        assert(post_prs[j] == orig_prs[j]);
                        lemma_addr_in_pub_range_implies_in_ranges(nodes@, regions@, orig_prs, env, a, j);
                    } else {
                        assert(post_prs[j] == new_pr);
                        lemma_eval_const_node(nodes@, new_off_node as nat, const_off, env);
                        lemma_eval_const_node(nodes@, new_len_node as nat, const_len, env);
                        let base = spec_region_base(nodes@, reg, env);
                        let rel_off = (a as int) - (base as int);
                        assert((const_off as int) <= rel_off && rel_off < (const_off as int) + (const_len as int));
                        let _ = spec_lookup_override_opt(ovs, region_idx, rel_off);
                        assert forall|r: int| 0 <= r < (ridx as int) implies
                            !spec_region_contains(
                                spec_region_base(nodes@, #[trigger] regions@[r], env),
                                spec_region_len(nodes@, regions@[r], env),
                                a,
                            )
                        by {
                            assert(!spec_regions_may_overlap(regions@[r].kind, reg.kind));
                        };
                        lemma_scan_skip_b3(nodes@, regions@, ovs, env, a, 0, ridx as nat);
                        assert(spec_scan_region_byte(nodes@, regions@, ovs, env, a, 0)
                            == spec_region_one_byte(nodes@, reg, region_idx, ovs, env, a));
                        assert(false);
                    }
                };
            }
            true
        }
    }
}

/// Applies a slice of verified `PubRangeOp`s in order to `pub_ranges[0..*pr_len]`.
#[verifier::rlimit(45)]
pub(crate) fn apply_pub_range_ops_exec(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    rdata_base: u64,
    rdata: &[u8],
    steps: &[VerifiedStep],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    ops: &[PubRangeOp],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_regions_wf(regions@, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions@, nodes@.len() as int),
    ensures
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            *final(pr_len) <= MAX_PUB_RANGES
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions@, nodes@.len() as int)
            && (forall|env: PubEnv, a: u64|
                spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_scan_region_byte(nodes@, regions@, overrides@.subrange(0, ov_len as int), env, a, 0)
                        == SecByte::Secret
                    && #[trigger] spec_addr_in_pub_ranges(
                        nodes@,
                        regions@,
                        final(pub_ranges)@.subrange(0, *final(pr_len) as int),
                        env,
                        a,
                    )
                ==> spec_addr_in_pub_ranges(
                    nodes@,
                    regions@,
                    old(pub_ranges)@.subrange(0, *old(pr_len) as int),
                    env,
                    a,
                ))
        ),
{
    let ghost orig_prs = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let mut i: usize = 0;
    while i < ops.len()
        invariant
            0 <= i <= ops@.len(),
            spec_nodes_wf(nodes@, num_vars as int),
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            spec_regions_wf(regions@, nodes@.len() as int),
            ov_len <= overrides@.len(),
            ovs == overrides@.subrange(0, ov_len as int),
            spec_overrides_wf(ovs, regions@.len() as int, nodes@.len() as int),
            pub_ranges@.len() == MAX_PUB_RANGES,
            *pr_len <= MAX_PUB_RANGES,
            spec_pub_ranges_wf(pub_ranges@.subrange(0, *pr_len as int), regions@, nodes@.len() as int),
            forall|env: PubEnv, a: u64|
                spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_scan_region_byte(nodes@, regions@, ovs, env, a, 0) == SecByte::Secret
                    && #[trigger] spec_addr_in_pub_ranges(
                        nodes@,
                        regions@,
                        pub_ranges@.subrange(0, *pr_len as int),
                        env,
                        a,
                    )
                ==> spec_addr_in_pub_ranges(nodes@, regions@, orig_prs, env, a),
        decreases ops@.len() - i,
    {
        if !apply_one_pub_range_op_exec(
            nodes, num_vars, regions, rdata_base, rdata, steps,
            overrides, ov_len, pub_ranges, pr_len, ops[i],
        ) {
            return false;
        }
        i += 1;
    }
    true
}


} // verus!
