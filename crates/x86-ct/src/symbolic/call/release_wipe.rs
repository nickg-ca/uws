//! M3 callee-return `PubMemRange` wipe and exit range transfer checks.

use super::bind::*;
use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::exec::*;
use crate::symbolic::release::*;
use crate::symbolic::step::*;
use crate::symbolic::term::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// 3. M3 Callee-Return PubMemRange Wipe & Exit Transfer (`wipe_callee_writable_pub_ranges_exec`,
//    `apply_m3_exit_range_transfers_exec`)
// ============================================================================

/// Checks that caller `PubMemRange` `pr` is guaranteed disjoint from writable callee region
/// `callee.regions@[cr]` (via region disjointness, `cl == 0`, `pr.len == 0`, or offset bounds).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn pub_range_disjoint_from_callee_region_exec(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    callee: &FuncCert<'_>,
    cr: usize,
    cl_m: u16,
    full_cal_vs: &[u16],
    full_cal_nm: &[u16],
    bind: CalleeRegionBind,
    pr: PubMemRange,
) -> (disjoint: bool)
    requires
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
        cr < callee.regions@.len(),
        callee.func_nodes@.len() <= full_cal_nm@.len(),
        (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
        forall|j: int| 0 <= j < callee.func_nodes@.len() ==>
            (#[trigger] full_cal_nm@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee.func_nodes@[j],
                j,
                caller_nodes@,
                full_cal_vs@.subrange(0, callee.num_exit_vars as int),
                full_cal_nm@.subrange(0, callee.func_nodes@.len() as int),
            ),
        cl_m == full_cal_nm@[callee.regions@[cr as int].len_node as int],
        (cl_m as usize) < caller_nodes@.len(),
        (bind.caller_region_idx as int) < caller_regions@.len(),
        spec_pub_range_wf(pr, caller_regions@, caller_nodes@.len() as int),
        forall|env: PubEnv|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
            ==> spec_callee_bind_geom_ok(
                caller_nodes@,
                caller_regions@,
                callee.func_nodes@,
                full_cal_vs@.subrange(0, callee.num_func_vars as int),
                callee.regions@[cr as int],
                bind,
                env,
            ),
    ensures
        disjoint ==> forall|env: PubEnv, a: u64|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && #[trigger] spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
            ==> !spec_region_contains(
                spec_region_base(
                    callee.func_nodes@,
                    callee.regions@[cr as int],
                    spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                ),
                spec_region_len(
                    callee.func_nodes@,
                    callee.regions@[cr as int],
                    spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                ),
                a,
            ),
{
    let hr = bind.caller_region_idx;
    if hr != pr.region_idx {
        proof {
            let pr_r = pr.region_idx as int;
            assert(spec_region_wf(caller_regions@[pr_r], caller_nodes@.len() as int));
            assert(spec_region_wf(caller_regions@[hr as int], caller_nodes@.len() as int));
            assert(spec_region_uses_overrides(caller_regions@[pr_r].kind));
            assert(!spec_regions_may_overlap(caller_regions@[pr_r].kind, caller_regions@[hr as int].kind));
            assert forall|env: PubEnv, a: u64|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && #[trigger] spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                implies !spec_region_contains(
                    spec_region_base(
                        callee.func_nodes@,
                        callee.regions@[cr as int],
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                    ),
                    spec_region_len(
                        callee.func_nodes@,
                        callee.regions@[cr as int],
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                    ),
                    a,
                )
            by {
                assert(spec_callee_bind_geom_ok(
                    caller_nodes@,
                    caller_regions@,
                    callee.func_nodes@,
                    full_cal_vs@.subrange(0, callee.num_func_vars as int),
                    callee.regions@[cr as int],
                    bind,
                    env,
                ));
                let _ = spec_region_contains(
                    spec_region_base(caller_nodes@, caller_regions@[pr_r], env),
                    spec_region_len(caller_nodes@, caller_regions@[pr_r], env),
                    a,
                );
            };
        }
        return true;
    }

    let c_reg = callee.regions[cr];
    let fn_len = callee.func_nodes.len();
    let ghost vs_exit = full_cal_vs@.subrange(0, callee.num_exit_vars as int);
    let ghost vs_entry = full_cal_vs@.subrange(0, callee.num_func_vars as int);
    let ghost nm_exit = full_cal_nm@.subrange(0, fn_len as int);
    let ghost csub = callee.func_nodes@.subrange(0, callee.entry_func_node_len as int);

    if sym_node_eq(caller_nodes[cl_m as usize], SymNode::Const(0)) {
        proof {
            assert forall|j: int| 0 <= j < (fn_len as int) implies
                (#[trigger] nm_exit[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(callee.func_nodes@[j], j, caller_nodes@, vs_exit, nm_exit)
            by {
                assert(nm_exit[j] == full_cal_nm@[j]);
            };
            assert forall|env: PubEnv, a: u64|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && #[trigger] spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                implies !spec_region_contains(
                    spec_region_base(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                    spec_region_len(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                    a,
                )
            by {
                let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                let env_cal_exit = spec_subst_env(caller_nodes@, vs_exit, env);
                assert(spec_region_wf(c_reg, csub.len() as int));
                lemma_node_embedding_sound(callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env, c_reg.len_node as nat);
                lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
                lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal_exit);
                lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, env_cal, env_cal_exit);
                lemma_eval_const_node(caller_nodes@, cl_m as nat, 0u64, env);
            };
        }
        return true;
    }

    if sym_node_eq(caller_nodes[pr.len_node as usize], SymNode::Const(0)) {
        proof {
            assert forall|env: PubEnv, a: u64|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && #[trigger] spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                implies false
            by {
                lemma_eval_const_node(caller_nodes@, pr.len_node as nat, 0u64, env);
            };
        }
        return true;
    }

    if let (SymNode::Const(pr_off), SymNode::Const(pr_len_v)) = (
        caller_nodes[pr.off_node as usize],
        caller_nodes[pr.len_node as usize],
    ) {
        if let Some(pr_end) = pr_off.checked_add(pr_len_v) {
            if let (Some(c_off), SymNode::Const(const_cl)) = (bind.const_sub_off, caller_nodes[cl_m as usize]) {
                let disjoint_const = const_cl == 0
                    || pr_end <= (c_off as u64)
                    || (const_cl <= pr_off && (c_off as u64) <= pr_off - const_cl);
                if disjoint_const {
                    proof {
                        assert forall|j: int| 0 <= j < (fn_len as int) implies
                            (#[trigger] nm_exit[j] as nat) < caller_nodes@.len()
                            && spec_node_embed_step_ok(callee.func_nodes@[j], j, caller_nodes@, vs_exit, nm_exit)
                        by {
                            assert(nm_exit[j] == full_cal_nm@[j]);
                        };
                        assert forall|env: PubEnv, a: u64|
                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                                && #[trigger] spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                            implies !spec_region_contains(
                                spec_region_base(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                                spec_region_len(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                                a,
                            )
                        by {
                            let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                            let env_cal_exit = spec_subst_env(caller_nodes@, vs_exit, env);
                            assert(spec_region_wf(c_reg, csub.len() as int));
                            lemma_node_embedding_sound(callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env, c_reg.len_node as nat);
                            lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
                            lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal_exit);
                            lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, env_cal, env_cal_exit);
                            lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                            lemma_eval_const_node(caller_nodes@, pr.off_node as nat, pr_off, env);
                            lemma_eval_const_node(caller_nodes@, pr.len_node as nat, pr_len_v, env);
                            assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, callee.regions@[cr as int], bind, env));
                        };
                    }
                    return true;
                }
            } else if bind.const_sub_off.is_none() && bind.sub_off_node.is_some() {
                let mut best_hi: u64 = u64::MAX;
                let mut best_step: Option<usize> = None;
                let mut si: usize = 0;
                while si < caller_steps.len()
                    invariant
                        0 <= si <= caller_steps@.len(),
                        match best_step {
                            None => true,
                            Some(bsi) => bsi < caller_steps@.len()
                                && match caller_steps@[bsi as int].out {
                                    Constraint::Ule { a, b } | Constraint::Eq { a, b } =>
                                        a == bind.sub_end_add_node
                                        && (b as nat) < caller_nodes@.len()
                                        && caller_nodes@[b as int] == SymNode::Const(best_hi),
                                    _ => false,
                                },
                        },
                    decreases caller_steps@.len() - si,
                {
                    match caller_steps[si].out {
                        Constraint::Ule { a, b } | Constraint::Eq { a, b } => {
                            if a == bind.sub_end_add_node && (b as usize) < caller_nodes.len() {
                                if let SymNode::Const(cv) = caller_nodes[b as usize] {
                                    if best_step.is_none() || cv < best_hi {
                                        best_hi = cv;
                                        best_step = Some(si);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    si += 1;
                }
                if let Some(bsi) = best_step {
                    if best_hi <= pr_off {
                        proof {
                            assert forall|env: PubEnv, a: u64|
                                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                    && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                                    && #[trigger] spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                                implies !spec_region_contains(
                                    spec_region_base(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                                    spec_region_len(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                                    a,
                                )
                            by {
                                lemma_eval_const_node(caller_nodes@, pr.off_node as nat, pr_off, env);
                                lemma_eval_const_node(caller_nodes@, pr.len_node as nat, pr_len_v, env);
                                assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, callee.regions@[cr as int], bind, env));
                                assert(spec_eval_constraint(caller_nodes@, caller_steps@[bsi as int].out, env));
                                match caller_steps@[bsi as int].out {
                                    Constraint::Ule { b: bn, .. } | Constraint::Eq { b: bn, .. } => {
                                        lemma_eval_const_node(caller_nodes@, bn as nat, best_hi, env);
                                    }
                                    _ => {}
                                }
                            };
                        }
                        return true;
                    }
                }
            }
        }
    }

    // Rule B6: symbolic `pr.len_node` with `SymNode::Const(pr_off)`.
    if let SymNode::Const(pr_off) = caller_nodes[pr.off_node as usize] {
        // B6a: callee region strictly below `pr_off` (constant `cl_m` or dynamic `best_hi <= pr_off`).
        if let (Some(c_off), SymNode::Const(const_cl)) =
            (bind.const_sub_off, caller_nodes[cl_m as usize])
        {
            let disjoint_b6a = const_cl == 0
                || (const_cl <= pr_off && (c_off as u64) <= pr_off - const_cl);
            if disjoint_b6a {
                proof {
                    assert forall|j: int| 0 <= j < (fn_len as int) implies
                        (#[trigger] nm_exit[j] as nat) < caller_nodes@.len()
                        && spec_node_embed_step_ok(callee.func_nodes@[j], j, caller_nodes@, vs_exit, nm_exit)
                    by {
                        assert(nm_exit[j] == full_cal_nm@[j]);
                    };
                    assert forall|env: PubEnv, a: u64|
                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                            && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                            && #[trigger] spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                        implies !spec_region_contains(
                            spec_region_base(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                            spec_region_len(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                            a,
                        )
                    by {
                        let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                        let env_cal_exit = spec_subst_env(caller_nodes@, vs_exit, env);
                        assert(spec_region_wf(c_reg, csub.len() as int));
                        lemma_node_embedding_sound(callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env, c_reg.len_node as nat);
                        lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
                        lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal_exit);
                        lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, env_cal, env_cal_exit);
                        lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                        lemma_eval_const_node(caller_nodes@, pr.off_node as nat, pr_off, env);
                        assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, callee.regions@[cr as int], bind, env));
                    };
                }
                return true;
            }
        } else if bind.const_sub_off.is_none() && bind.sub_off_node.is_some() {
            let mut best_hi: u64 = u64::MAX;
            let mut best_step: Option<usize> = None;
            let mut si: usize = 0;
            while si < caller_steps.len()
                invariant
                    0 <= si <= caller_steps@.len(),
                    match best_step {
                        None => true,
                        Some(bsi) => bsi < caller_steps@.len()
                            && match caller_steps@[bsi as int].out {
                                Constraint::Ule { a, b } | Constraint::Eq { a, b } =>
                                    a == bind.sub_end_add_node
                                    && (b as nat) < caller_nodes@.len()
                                    && caller_nodes@[b as int] == SymNode::Const(best_hi),
                                _ => false,
                            },
                    },
                decreases caller_steps@.len() - si,
            {
                match caller_steps[si].out {
                    Constraint::Ule { a, b } | Constraint::Eq { a, b } => {
                        if a == bind.sub_end_add_node && (b as usize) < caller_nodes.len() {
                            if let SymNode::Const(cv) = caller_nodes[b as usize] {
                                if best_step.is_none() || cv < best_hi {
                                    best_hi = cv;
                                    best_step = Some(si);
                                }
                            }
                        }
                    }
                    _ => {}
                }
                si += 1;
            }
            if let Some(bsi) = best_step {
                if best_hi <= pr_off {
                    proof {
                        assert forall|env: PubEnv, a: u64|
                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                                && #[trigger] spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                            implies !spec_region_contains(
                                spec_region_base(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                                spec_region_len(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                                a,
                            )
                        by {
                            lemma_eval_const_node(caller_nodes@, pr.off_node as nat, pr_off, env);
                            assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, callee.regions@[cr as int], bind, env));
                            assert(spec_eval_constraint(caller_nodes@, caller_steps@[bsi as int].out, env));
                            match caller_steps@[bsi as int].out {
                                Constraint::Ule { b: bn, .. } | Constraint::Eq { b: bn, .. } => {
                                    lemma_eval_const_node(caller_nodes@, bn as nat, best_hi, env);
                                }
                                _ => {}
                            }
                        };
                    }
                    return true;
                }
            }
        }

        // B6b: `pr` strictly below `c_off` via proven constant `Ule`/`Ult`/`Eq` upper bound on `pr.len_node`.
        if let Some(c_off) = bind.const_sub_off {
            let mut best_len_ub: u64 = u64::MAX;
            let mut best_len_cv: u64 = u64::MAX;
            let mut best_len_step: Option<usize> = None;
            let mut si: usize = 0;
            while si < caller_steps.len()
                invariant
                    0 <= si <= caller_steps@.len(),
                    match best_len_step {
                        None => true,
                        Some(bsi) => bsi < caller_steps@.len()
                            && match caller_steps@[bsi as int].out {
                                Constraint::Ule { a, b } | Constraint::Eq { a, b } =>
                                    a == pr.len_node
                                    && (b as nat) < caller_nodes@.len()
                                    && caller_nodes@[b as int] == SymNode::Const(best_len_ub)
                                    && best_len_cv == best_len_ub,
                                Constraint::Ult { a, b } =>
                                    a == pr.len_node
                                    && (b as nat) < caller_nodes@.len()
                                    && caller_nodes@[b as int] == SymNode::Const(best_len_cv)
                                    && best_len_cv > 0
                                    && best_len_ub == best_len_cv - 1,
                                _ => false,
                            },
                    },
                decreases caller_steps@.len() - si,
            {
                match caller_steps[si].out {
                    Constraint::Ule { a, b } | Constraint::Eq { a, b } => {
                        if a == pr.len_node && (b as usize) < caller_nodes.len() {
                            if let SymNode::Const(cv) = caller_nodes[b as usize] {
                                if best_len_step.is_none() || cv < best_len_ub {
                                    best_len_ub = cv;
                                    best_len_cv = cv;
                                    best_len_step = Some(si);
                                }
                            }
                        }
                    }
                    Constraint::Ult { a, b } => {
                        if a == pr.len_node && (b as usize) < caller_nodes.len() {
                            if let SymNode::Const(cv) = caller_nodes[b as usize] {
                                if cv > 0 {
                                    let ub = cv - 1;
                                    if best_len_step.is_none() || ub < best_len_ub {
                                        best_len_ub = ub;
                                        best_len_cv = cv;
                                        best_len_step = Some(si);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
                si += 1;
            }
            if let Some(bsi) = best_len_step {
                if let Some(pr_hi) = pr_off.checked_add(best_len_ub) {
                    if pr_hi <= (c_off as u64) {
                        proof {
                            assert forall|env: PubEnv, a: u64|
                                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                    && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                                    && #[trigger] spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                                implies !spec_region_contains(
                                    spec_region_base(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                                    spec_region_len(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                                    a,
                                )
                            by {
                                lemma_eval_const_node(caller_nodes@, pr.off_node as nat, pr_off, env);
                                assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, callee.regions@[cr as int], bind, env));
                                assert(spec_eval_constraint(caller_nodes@, caller_steps@[bsi as int].out, env));
                                match caller_steps@[bsi as int].out {
                                    Constraint::Ule { b: bn, .. }
                                    | Constraint::Eq { b: bn, .. }
                                    | Constraint::Ult { b: bn, .. } => {
                                        lemma_eval_const_node(caller_nodes@, bn as nat, best_len_cv, env);
                                    }
                                    _ => {}
                                }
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

pub(crate) open spec fn spec_no_secret_or_param_ov_in_region(
    ovs: Seq<TrackedMemByte>,
    cr: int,
) -> bool {
    forall|oi: int| 0 <= oi < ovs.len() ==>
        (#[trigger] ovs[oi]).region_idx as int != cr
        || match ovs[oi].val {
            AbsByte::Const(_) | AbsByte::PubExpr { .. } => true,
            _ => false,
        }
}

pub(crate) proof fn lemma_lookup_override_no_secret_or_param(
    ovs: Seq<TrackedMemByte>,
    cr: int,
    off: int,
    ab: AbsByte,
)
    requires
        0 <= cr <= 255,
        spec_no_secret_or_param_ov_in_region(ovs, cr),
        spec_lookup_override_opt(ovs, cr as u8, off) == Some(ab),
    ensures
        match ab {
            AbsByte::Const(_) | AbsByte::PubExpr { .. } => true,
            _ => false,
        },
    decreases ovs.len(),
{
    if ovs.len() > 0 {
        let last_i = ovs.len() - 1;
        let last = ovs[last_i];
        if last.region_idx == (cr as u8) && (last.off as int) == off {
            assert(ovs[last_i].region_idx as int == cr);
            assert(ab == last.val);
        } else {
            let prefix = ovs.subrange(0, last_i);
            assert forall|oi: int| 0 <= oi < prefix.len() implies
                (#[trigger] prefix[oi]).region_idx as int != cr
                || match prefix[oi].val {
                    AbsByte::Const(_) | AbsByte::PubExpr { .. } => true,
                    _ => false,
                }
            by {
                assert(prefix[oi] == ovs[oi]);
            };
            lemma_lookup_override_no_secret_or_param(prefix, cr, off, ab);
        }
    }
}

pub(crate) open spec fn spec_addr_in_pub_unknown_exit_region(
    callee_nodes: Seq<SymNode>,
    callee_regions: Seq<MemRegionSpec>,
    exit_ovs: Seq<TrackedMemByte>,
    env_cal: PubEnv,
    a: u64,
) -> bool {
    exists|cr: int|
        0 <= cr < callee_regions.len()
        && (#[trigger] callee_regions[cr]).default_class == RegionDefault::PubUnknown
        && !callee_regions[cr].is_dma
        && spec_region_uses_overrides(callee_regions[cr].kind)
        && spec_region_is_writable(callee_regions[cr].kind)
        && spec_no_secret_or_param_ov_in_region(exit_ovs, cr)
        && spec_region_contains(
            spec_region_base(callee_nodes, callee_regions[cr], env_cal),
            spec_region_len(callee_nodes, callee_regions[cr], env_cal),
            a,
        )
}

fn check_no_secret_or_param_ov_in_region_exec(
    ovs: &[TrackedMemByte],
    cr: usize,
) -> (ok: bool)
    ensures
        ok <==> spec_no_secret_or_param_ov_in_region(ovs@, cr as int),
{
    let mut i: usize = 0;
    while i < ovs.len()
        invariant
            0 <= i <= ovs@.len(),
            forall|oi: int| 0 <= oi < (i as int) ==>
                (#[trigger] ovs@[oi]).region_idx as int != (cr as int)
                || match ovs@[oi].val {
                    AbsByte::Const(_) | AbsByte::PubExpr { .. } => true,
                    _ => false,
                },
        decreases ovs@.len() - i,
    {
        if (ovs[i].region_idx as usize) == cr {
            match ovs[i].val {
                AbsByte::Const(_) | AbsByte::PubExpr { .. } => {}
                _ => return false,
            }
        }
        i += 1;
    }
    true
}

/// **Rule B5b**: Checks whether every byte of callee region `cr` lies inside caller `PubMemRange`
/// `pr` AND is covered by a full-region exit `PubMemRange` (or a non-DMA writable `PubUnknown`
/// region with zero `Secret`/`Param` exit overrides).
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
fn callee_writable_region_covered_by_pr_and_exit_prs_exec(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    callee: &FuncCert<'_>,
    callee_exit_prs: &[PubMemRange],
    cr: usize,
    cl_m: u16,
    full_cal_vs: &[u16],
    full_cal_nm: &[u16],
    bind: CalleeRegionBind,
    pr: PubMemRange,
) -> (covered: bool)
    requires
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_pub_ranges_wf(callee_exit_prs@, callee.regions@, callee.func_nodes@.len() as int),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
        cr < callee.regions@.len(),
        spec_region_is_writable(callee.regions@[cr as int].kind),
        callee.func_nodes@.len() <= full_cal_nm@.len(),
        (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
        forall|j: int| 0 <= j < callee.func_nodes@.len() ==>
            (#[trigger] full_cal_nm@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee.func_nodes@[j],
                j,
                caller_nodes@,
                full_cal_vs@.subrange(0, callee.num_exit_vars as int),
                full_cal_nm@.subrange(0, callee.func_nodes@.len() as int),
            ),
        cl_m == full_cal_nm@[callee.regions@[cr as int].len_node as int],
        (cl_m as usize) < caller_nodes@.len(),
        (bind.caller_region_idx as int) < caller_regions@.len(),
        spec_pub_range_wf(pr, caller_regions@, caller_nodes@.len() as int),
        forall|env: PubEnv|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
            ==> spec_callee_bind_geom_ok(
                caller_nodes@,
                caller_regions@,
                callee.func_nodes@,
                full_cal_vs@.subrange(0, callee.num_func_vars as int),
                callee.regions@[cr as int],
                bind,
                env,
            ),
    ensures
        covered ==> forall|env: PubEnv, exit_cal_env: PubEnv, a: u64|
            #![trigger
                spec_region_contains(
                    spec_region_base(
                        callee.func_nodes@,
                        callee.regions@[cr as int],
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                    ),
                    spec_region_len(
                        callee.func_nodes@,
                        callee.regions@[cr as int],
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                    ),
                    a,
                ),
                spec_env_agrees_func_prefix(
                    callee.num_func_vars as nat,
                    exit_cal_env,
                    spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                )
            ]
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && ({
                    let env_cal = spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env);
                    spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                        && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                })
                && spec_region_contains(
                    spec_region_base(
                        callee.func_nodes@,
                        callee.regions@[cr as int],
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                    ),
                    spec_region_len(
                        callee.func_nodes@,
                        callee.regions@[cr as int],
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                    ),
                    a,
                )
            ==> (
                spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                && (
                    spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a)
                    || spec_addr_in_pub_unknown_exit_region(
                        callee.func_nodes@, callee.regions@, callee.exit_overrides@,
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                        a,
                    )
                )
            ),
{
    let hr = bind.caller_region_idx;
    if hr != pr.region_idx {
        return false;
    }
    let c_reg = callee.regions[cr];
    if c_reg.is_dma || !region_uses_overrides_exec(c_reg.kind) {
        return false;
    }
    let h_reg = caller_regions[hr as usize];
    let fn_len = callee.func_nodes.len();
    let ghost vs_exit = full_cal_vs@.subrange(0, callee.num_exit_vars as int);
    let ghost vs_entry = full_cal_vs@.subrange(0, callee.num_func_vars as int);
    let ghost nm_exit = full_cal_nm@.subrange(0, fn_len as int);
    let ghost csub = callee.func_nodes@.subrange(0, callee.entry_func_node_len as int);

    proof {
        assert(spec_region_wf(callee.regions@[cr as int], callee.entry_func_node_len as int));
        assert(spec_region_wf(caller_regions@[hr as int], caller_nodes@.len() as int));
        assert((c_reg.base_node as int) < callee.entry_func_node_len as int);
        assert((c_reg.len_node as int) < callee.entry_func_node_len as int);
        assert((callee.entry_func_node_len as int) <= callee.func_nodes@.len());
        assert((h_reg.len_node as int) < caller_nodes@.len());
        assert((pr.off_node as int) < caller_nodes@.len());
        assert((pr.len_node as int) < caller_nodes@.len());
    }

    // Check 2: every byte of callee region `cr` is covered by a full-region exit `PubMemRange`.
    let mut exit_ci: Option<usize> = None;
    let mut exit_exact_len = false;
    let mut cpr_len_v: u64 = 0;
    let mut reg_len_v: u64 = 0;
    let mut ci: usize = 0;
    while ci < callee_exit_prs.len() && exit_ci.is_none()
        invariant
            0 <= ci <= callee_exit_prs@.len(),
            cr < callee.regions@.len(),
        spec_region_is_writable(callee.regions@[cr as int].kind),
            c_reg == callee.regions@[cr as int],
            (c_reg.len_node as int) < callee.func_nodes@.len(),
            spec_func_wf(*callee, rdata_base, rdata@),
            spec_pub_ranges_wf(callee_exit_prs@, callee.regions@, callee.func_nodes@.len() as int),
            match exit_ci {
                None => true,
                Some(idx) => idx < callee_exit_prs@.len()
                    && (callee_exit_prs@[idx as int].region_idx as usize) == cr
                    && callee.func_nodes@[callee_exit_prs@[idx as int].off_node as int] == SymNode::Const(0)
                    && (
                        (exit_exact_len && callee_exit_prs@[idx as int].len_node == c_reg.len_node)
                        || (
                            !exit_exact_len
                            && callee.func_nodes@[callee_exit_prs@[idx as int].len_node as int] == SymNode::Const(cpr_len_v)
                            && callee.func_nodes@[c_reg.len_node as int] == SymNode::Const(reg_len_v)
                            && cpr_len_v >= reg_len_v
                        )
                    ),
            },
        decreases callee_exit_prs@.len() - ci,
    {
        let cpr = callee_exit_prs[ci];
        if (cpr.region_idx as usize) == cr
            && sym_node_eq(callee.func_nodes[cpr.off_node as usize], SymNode::Const(0))
        {
            if cpr.len_node == c_reg.len_node {
                exit_exact_len = true;
                exit_ci = Some(ci);
            } else if let (SymNode::Const(cpr_l), SymNode::Const(reg_l)) = (
                callee.func_nodes[cpr.len_node as usize],
                callee.func_nodes[c_reg.len_node as usize],
            ) {
                if cpr_l >= reg_l {
                    exit_exact_len = false;
                    cpr_len_v = cpr_l;
                    reg_len_v = reg_l;
                    exit_ci = Some(ci);
                }
            }
        }
        ci += 1;
    }
    let pub_unknown_exit = exit_ci.is_none()
        && matches!(c_reg.default_class, RegionDefault::PubUnknown)
        && check_no_secret_or_param_ov_in_region_exec(callee.exit_overrides, cr);
    if exit_ci.is_none() && !pub_unknown_exit {
        return false;
    }

    // Check 1: every byte of callee region `cr` lies inside caller `pr`.
    let mut in_pr = false;
    let mut lo_step: Option<usize> = None;
    let mut lo_lb_v: u64 = 0;
    let mut hi_step: Option<usize> = None;
    let mut hi_ub_v: u64 = 0;

    if sym_node_eq(caller_nodes[pr.off_node as usize], SymNode::Const(0))
        && pr.len_node == h_reg.len_node
    {
        in_pr = true;
    } else if let Some(co) = bind.const_sub_off {
        let co64 = co as u64;
        if sym_node_eq(caller_nodes[pr.off_node as usize], SymNode::Const(0))
            && cl_m == pr.len_node
            && co == 0
        {
            in_pr = true;
        } else if let (SymNode::Const(po), SymNode::Const(pl)) = (
            caller_nodes[pr.off_node as usize],
            caller_nodes[pr.len_node as usize],
        ) {
            if let Some(pr_end) = po.checked_add(pl) {
                if po <= co64 {
                    if let SymNode::Const(cl_v) = caller_nodes[cl_m as usize] {
                        if let Some(co_end) = co64.checked_add(cl_v) {
                            if co_end <= pr_end {
                                in_pr = true;
                            }
                        }
                    } else if po == co64 && cl_m == pr.len_node {
                        in_pr = true;
                    } else {
                        let mut si: usize = 0;
                        while si < caller_steps.len() && !in_pr
                            invariant
                                0 <= si <= caller_steps@.len(),
                                po <= co64,
                                pr_end == po + pl,
                                caller_nodes@[pr.off_node as int] == SymNode::Const(po),
                                caller_nodes@[pr.len_node as int] == SymNode::Const(pl),
                                in_pr ==> match hi_step {
                                    Some(hsi) => hsi < caller_steps@.len()
                                        && match caller_steps@[hsi as int].out {
                                            Constraint::Ule { a, b } | Constraint::Ult { a, b } | Constraint::Eq { a, b } =>
                                                a == cl_m && (b as int) < caller_nodes@.len() && (
                                                    (po == co64 && b == pr.len_node)
                                                    || (
                                                        caller_nodes@[b as int] == SymNode::Const(hi_ub_v)
                                                        && (co64 as int) + (hi_ub_v as int) <= (pr_end as int)
                                                    )
                                                ),
                                            _ => false,
                                        },
                                    None => false,
                                },
                            decreases caller_steps@.len() - si,
                        {
                            match caller_steps[si].out {
                                Constraint::Ule { a, b } | Constraint::Ult { a, b } | Constraint::Eq { a, b } => {
                                    if a == cl_m && (b as usize) < caller_nodes.len() {
                                        if po == co64 && b == pr.len_node {
                                            hi_step = Some(si);
                                            in_pr = true;
                                        } else if let SymNode::Const(ub) = caller_nodes[b as usize] {
                                            if let Some(co_end) = co64.checked_add(ub) {
                                                if co_end <= pr_end {
                                                    hi_ub_v = ub;
                                                    hi_step = Some(si);
                                                    in_pr = true;
                                                }
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                            si += 1;
                        }
                    }
                }
            }
        } else if let SymNode::Const(po) = caller_nodes[pr.off_node as usize] {
            if po == co64 {
                if cl_m == pr.len_node {
                    in_pr = true;
                } else {
                    let mut si: usize = 0;
                    while si < caller_steps.len() && !in_pr
                        invariant
                            0 <= si <= caller_steps@.len(),
                            po == co64,
                            in_pr ==> match hi_step {
                                Some(hsi) => hsi < caller_steps@.len()
                                    && match caller_steps@[hsi as int].out {
                                        Constraint::Ule { a, b } | Constraint::Ult { a, b } | Constraint::Eq { a, b } =>
                                            a == cl_m && b == pr.len_node,
                                        _ => false,
                                    },
                                None => false,
                            },
                        decreases caller_steps@.len() - si,
                    {
                        match caller_steps[si].out {
                            Constraint::Ule { a, b } | Constraint::Ult { a, b } | Constraint::Eq { a, b } => {
                                if a == cl_m && b == pr.len_node {
                                    hi_step = Some(si);
                                    in_pr = true;
                                }
                            }
                            _ => {}
                        }
                        si += 1;
                    }
                }
            }
        }
    } else if let Some(dn) = bind.sub_off_node {
        let mut lo_ok = false;
        if sym_node_eq(caller_nodes[pr.off_node as usize], SymNode::Const(0))
            || pr.off_node == dn
        {
            lo_ok = true;
        } else {
            let po_opt = match caller_nodes[pr.off_node as usize] {
                SymNode::Const(po) => Some(po),
                _ => None,
            };
            let mut si: usize = 0;
            while si < caller_steps.len() && !lo_ok
                invariant
                    0 <= si <= caller_steps@.len(),
                    match po_opt {
                        Some(po) => caller_nodes@[pr.off_node as int] == SymNode::Const(po),
                        None => true,
                    },
                    lo_ok ==> match lo_step {
                        Some(lsi) => lsi < caller_steps@.len()
                            && match caller_steps@[lsi as int].out {
                                Constraint::Ule { a, b } | Constraint::Eq { a, b } =>
                                    b == dn && (
                                        a == pr.off_node
                                        || match po_opt {
                                            Some(po) => (a as int) < caller_nodes@.len()
                                                && caller_nodes@[a as int] == SymNode::Const(lo_lb_v)
                                                && lo_lb_v >= po,
                                            None => false,
                                        }
                                    ),
                                _ => false,
                            },
                        None => false,
                    },
                decreases caller_steps@.len() - si,
            {
                match caller_steps[si].out {
                    Constraint::Ule { a, b } | Constraint::Eq { a, b } => {
                        if b == dn {
                            if a == pr.off_node {
                                lo_step = Some(si);
                                lo_ok = true;
                            } else if let Some(po) = po_opt {
                                if (a as usize) < caller_nodes.len() {
                                    if let SymNode::Const(lb) = caller_nodes[a as usize] {
                                        if lb >= po {
                                            lo_lb_v = lb;
                                            lo_step = Some(si);
                                            lo_ok = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
                si += 1;
            }
        }
        if lo_ok {
            let se = bind.sub_end_add_node;
            if sym_node_eq(caller_nodes[pr.off_node as usize], SymNode::Const(0)) {
                if se == pr.len_node {
                    in_pr = true;
                } else {
                    let mut si: usize = 0;
                    while si < caller_steps.len() && !in_pr
                        invariant
                            0 <= si <= caller_steps@.len(),
                            in_pr ==> match hi_step {
                                Some(hsi) => hsi < caller_steps@.len()
                                    && match caller_steps@[hsi as int].out {
                                        Constraint::Ule { a, b } | Constraint::Ult { a, b } | Constraint::Eq { a, b } =>
                                            a == se && b == pr.len_node,
                                        _ => false,
                                    },
                                None => false,
                            },
                        decreases caller_steps@.len() - si,
                    {
                        match caller_steps[si].out {
                            Constraint::Ule { a, b } | Constraint::Ult { a, b } | Constraint::Eq { a, b } => {
                                if a == se && b == pr.len_node {
                                    hi_step = Some(si);
                                    in_pr = true;
                                }
                            }
                            _ => {}
                        }
                        si += 1;
                    }
                }
            } else if let (SymNode::Const(po), SymNode::Const(pl)) = (
                caller_nodes[pr.off_node as usize],
                caller_nodes[pr.len_node as usize],
            ) {
                if let Some(pr_end) = po.checked_add(pl) {
                    let mut si: usize = 0;
                    while si < caller_steps.len() && !in_pr
                        invariant
                            0 <= si <= caller_steps@.len(),
                            pr_end == po + pl,
                            in_pr ==> match hi_step {
                                Some(hsi) => hsi < caller_steps@.len()
                                    && match caller_steps@[hsi as int].out {
                                        Constraint::Ule { a, b } | Constraint::Ult { a, b } | Constraint::Eq { a, b } =>
                                            a == se && (b as int) < caller_nodes@.len()
                                            && caller_nodes@[b as int] == SymNode::Const(hi_ub_v)
                                            && hi_ub_v <= pr_end,
                                        _ => false,
                                    },
                                None => false,
                            },
                        decreases caller_steps@.len() - si,
                    {
                        match caller_steps[si].out {
                            Constraint::Ule { a, b } | Constraint::Ult { a, b } | Constraint::Eq { a, b } => {
                                if a == se && (b as usize) < caller_nodes.len() {
                                    if let SymNode::Const(ub) = caller_nodes[b as usize] {
                                        if ub <= pr_end {
                                            hi_ub_v = ub;
                                            hi_step = Some(si);
                                            in_pr = true;
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                        si += 1;
                    }
                }
            }
        }
    }

    if !in_pr {
        return false;
    }

    proof {
        assert forall|j: int| 0 <= j < (fn_len as int) implies
            (#[trigger] nm_exit[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(callee.func_nodes@[j], j, caller_nodes@, vs_exit, nm_exit)
        by {
            assert(nm_exit[j] == full_cal_nm@[j]);
        };
        assert forall|env: PubEnv, exit_cal_env: PubEnv, a: u64|
            #![trigger
                spec_region_contains(
                    spec_region_base(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                    spec_region_len(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                    a,
                ),
                spec_env_agrees_func_prefix(
                    callee.num_func_vars as nat,
                    exit_cal_env,
                    spec_subst_env(caller_nodes@, vs_entry, env),
                )
            ]
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && ({
                    let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                    spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                        && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                })
                && spec_region_contains(
                    spec_region_base(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                    spec_region_len(callee.func_nodes@, callee.regions@[cr as int], spec_subst_env(caller_nodes@, vs_entry, env)),
                    a,
                )
            implies (
                spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                && (
                    spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a)
                    || spec_addr_in_pub_unknown_exit_region(
                        callee.func_nodes@, callee.regions@, callee.exit_overrides@,
                        spec_subst_env(caller_nodes@, vs_entry, env),
                        a,
                    )
                )
            )
        by {
            let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
            let env_cal_exit = spec_subst_env(caller_nodes@, vs_exit, env);
            assert(spec_callee_bind_geom_ok(
                caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry,
                callee.regions@[cr as int], bind, env,
            ));
            let cb = spec_region_base(callee.func_nodes@, c_reg, env_cal);
            let cl = spec_region_len(callee.func_nodes@, c_reg, env_cal);
            let hb = spec_region_base(caller_nodes@, h_reg, env);
            let hl = spec_region_len(caller_nodes@, h_reg, env);
            assert(cl > 0u64);
            assert((hb as int) <= (cb as int) && (cb as int) + (cl as int) <= (hb as int) + (hl as int));
            assert(spec_region_contains(hb, hl, a));

            assert(spec_region_wf(c_reg, csub.len() as int));
            lemma_node_embedding_sound(callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env, c_reg.len_node as nat);
            lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
            lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal_exit);
            lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, env_cal, env_cal_exit);
            assert(spec_eval_node(caller_nodes@, cl_m as nat, env) == cl);

            if let Some(found_ci) = exit_ci {
                let cpr = callee_exit_prs@[found_ci as int];
                lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.base_node as nat, env_cal);
                lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.base_node as nat, exit_cal_env);
                lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.base_node as nat, exit_cal_env, env_cal);
                lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, exit_cal_env);
                lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, exit_cal_env, env_cal);

                assert(spec_region_base(callee.func_nodes@, c_reg, exit_cal_env) == cb);
                assert(spec_region_len(callee.func_nodes@, c_reg, exit_cal_env) == cl);
                lemma_eval_const_node(callee.func_nodes@, cpr.off_node as nat, 0u64, exit_cal_env);
                if exit_exact_len {
                    assert(spec_eval_node(callee.func_nodes@, cpr.len_node as nat, exit_cal_env) == cl);
                } else {
                    lemma_eval_const_node(callee.func_nodes@, cpr.len_node as nat, cpr_len_v, exit_cal_env);
                    lemma_eval_const_node(callee.func_nodes@, c_reg.len_node as nat, reg_len_v, exit_cal_env);
                    assert(cl == reg_len_v && cpr_len_v >= reg_len_v);
                }
                assert(spec_addr_in_pub_range(callee.func_nodes@, callee.regions@, cpr, exit_cal_env, a));
                lemma_addr_in_pub_range_implies_in_ranges(
                    callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a, found_ci as int,
                );
            } else {
                assert(pub_unknown_exit);
                assert(callee.regions@[cr as int] == c_reg);
                assert(spec_region_is_writable(c_reg.kind));
                assert(spec_region_uses_overrides(c_reg.kind));
                assert(!c_reg.is_dma);
                assert(c_reg.default_class == RegionDefault::PubUnknown);
                assert(spec_no_secret_or_param_ov_in_region(callee.exit_overrides@, cr as int));
                assert(spec_addr_in_pub_unknown_exit_region(
                    callee.func_nodes@, callee.regions@, callee.exit_overrides@, env_cal, a,
                ));
            }

            match caller_nodes@[pr.off_node as int] {
                SymNode::Const(po) => lemma_eval_const_node(caller_nodes@, pr.off_node as nat, po, env),
                _ => {}
            }
            match caller_nodes@[pr.len_node as int] {
                SymNode::Const(pl) => lemma_eval_const_node(caller_nodes@, pr.len_node as nat, pl, env),
                _ => {}
            }
            match caller_nodes@[cl_m as int] {
                SymNode::Const(cv) => lemma_eval_const_node(caller_nodes@, cl_m as nat, cv, env),
                _ => {}
            }
            if let Some(lsi) = lo_step {
                assert(spec_eval_constraint(caller_nodes@, caller_steps@[lsi as int].out, env));
                match caller_steps@[lsi as int].out {
                    Constraint::Ule { a: an, .. } | Constraint::Eq { a: an, .. } => {
                        if an != pr.off_node {
                            lemma_eval_const_node(caller_nodes@, an as nat, lo_lb_v, env);
                        }
                    }
                    _ => {}
                }
            }
            if let Some(hsi) = hi_step {
                assert(spec_eval_constraint(caller_nodes@, caller_steps@[hsi as int].out, env));
                match caller_steps@[hsi as int].out {
                    Constraint::Ule { b: bn, .. } | Constraint::Ult { b: bn, .. } | Constraint::Eq { b: bn, .. } => {
                        if bn != pr.len_node {
                            lemma_eval_const_node(caller_nodes@, bn as nat, hi_ub_v, env);
                        }
                    }
                    _ => {}
                }
            }
            let off_eval = spec_eval_node(caller_nodes@, pr.off_node as nat, env) as int;
            let len_eval = spec_eval_node(caller_nodes@, pr.len_node as nat, env) as int;
            assert(off_eval <= (cb as int) - (hb as int));
            assert((cb as int) - (hb as int) + (cl as int) <= off_eval + len_eval);
            assert(spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a));
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) fn wipe_callee_writable_regions_m3_exec(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    callee: &FuncCert<'_>,
    full_cal_vs: &[u16],
    full_cal_nm: &[u16],
    binds: &[CalleeRegionBind],
    untouched_callee_regions: u64,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
)
    requires
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
        callee.func_nodes@.len() <= full_cal_nm@.len(),
        (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
        forall|j: int| 0 <= j < callee.func_nodes@.len() ==>
            (#[trigger] full_cal_nm@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee.func_nodes@[j],
                j,
                caller_nodes@,
                full_cal_vs@.subrange(0, callee.num_exit_vars as int),
                full_cal_nm@.subrange(0, callee.func_nodes@.len() as int),
            ),
        binds@.len() == callee.regions@.len(),
        forall|cr: int| 0 <= cr < binds@.len() ==> ((#[trigger] binds@[cr]).caller_region_idx as int) < caller_regions@.len(),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), caller_regions@.len() as int, caller_nodes@.len() as int),
        spec_overrides_default_compat(caller_regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        forall|env: PubEnv, cr_b: int|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && 0 <= cr_b < callee.regions@.len()
            ==> spec_callee_bind_geom_ok(
                caller_nodes@,
                caller_regions@,
                callee.func_nodes@,
                full_cal_vs@.subrange(0, callee.num_func_vars as int),
                #[trigger] callee.regions@[cr_b],
                binds@[cr_b],
                env,
            ),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        *final(ov_len) <= final(overrides)@.len(),
        spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), caller_regions@.len() as int, caller_nodes@.len() as int),
        spec_overrides_default_compat(caller_regions@, final(overrides)@.subrange(0, *final(ov_len) as int)),
        forall|qr: u8, qo: int| ({
            let cur_v = #[trigger] spec_lookup_override_opt(final(overrides)@.subrange(0, *final(ov_len) as int), qr, qo);
            cur_v.is_none() || cur_v == spec_lookup_override_opt(old(overrides)@.subrange(0, *old(ov_len) as int), qr, qo)
        }),
        forall|env: PubEnv, k: int, qo: int|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && 0 <= k < callee.regions@.len()
                && spec_region_is_writable((#[trigger] callee.regions@[k]).kind)
                && !spec_mask_has_region(untouched_callee_regions, k)
            ==> ({
                let env_cal = spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env);
                let c_reg = callee.regions@[k];
                let bind = binds@[k];
                let hr = bind.caller_region_idx;
                let cb = spec_region_base(callee.func_nodes@, c_reg, env_cal);
                let cl = spec_region_len(callee.func_nodes@, c_reg, env_cal);
                let hb = spec_region_base(caller_nodes@, caller_regions@[hr as int], env);
                (cl > 0u64
                    && spec_region_uses_overrides(caller_regions@[hr as int].kind)
                    && (cb as int) <= (hb as int) + qo
                    && (hb as int) + qo < (cb as int) + (cl as int))
                ==> (#[trigger] spec_lookup_override_opt(final(overrides)@.subrange(0, *final(ov_len) as int), binds@[k].caller_region_idx, qo)).is_none()
            }),
{
    let ghost post_push_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
    let ghost nn = caller_nodes@.len() as int;
    let fn_len = callee.func_nodes.len();
    let ghost vs_exit = full_cal_vs@.subrange(0, callee.num_exit_vars as int);
    let ghost vs_entry = full_cal_vs@.subrange(0, callee.num_func_vars as int);
    let ghost nm_exit = full_cal_nm@.subrange(0, fn_len as int);
    proof {
        assert(callee.func_nodes@.subrange(0, fn_len as int) =~= callee.func_nodes@);
        assert forall|j: int| 0 <= j < fn_len implies
            (#[trigger] nm_exit[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(callee.func_nodes@[j], j, caller_nodes@, vs_exit, nm_exit)
        by {
            assert(nm_exit[j] == full_cal_nm@[j]);
        };
    }

    let mut cr: usize = 0;
    while cr < callee.regions.len()
        invariant
            0 <= cr <= callee.regions@.len(),
            nn == caller_nodes@.len() as int,
            fn_len == callee.func_nodes@.len(),
            binds@.len() == callee.regions@.len(),
            fn_len <= full_cal_nm@.len(),
            (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
            vs_exit == full_cal_vs@.subrange(0, callee.num_exit_vars as int),
            vs_entry == full_cal_vs@.subrange(0, callee.num_func_vars as int),
            nm_exit == full_cal_nm@.subrange(0, fn_len as int),
            spec_func_wf(*callee, rdata_base, rdata@),
            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
            spec_regions_wf(caller_regions@, nn),
            forall|j: int| 0 <= j < fn_len ==>
                (#[trigger] nm_exit[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(callee.func_nodes@[j], j, caller_nodes@, vs_exit, nm_exit)
                && nm_exit[j] == full_cal_nm@[j],
            forall|k: int| 0 <= k < binds@.len() ==> ((#[trigger] binds@[k]).caller_region_idx as int) < caller_regions@.len(),
            forall|env: PubEnv, cr_b: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && 0 <= cr_b < callee.regions@.len()
                ==> spec_callee_bind_geom_ok(
                    caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, #[trigger] callee.regions@[cr_b], binds@[cr_b], env,
                ),
            overrides@.len() == old(overrides)@.len(),
            *ov_len <= overrides@.len(),
            spec_overrides_wf(overrides@.subrange(0, *ov_len as int), caller_regions@.len() as int, nn),
            spec_overrides_default_compat(caller_regions@, overrides@.subrange(0, *ov_len as int)),
            forall|qr: u8, qo: int| ({
                let cur_v = #[trigger] spec_lookup_override_opt(overrides@.subrange(0, *ov_len as int), qr, qo);
                cur_v.is_none() || cur_v == spec_lookup_override_opt(post_push_ovs, qr, qo)
            }),
            forall|env: PubEnv, k: int, qo: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && 0 <= k < cr
                    && spec_region_is_writable((#[trigger] callee.regions@[k]).kind)
                    && !spec_mask_has_region(untouched_callee_regions, k)
                ==> ({
                    let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                    let c_reg = callee.regions@[k];
                    let bind = binds@[k];
                    let hr = bind.caller_region_idx;
                    let cb = spec_region_base(callee.func_nodes@, c_reg, env_cal);
                    let cl = spec_region_len(callee.func_nodes@, c_reg, env_cal);
                    let hb = spec_region_base(caller_nodes@, caller_regions@[hr as int], env);
                    (cl > 0u64
                        && spec_region_uses_overrides(caller_regions@[hr as int].kind)
                        && (cb as int) <= (hb as int) + qo
                        && (hb as int) + qo < (cb as int) + (cl as int))
                    ==> (#[trigger] spec_lookup_override_opt(overrides@.subrange(0, *ov_len as int), binds@[k].caller_region_idx, qo)).is_none()
                }),
        decreases callee.regions@.len() - cr,
    {
        let c_reg = callee.regions[cr];
        let bind = binds[cr];
        let hr = bind.caller_region_idx;
        if region_is_writable_exec(c_reg.kind)
            && region_uses_overrides_exec(caller_regions[hr as usize].kind)
            && !mask_has_region_exec(untouched_callee_regions, cr)
        {
            proof {
                assert(spec_region_wf(callee.regions@[cr as int], fn_len as int));
                assert(nm_exit[c_reg.len_node as int] == full_cal_nm@[c_reg.len_node as int]);
                assert((full_cal_nm@[c_reg.len_node as int] as nat) < caller_nodes@.len());
            }
            let cl_m = full_cal_nm[c_reg.len_node as usize];
            let ghost pre_wipe = overrides@.subrange(0, *ov_len as int);
            if let (Some(c_off), SymNode::Const(const_cl)) = (bind.const_sub_off, caller_nodes[cl_m as usize]) {
                let lo_u64 = c_off as u64;
                let hi_u64: u64 = if const_cl > ((u32::MAX as u64) + 1u64) - lo_u64 {
                    (u32::MAX as u64) + 1u64
                } else {
                    lo_u64 + const_cl
                };
                wipe_region_subrange_exec(overrides, ov_len, hr, lo_u64, hi_u64, Ghost(caller_regions@), Ghost(nn));
                proof {
                    assert forall|env: PubEnv, k: int, qo: int|
                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                            && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                            && 0 <= k < (cr + 1) as int
                            && spec_region_is_writable((#[trigger] callee.regions@[k]).kind)
                            && !spec_mask_has_region(untouched_callee_regions, k)
                        implies ({
                            let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                            let rk = callee.regions@[k];
                            let bk = binds@[k];
                            let hrk = bk.caller_region_idx;
                            let cb = spec_region_base(callee.func_nodes@, rk, env_cal);
                            let cl = spec_region_len(callee.func_nodes@, rk, env_cal);
                            let hb = spec_region_base(caller_nodes@, caller_regions@[hrk as int], env);
                            (cl > 0u64
                                && spec_region_uses_overrides(caller_regions@[hrk as int].kind)
                                && (cb as int) <= (hb as int) + qo
                                && (hb as int) + qo < (cb as int) + (cl as int))
                            ==> (#[trigger] spec_lookup_override_opt(overrides@.subrange(0, *ov_len as int), binds@[k].caller_region_idx, qo)).is_none()
                        })
                    by {
                        let post_wipe = overrides@.subrange(0, *ov_len as int);
                        let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                        let rk = callee.regions@[k];
                        let bk = binds@[k];
                        let hrk = bk.caller_region_idx;
                        let cb = spec_region_base(callee.func_nodes@, rk, env_cal);
                        let cl = spec_region_len(callee.func_nodes@, rk, env_cal);
                        let hb = spec_region_base(caller_nodes@, caller_regions@[hrk as int], env);
                        if cl > 0u64
                            && spec_region_uses_overrides(caller_regions@[hrk as int].kind)
                            && (cb as int) <= (hb as int) + qo
                            && (hb as int) + qo < (cb as int) + (cl as int)
                        {
                            if qo < 0 || qo > (u32::MAX as int) {
                                if let Some(ab) = spec_lookup_override_opt(post_wipe, hrk, qo) {
                                    lemma_lookup_override_some_in_seq(post_wipe, hrk, qo, ab);
                                }
                            } else if k == (cr as int) {
                                assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, callee.regions@[cr as int], bind, env));
                                let env_cal_exit = spec_subst_env(caller_nodes@, vs_exit, env);
                                let csub = callee.func_nodes@.subrange(0, callee.entry_func_node_len as int);
                                assert(spec_region_wf(c_reg, csub.len() as int));
                                lemma_node_embedding_sound(callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env, c_reg.len_node as nat);
                                lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
                                lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal_exit);
                                lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, env_cal, env_cal_exit);
                                lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                                assert(cl == const_cl);
                                assert((cb as int) == (hb as int) + (c_off as int));
                                assert((lo_u64 as int) <= qo && qo < (hi_u64 as int));
                            } else {
                                assert(spec_lookup_override_opt(pre_wipe, hrk, qo).is_none());
                            }
                        }
                    };
                }
            } else {
                let mut best_hi: u64 = (u32::MAX as u64) + 1u64;
                let mut best_step: Option<usize> = None;
                if bind.const_sub_off.is_none() && bind.sub_off_node.is_some() {
                    let mut si: usize = 0;
                    while si < caller_steps.len()
                        invariant
                            0 <= si <= caller_steps@.len(),
                            best_hi <= (u32::MAX as u64) + 1u64,
                            match best_step {
                                None => best_hi == (u32::MAX as u64) + 1u64,
                                Some(bsi) => bsi < caller_steps@.len()
                                    && match caller_steps@[bsi as int].out {
                                        Constraint::Ule { a, b } | Constraint::Eq { a, b } =>
                                            a == bind.sub_end_add_node
                                            && (b as nat) < caller_nodes@.len()
                                            && caller_nodes@[b as int] == SymNode::Const(best_hi),
                                        _ => false,
                                    },
                            },
                        decreases caller_steps@.len() - si,
                    {
                        match caller_steps[si].out {
                            Constraint::Ule { a, b } | Constraint::Eq { a, b } => {
                                if a == bind.sub_end_add_node && (b as usize) < caller_nodes.len() {
                                    if let SymNode::Const(cv) = caller_nodes[b as usize] {
                                        if cv < best_hi {
                                            best_hi = cv;
                                            best_step = Some(si);
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                        si += 1;
                    }
                }
                wipe_region_subrange_exec(overrides, ov_len, hr, 0, best_hi, Ghost(caller_regions@), Ghost(nn));
                proof {
                    assert forall|env: PubEnv, k: int, qo: int|
                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                            && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                            && 0 <= k < (cr + 1) as int
                            && spec_region_is_writable((#[trigger] callee.regions@[k]).kind)
                            && !spec_mask_has_region(untouched_callee_regions, k)
                        implies ({
                            let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                            let rk = callee.regions@[k];
                            let bk = binds@[k];
                            let hrk = bk.caller_region_idx;
                            let cb = spec_region_base(callee.func_nodes@, rk, env_cal);
                            let cl = spec_region_len(callee.func_nodes@, rk, env_cal);
                            let hb = spec_region_base(caller_nodes@, caller_regions@[hrk as int], env);
                            (cl > 0u64
                                && spec_region_uses_overrides(caller_regions@[hrk as int].kind)
                                && (cb as int) <= (hb as int) + qo
                                && (hb as int) + qo < (cb as int) + (cl as int))
                            ==> (#[trigger] spec_lookup_override_opt(overrides@.subrange(0, *ov_len as int), binds@[k].caller_region_idx, qo)).is_none()
                        })
                    by {
                        let post_wipe = overrides@.subrange(0, *ov_len as int);
                        let bk = binds@[k];
                        let hrk = bk.caller_region_idx;
                        if qo < 0 || qo > (u32::MAX as int) {
                            if let Some(ab) = spec_lookup_override_opt(post_wipe, hrk, qo) {
                                lemma_lookup_override_some_in_seq(post_wipe, hrk, qo, ab);
                            }
                        } else if k < (cr as int) {
                            let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                            let rk = callee.regions@[k];
                            let cb = spec_region_base(callee.func_nodes@, rk, env_cal);
                            let cl = spec_region_len(callee.func_nodes@, rk, env_cal);
                            let hb = spec_region_base(caller_nodes@, caller_regions@[hrk as int], env);
                            if cl > 0u64
                                && spec_region_uses_overrides(caller_regions@[hrk as int].kind)
                                && (cb as int) <= (hb as int) + qo
                                && (hb as int) + qo < (cb as int) + (cl as int)
                            {
                                assert(spec_lookup_override_opt(pre_wipe, hrk, qo).is_none());
                            }
                        } else if let Some(bsi) = best_step {
                            let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                            let cb = spec_region_base(callee.func_nodes@, c_reg, env_cal);
                            let cl = spec_region_len(callee.func_nodes@, c_reg, env_cal);
                            let hb = spec_region_base(caller_nodes@, caller_regions@[hr as int], env);
                            if cl > 0u64
                                && spec_region_uses_overrides(caller_regions@[hr as int].kind)
                                && (cb as int) <= (hb as int) + qo
                                && (hb as int) + qo < (cb as int) + (cl as int)
                            {
                                assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, callee.regions@[cr as int], bind, env));
                                assert(spec_eval_constraint(caller_nodes@, caller_steps@[bsi as int].out, env));
                                match caller_steps@[bsi as int].out {
                                    Constraint::Ule { b: bn, .. } | Constraint::Eq { b: bn, .. } => {
                                        lemma_eval_const_node(caller_nodes@, bn as nat, best_hi, env);
                                    }
                                    _ => {}
                                }
                                assert(qo < (best_hi as int));
                            }
                        }
                    };
                }
            }
        }
        cr += 1;
    }
}

/// Filters active caller `PubMemRange`s after wiping callee-writable regions on call return,
/// preserving every range proven disjoint from all writable callee regions or wholly covered
/// (via Rule B5b) by the caller range and the callee's own exit `PubMemRange`s.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(crate) fn wipe_callee_writable_pub_ranges_exec(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    callee: &FuncCert<'_>,
    callee_exit_prs: &[PubMemRange],
    full_cal_vs: &[u16],
    full_cal_nm: &[u16],
    binds: &[CalleeRegionBind],
    untouched_callee_regions: u64,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
) -> (out: ([PubMemRange; MAX_PUB_RANGES], usize))
    requires
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_untouched_mask_wf(untouched_callee_regions, callee.regions@),
        spec_pub_ranges_wf(callee_exit_prs@, callee.regions@, callee.func_nodes@.len() as int),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
        callee.func_nodes@.len() <= full_cal_nm@.len(),
        (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
        forall|j: int| 0 <= j < callee.func_nodes@.len() ==>
            (#[trigger] full_cal_nm@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee.func_nodes@[j],
                j,
                caller_nodes@,
                full_cal_vs@.subrange(0, callee.num_exit_vars as int),
                full_cal_nm@.subrange(0, callee.func_nodes@.len() as int),
            ),
        binds@.len() == callee.regions@.len(),
        forall|cr: int| 0 <= cr < binds@.len() ==> ((#[trigger] binds@[cr]).caller_region_idx as int) < caller_regions@.len(),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), caller_regions@, caller_nodes@.len() as int),
        forall|env: PubEnv, cr_b: int|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && 0 <= cr_b < callee.regions@.len()
            ==> spec_callee_bind_geom_ok(
                caller_nodes@,
                caller_regions@,
                callee.func_nodes@,
                full_cal_vs@.subrange(0, callee.num_func_vars as int),
                #[trigger] callee.regions@[cr_b],
                binds@[cr_b],
                env,
            ),
    ensures
        out.1 <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(out.0@.subrange(0, out.1 as int), caller_regions@, caller_nodes@.len() as int),
        forall|j: int| 0 <= j < (out.1 as int) ==>
            spec_pub_range_in_seq(#[trigger] out.0@[j], pub_ranges@.subrange(0, pr_len as int)),
        forall|env: PubEnv, exit_cal_env: PubEnv, a: u64|
            #![trigger
                spec_addr_in_pub_ranges(
                    caller_nodes@, caller_regions@, out.0@.subrange(0, out.1 as int), env, a,
                ),
                spec_env_agrees_func_prefix(
                    callee.num_func_vars as nat,
                    exit_cal_env,
                    spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                )
            ]
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && ({
                    let env_cal = spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env);
                    spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                        && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                })
                && spec_addr_in_pub_ranges(
                    caller_nodes@, caller_regions@, out.0@.subrange(0, out.1 as int), env, a,
                )
            ==> (
                (
                    !spec_region_addr_writable(
                        callee.func_nodes@,
                        callee.regions@,
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                        a,
                    )
                    || spec_addr_in_region_mask(
                        callee.func_nodes@,
                        callee.regions@,
                        untouched_callee_regions,
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                        a,
                    )
                    || spec_addr_in_pub_ranges(
                        callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a,
                    )
                    || spec_addr_in_pub_unknown_exit_region(
                        callee.func_nodes@, callee.regions@, callee.exit_overrides@,
                        spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env),
                        a,
                    )
                )
                && spec_addr_in_pub_ranges(
                    caller_nodes@, caller_regions@, pub_ranges@.subrange(0, pr_len as int), env, a,
                )
            ),
{
    let dummy_pr = PubMemRange { region_idx: 0, off_node: 0, len_node: 0 };
    let mut out_prs: [PubMemRange; MAX_PUB_RANGES] = [dummy_pr; MAX_PUB_RANGES];
    let mut out_len: usize = 0;
    let ghost vs_entry = full_cal_vs@.subrange(0, callee.num_func_vars as int);
    let ghost src_prs = pub_ranges@.subrange(0, pr_len as int);
    let ghost fn_len = callee.func_nodes@.len();

    let mut pi: usize = 0;
    while pi < pr_len
        invariant
            0 <= pi <= pr_len,
            pr_len <= MAX_PUB_RANGES,
            out_len <= pi,
            out_prs@.len() == MAX_PUB_RANGES,
            src_prs == pub_ranges@.subrange(0, pr_len as int),
            vs_entry == full_cal_vs@.subrange(0, callee.num_func_vars as int),
            spec_func_wf(*callee, rdata_base, rdata@),
            spec_pub_ranges_wf(callee_exit_prs@, callee.regions@, callee.func_nodes@.len() as int),
            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
            spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
            callee.func_nodes@.len() <= full_cal_nm@.len(),
            (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
            forall|j: int| 0 <= j < callee.func_nodes@.len() ==>
                (#[trigger] full_cal_nm@[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(
                    callee.func_nodes@[j],
                    j,
                    caller_nodes@,
                    full_cal_vs@.subrange(0, callee.num_exit_vars as int),
                    full_cal_nm@.subrange(0, callee.func_nodes@.len() as int),
                ),
            binds@.len() == callee.regions@.len(),
            forall|cr: int| 0 <= cr < binds@.len() ==> ((#[trigger] binds@[cr]).caller_region_idx as int) < caller_regions@.len(),
            spec_pub_ranges_wf(src_prs, caller_regions@, caller_nodes@.len() as int),
            forall|env: PubEnv, cr_b: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && 0 <= cr_b < callee.regions@.len()
                ==> spec_callee_bind_geom_ok(
                    caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry,
                    #[trigger] callee.regions@[cr_b], binds@[cr_b], env,
                ),
            spec_pub_ranges_wf(out_prs@.subrange(0, out_len as int), caller_regions@, caller_nodes@.len() as int),
            forall|j: int| 0 <= j < (out_len as int) ==>
                spec_pub_range_in_seq(#[trigger] out_prs@[j], pub_ranges@.subrange(0, pi as int)),
            forall|j: int, env: PubEnv, exit_cal_env: PubEnv, a: u64|
                #![trigger
                    spec_addr_in_pub_range(caller_nodes@, caller_regions@, out_prs@[j], env, a),
                    spec_env_agrees_func_prefix(
                        callee.num_func_vars as nat,
                        exit_cal_env,
                        spec_subst_env(caller_nodes@, vs_entry, env),
                    )
                ]
                0 <= j < (out_len as int)
                    && spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && ({
                        let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                        spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                            && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                            && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                    })
                    && spec_addr_in_pub_range(caller_nodes@, caller_regions@, out_prs@[j], env, a)
                ==> (
                    !spec_region_addr_writable(
                        callee.func_nodes@, callee.regions@, spec_subst_env(caller_nodes@, vs_entry, env), a,
                    )
                    || spec_addr_in_region_mask(
                        callee.func_nodes@, callee.regions@, untouched_callee_regions,
                        spec_subst_env(caller_nodes@, vs_entry, env), a,
                    )
                    || spec_addr_in_pub_ranges(
                        callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a,
                    )
                    || spec_addr_in_pub_unknown_exit_region(
                        callee.func_nodes@, callee.regions@, callee.exit_overrides@,
                        spec_subst_env(caller_nodes@, vs_entry, env),
                        a,
                    )
                ),
        decreases pr_len - pi,
    {
        let pr = pub_ranges[pi];
        proof {
            assert(src_prs[pi as int] == pr);
            assert(spec_pub_range_wf(pr, caller_regions@, caller_nodes@.len() as int));
        }
        let mut keep = true;
        let mut cr: usize = 0;
        while cr < callee.regions.len()
            invariant
                0 <= cr <= callee.regions@.len(),
                vs_entry == full_cal_vs@.subrange(0, callee.num_func_vars as int),
                spec_func_wf(*callee, rdata_base, rdata@),
                spec_pub_ranges_wf(callee_exit_prs@, callee.regions@, callee.func_nodes@.len() as int),
                spec_nodes_wf(caller_nodes@, caller_num_vars as int),
                spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
                callee.func_nodes@.len() <= full_cal_nm@.len(),
                (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
                forall|j: int| 0 <= j < callee.func_nodes@.len() ==>
                    (#[trigger] full_cal_nm@[j] as nat) < caller_nodes@.len()
                    && spec_node_embed_step_ok(
                        callee.func_nodes@[j],
                        j,
                        caller_nodes@,
                        full_cal_vs@.subrange(0, callee.num_exit_vars as int),
                        full_cal_nm@.subrange(0, callee.func_nodes@.len() as int),
                    ),
                binds@.len() == callee.regions@.len(),
                forall|cr_i: int| 0 <= cr_i < binds@.len() ==> ((#[trigger] binds@[cr_i]).caller_region_idx as int) < caller_regions@.len(),
                spec_pub_range_wf(pr, caller_regions@, caller_nodes@.len() as int),
                forall|env: PubEnv, cr_b: int|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                        && 0 <= cr_b < callee.regions@.len()
                    ==> spec_callee_bind_geom_ok(
                        caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry,
                        #[trigger] callee.regions@[cr_b], binds@[cr_b], env,
                    ),
                keep ==> forall|cw: int, env: PubEnv, exit_cal_env: PubEnv, a: u64|
                    #![trigger
                        callee.regions@[cw],
                        spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a),
                        spec_env_agrees_func_prefix(
                            callee.num_func_vars as nat,
                            exit_cal_env,
                            spec_subst_env(caller_nodes@, vs_entry, env),
                        )
                    ]
                    0 <= cw < (cr as int)
                        && spec_region_is_writable(callee.regions@[cw].kind)
                        && spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                        && ({
                            let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                            spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                                && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                                && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                        })
                        && spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                        && spec_region_contains(
                            spec_region_base(callee.func_nodes@, callee.regions@[cw], spec_subst_env(caller_nodes@, vs_entry, env)),
                            spec_region_len(callee.func_nodes@, callee.regions@[cw], spec_subst_env(caller_nodes@, vs_entry, env)),
                            a,
                        )
                    ==> (
                        spec_mask_has_region(untouched_callee_regions, cw)
                        || spec_addr_in_pub_ranges(
                            callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a,
                        )
                        || spec_addr_in_pub_unknown_exit_region(
                            callee.func_nodes@, callee.regions@, callee.exit_overrides@,
                            spec_subst_env(caller_nodes@, vs_entry, env),
                            a,
                        )
                    ),
            decreases callee.regions@.len() - cr,
        {
            let c_reg = callee.regions[cr];
            let bind = binds[cr];
            if region_is_writable_exec(c_reg.kind) && !mask_has_region_exec(untouched_callee_regions, cr) {
                proof {
                    assert(spec_region_wf(callee.regions@[cr as int], callee.entry_func_node_len as int));
                    assert(callee.regions@[cr as int] == c_reg);
                    assert(binds@[cr as int] == bind);
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                            && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                        implies spec_callee_bind_geom_ok(
                            caller_nodes@,
                            caller_regions@,
                            callee.func_nodes@,
                            full_cal_vs@.subrange(0, callee.num_func_vars as int),
                            callee.regions@[cr as int],
                            bind,
                            env,
                        )
                    by {
                        assert(spec_callee_bind_geom_ok(
                            caller_nodes@,
                            caller_regions@,
                            callee.func_nodes@,
                            vs_entry,
                            callee.regions@[cr as int],
                            binds@[cr as int],
                            env,
                        ));
                    };
                }
                let cl_m = full_cal_nm[c_reg.len_node as usize];
                if !pub_range_disjoint_from_callee_region_exec(
                    caller_nodes, caller_num_vars, caller_regions, caller_steps,
                    rdata_base, rdata, callee, cr, cl_m, full_cal_vs, full_cal_nm, bind, pr,
                ) && !callee_writable_region_covered_by_pr_and_exit_prs_exec(
                    caller_nodes, caller_num_vars, caller_regions, caller_steps,
                    rdata_base, rdata, callee, callee_exit_prs, cr, cl_m, full_cal_vs, full_cal_nm, bind, pr,
                ) {
                    keep = false;
                }
            }
            proof {
                if keep {
                    assert forall|cw: int, env: PubEnv, exit_cal_env: PubEnv, a: u64|
                        #![trigger
                            callee.regions@[cw],
                            spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a),
                            spec_env_agrees_func_prefix(
                                callee.num_func_vars as nat,
                                exit_cal_env,
                                spec_subst_env(caller_nodes@, vs_entry, env),
                            )
                        ]
                        0 <= cw < ((cr + 1) as int)
                            && spec_region_is_writable(callee.regions@[cw].kind)
                            && spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                            && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                            && ({
                                let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                                spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                                    && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                                    && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                            })
                            && spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a)
                            && spec_region_contains(
                                spec_region_base(callee.func_nodes@, callee.regions@[cw], spec_subst_env(caller_nodes@, vs_entry, env)),
                                spec_region_len(callee.func_nodes@, callee.regions@[cw], spec_subst_env(caller_nodes@, vs_entry, env)),
                                a,
                            )
                        implies (
                            spec_mask_has_region(untouched_callee_regions, cw)
                            || spec_addr_in_pub_ranges(
                                callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a,
                            )
                            || spec_addr_in_pub_unknown_exit_region(
                                callee.func_nodes@, callee.regions@, callee.exit_overrides@,
                                spec_subst_env(caller_nodes@, vs_entry, env),
                                a,
                            )
                        )
                    by {
                        let _ = callee.regions@[cw];
                        let _ = spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a);
                        let _ = spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, spec_subst_env(caller_nodes@, vs_entry, env));
                        if cw == (cr as int) {
                            assert(callee.regions@[cr as int] == c_reg);
                            assert(spec_region_is_writable(c_reg.kind));
                        }
                    };
                }
            }
            cr += 1;
        }
        if keep {
            let ghost prev_prs = out_prs@;
            let ghost prev_sub = out_prs@.subrange(0, out_len as int);
            let ghost old_out_len = out_len;
            out_prs[out_len] = pr;
            out_len += 1;
            proof {
                let new_sub = out_prs@.subrange(0, out_len as int);
                assert forall|j: int| 0 <= j < (out_len as int) implies
                    spec_pub_range_wf(#[trigger] new_sub[j], caller_regions@, caller_nodes@.len() as int)
                by {
                    if j < (old_out_len as int) {
                        assert(new_sub[j] == prev_sub[j]);
                    } else {
                        assert(new_sub[j] == pr);
                    }
                };
                assert forall|j: int| 0 <= j < (out_len as int) implies
                    spec_pub_range_in_seq(#[trigger] out_prs@[j], pub_ranges@.subrange(0, (pi + 1) as int))
                by {
                    let prev_in = pub_ranges@.subrange(0, pi as int);
                    let next_in = pub_ranges@.subrange(0, (pi + 1) as int);
                    if j < (old_out_len as int) {
                        assert(prev_prs[j] == out_prs@[j]);
                        assert(spec_pub_range_in_seq(prev_prs[j], prev_in));
                        let m = choose|m: int| 0 <= m < prev_in.len() && #[trigger] prev_in[m] == prev_prs[j];
                        assert(next_in[m] == prev_in[m]);
                    } else {
                        assert(out_prs@[j] == pr);
                        assert(next_in[pi as int] == pr);
                    }
                };
                assert forall|j: int, env: PubEnv, exit_cal_env: PubEnv, a: u64|
                    #![trigger
                        spec_addr_in_pub_range(caller_nodes@, caller_regions@, out_prs@[j], env, a),
                        spec_env_agrees_func_prefix(
                            callee.num_func_vars as nat,
                            exit_cal_env,
                            spec_subst_env(caller_nodes@, vs_entry, env),
                        )
                    ]
                    0 <= j < (out_len as int)
                        && spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                        && ({
                            let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                            spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                                && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                                && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                        })
                        && spec_addr_in_pub_range(caller_nodes@, caller_regions@, out_prs@[j], env, a)
                    implies (
                        !spec_region_addr_writable(
                            callee.func_nodes@, callee.regions@, spec_subst_env(caller_nodes@, vs_entry, env), a,
                        )
                        || spec_addr_in_region_mask(
                            callee.func_nodes@, callee.regions@, untouched_callee_regions,
                            spec_subst_env(caller_nodes@, vs_entry, env), a,
                        )
                        || spec_addr_in_pub_ranges(
                            callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a,
                        )
                        || spec_addr_in_pub_unknown_exit_region(
                            callee.func_nodes@, callee.regions@, callee.exit_overrides@,
                            spec_subst_env(caller_nodes@, vs_entry, env),
                            a,
                        )
                    )
                by {
                    if j < (old_out_len as int) {
                        assert(prev_prs[j] == out_prs@[j]);
                        let _ = spec_addr_in_pub_range(caller_nodes@, caller_regions@, prev_prs[j], env, a);
                        let _ = spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, spec_subst_env(caller_nodes@, vs_entry, env));
                    } else {
                        assert(out_prs@[j] == pr);
                        let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                        if spec_region_addr_writable(callee.func_nodes@, callee.regions@, env_cal, a) {
                            let cw = choose|cw: int|
                                0 <= cw < callee.regions@.len()
                                && spec_region_is_writable((#[trigger] callee.regions@[cw]).kind)
                                && spec_region_contains(
                                    spec_region_base(callee.func_nodes@, callee.regions@[cw], env_cal),
                                    spec_region_len(callee.func_nodes@, callee.regions@[cw], env_cal),
                                    a,
                                );
                            let _ = spec_addr_in_pub_range(caller_nodes@, caller_regions@, pr, env, a);
                            let _ = spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal);
                            if spec_mask_has_region(untouched_callee_regions, cw) {
                                assert(spec_addr_in_region_mask(
                                    callee.func_nodes@, callee.regions@, untouched_callee_regions, env_cal, a,
                                ));
                            }
                        }
                    }
                };
            }
        }
        pi += 1;
    }

    proof {
        reveal(spec_addr_in_pub_ranges);
        let out_sub = out_prs@.subrange(0, out_len as int);
        assert forall|env: PubEnv, exit_cal_env: PubEnv, a: u64|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && ({
                    let env_cal = spec_subst_env(caller_nodes@, vs_entry, env);
                    spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                        && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                })
                && #[trigger] spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, out_sub, env, a)
                && #[trigger] spec_env_agrees_func_prefix(
                    callee.num_func_vars as nat,
                    exit_cal_env,
                    spec_subst_env(caller_nodes@, vs_entry, env),
                )
            implies (
                (
                    !spec_region_addr_writable(
                        callee.func_nodes@, callee.regions@, spec_subst_env(caller_nodes@, vs_entry, env), a,
                    )
                    || spec_addr_in_region_mask(
                        callee.func_nodes@, callee.regions@, untouched_callee_regions,
                        spec_subst_env(caller_nodes@, vs_entry, env), a,
                    )
                    || spec_addr_in_pub_ranges(
                        callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a,
                    )
                    || spec_addr_in_pub_unknown_exit_region(
                        callee.func_nodes@, callee.regions@, callee.exit_overrides@,
                        spec_subst_env(caller_nodes@, vs_entry, env),
                        a,
                    )
                )
                && spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, src_prs, env, a)
            )
        by {
            let j = choose|j: int| 0 <= j < (out_len as int)
                && spec_addr_in_pub_range(caller_nodes@, caller_regions@, #[trigger] out_sub[j], env, a);
            assert(out_prs@[j] == out_sub[j]);
            assert(spec_pub_range_in_seq(out_prs@[j], pub_ranges@.subrange(0, pr_len as int)));
            let i = choose|i: int| 0 <= i < src_prs.len() && #[trigger] src_prs[i] == out_prs@[j];
            lemma_addr_in_pub_range_implies_in_ranges(caller_nodes@, caller_regions@, src_prs, env, a, i);
        };
    }
    let res = (out_prs, out_len);
    proof {
        assert(res.0@ == out_prs@);
        assert forall|j: int| 0 <= j < (res.1 as int) implies
            spec_pub_range_in_seq(#[trigger] res.0@[j], pub_ranges@.subrange(0, pr_len as int))
        by {
            assert(res.0@[j] == out_prs@[j]);
        };
    }
    res
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_nodes_eq_step_or_post_exec(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    mapped_post: &[Constraint],
    eq_step: Option<u16>,
    n1: u16,
    n2: u16,
) -> (ok: bool)
    requires
        (n1 as usize) < nodes.len(),
        (n2 as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_all_constraints_hold(nodes@, mapped_post@, env)
            ==> spec_eval_node(nodes@, n1 as nat, env) == spec_eval_node(nodes@, n2 as nat, env),
{
    if n1 == n2 {
        return true;
    }
    if let (SymNode::Const(c1), SymNode::Const(c2)) = (nodes[n1 as usize], nodes[n2 as usize]) {
        if c1 == c2 {
            proof {
                assert forall|env: PubEnv|
                    #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_all_constraints_hold(nodes@, mapped_post@, env)
                    implies spec_eval_node(nodes@, n1 as nat, env) == spec_eval_node(nodes@, n2 as nat, env)
                by {
                    lemma_eval_const_node(nodes@, n1 as nat, c1, env);
                    lemma_eval_const_node(nodes@, n2 as nat, c2, env);
                };
            }
            return true;
        }
    }
    if let Some(si) = eq_step {
        if (si as usize) < steps.len() {
            if let Constraint::Eq { a, b } = steps[si as usize].out {
                if (a == n1 && b == n2) || (a == n2 && b == n1) {
                    proof {
                        assert forall|env: PubEnv|
                            #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                && spec_all_constraints_hold(nodes@, mapped_post@, env)
                            implies spec_eval_node(nodes@, n1 as nat, env) == spec_eval_node(nodes@, n2 as nat, env)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                        };
                    }
                    return true;
                }
            }
        }
    }
    let mut pi: usize = 0;
    while pi < mapped_post.len()
        invariant 0 <= pi <= mapped_post@.len(),
        decreases mapped_post@.len() - pi,
    {
        if let Constraint::Eq { a, b } = mapped_post[pi] {
            if (a == n1 && b == n2) || (a == n2 && b == n1) {
                proof {
                    assert forall|env: PubEnv|
                        #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_all_constraints_hold(nodes@, mapped_post@, env)
                        implies spec_eval_node(nodes@, n1 as nat, env) == spec_eval_node(nodes@, n2 as nat, env)
                    by {
                        assert(spec_eval_constraint(nodes@, mapped_post@[pi as int], env));
                    };
                }
                return true;
            }
        }
        pi += 1;
    }
    false
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_nodes_ule_step_or_post_exec(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    mapped_post: &[Constraint],
    ule_step: Option<u16>,
    lo: u16,
    hi: u16,
) -> (ok: bool)
    requires
        (lo as usize) < nodes.len(),
        (hi as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_all_constraints_hold(nodes@, mapped_post@, env)
            ==> spec_eval_node(nodes@, lo as nat, env) <= spec_eval_node(nodes@, hi as nat, env),
{
    if lo == hi {
        return true;
    }
    if let (SymNode::Const(c1), SymNode::Const(c2)) = (nodes[lo as usize], nodes[hi as usize]) {
        if c1 <= c2 {
            proof {
                assert forall|env: PubEnv|
                    #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_all_constraints_hold(nodes@, mapped_post@, env)
                    implies spec_eval_node(nodes@, lo as nat, env) <= spec_eval_node(nodes@, hi as nat, env)
                by {
                    lemma_eval_const_node(nodes@, lo as nat, c1, env);
                    lemma_eval_const_node(nodes@, hi as nat, c2, env);
                };
            }
            return true;
        }
    }
    if let Some(si) = ule_step {
        if (si as usize) < steps.len() {
            let hit = match steps[si as usize].out {
                Constraint::Ule { a, b } => a == lo && b == hi,
                Constraint::Eq { a, b } => (a == lo && b == hi) || (a == hi && b == lo),
                _ => false,
            };
            if hit {
                proof {
                    assert forall|env: PubEnv|
                        #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_all_constraints_hold(nodes@, mapped_post@, env)
                        implies spec_eval_node(nodes@, lo as nat, env) <= spec_eval_node(nodes@, hi as nat, env)
                    by {
                        assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                    };
                }
                return true;
            }
        }
    }
    let mut pi: usize = 0;
    while pi < mapped_post.len()
        invariant 0 <= pi <= mapped_post@.len(),
        decreases mapped_post@.len() - pi,
    {
        let hit = match mapped_post[pi] {
            Constraint::Ule { a, b } => a == lo && b == hi,
            Constraint::Eq { a, b } => (a == lo && b == hi) || (a == hi && b == lo),
            _ => false,
        };
        if hit {
            proof {
                assert forall|env: PubEnv|
                    #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_all_constraints_hold(nodes@, mapped_post@, env)
                    implies spec_eval_node(nodes@, lo as nat, env) <= spec_eval_node(nodes@, hi as nat, env)
                by {
                    assert(spec_eval_constraint(nodes@, mapped_post@[pi as int], env));
                };
            }
            return true;
        }
        pi += 1;
    }
    false
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
fn check_no_ovf_add_step_or_post_exec(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
    mapped_post: &[Constraint],
    novf_step: Option<u16>,
    x: u16,
    y: u16,
) -> (ok: bool)
    requires
        (x as usize) < nodes.len(),
        (y as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_all_constraints_hold(nodes@, mapped_post@, env)
            ==> (spec_eval_node(nodes@, x as nat, env) as int)
                + (spec_eval_node(nodes@, y as nat, env) as int) <= (u64::MAX as int),
{
    if let (SymNode::Const(c1), SymNode::Const(c2)) = (nodes[x as usize], nodes[y as usize]) {
        if c1 <= u64::MAX - c2 {
            proof {
                assert forall|env: PubEnv|
                    #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_all_constraints_hold(nodes@, mapped_post@, env)
                    implies (spec_eval_node(nodes@, x as nat, env) as int)
                        + (spec_eval_node(nodes@, y as nat, env) as int) <= (u64::MAX as int)
                by {
                    lemma_eval_const_node(nodes@, x as nat, c1, env);
                    lemma_eval_const_node(nodes@, y as nat, c2, env);
                };
            }
            return true;
        }
    }
    if let Some(si) = novf_step {
        if (si as usize) < steps.len() {
            if let Constraint::NoOverflowAdd { a, b } = steps[si as usize].out {
                if (a == x && b == y) || (a == y && b == x) {
                    proof {
                        assert forall|env: PubEnv|
                            #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                && spec_all_constraints_hold(nodes@, mapped_post@, env)
                            implies (spec_eval_node(nodes@, x as nat, env) as int)
                                + (spec_eval_node(nodes@, y as nat, env) as int) <= (u64::MAX as int)
                        by {
                            assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                        };
                    }
                    return true;
                }
            }
        }
    }
    let mut pi: usize = 0;
    while pi < mapped_post.len()
        invariant 0 <= pi <= mapped_post@.len(),
        decreases mapped_post@.len() - pi,
    {
        if let Constraint::NoOverflowAdd { a, b } = mapped_post[pi] {
            if (a == x && b == y) || (a == y && b == x) {
                proof {
                    assert forall|env: PubEnv|
                        #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_all_constraints_hold(nodes@, mapped_post@, env)
                        implies (spec_eval_node(nodes@, x as nat, env) as int)
                            + (spec_eval_node(nodes@, y as nat, env) as int) <= (u64::MAX as int)
                    by {
                        assert(spec_eval_constraint(nodes@, mapped_post@[pi as int], env));
                    };
                }
                return true;
            }
        }
        pi += 1;
    }
    false
}

/// Checks `eval(off_m) + eval(len_m) <= eval(cl_m)` via `caller_steps` or `mapped_post`.
#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
fn check_m3_callee_subrange_in_bounds_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    mapped_post: &[Constraint],
    off_m: u16,
    len_m: u16,
    cl_m: u16,
    callee_end_node: Option<u16>,
    callee_end_no_ovf_step: Option<u16>,
    callee_end_bound_step: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (off_m as usize) < nodes.len(),
        (len_m as usize) < nodes.len(),
        (cl_m as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_all_constraints_hold(nodes@, mapped_post@, env)
            ==> (spec_eval_node(nodes@, off_m as nat, env) as int)
                + (spec_eval_node(nodes@, len_m as nat, env) as int)
                <= (spec_eval_node(nodes@, cl_m as nat, env) as int),
{
    if sym_node_eq(nodes[off_m as usize], SymNode::Const(0))
        && check_nodes_ule_step_or_post_exec(nodes, steps, mapped_post, callee_end_bound_step, len_m, cl_m)
    {
        proof {
            assert forall|env: PubEnv|
                #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_all_constraints_hold(nodes@, mapped_post@, env)
                implies (spec_eval_node(nodes@, off_m as nat, env) as int)
                    + (spec_eval_node(nodes@, len_m as nat, env) as int)
                    <= (spec_eval_node(nodes@, cl_m as nat, env) as int)
            by {
                lemma_eval_const_node(nodes@, off_m as nat, 0u64, env);
            };
        }
        return true;
    }

    if let (SymNode::Const(ov), SymNode::Const(lv), SymNode::Const(clv)) = (
        nodes[off_m as usize],
        nodes[len_m as usize],
        nodes[cl_m as usize],
    ) {
        if let Some(end_v) = ov.checked_add(lv) {
            if end_v <= clv {
                proof {
                    assert forall|env: PubEnv|
                        #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && spec_all_constraints_hold(nodes@, mapped_post@, env)
                        implies (spec_eval_node(nodes@, off_m as nat, env) as int)
                            + (spec_eval_node(nodes@, len_m as nat, env) as int)
                            <= (spec_eval_node(nodes@, cl_m as nat, env) as int)
                    by {
                        lemma_eval_const_node(nodes@, off_m as nat, ov, env);
                        lemma_eval_const_node(nodes@, len_m as nat, lv, env);
                        lemma_eval_const_node(nodes@, cl_m as nat, clv, env);
                    };
                }
                return true;
            }
        }
    }

    let Some(en) = callee_end_node else { return false; };
    if (en as usize) >= nodes.len() {
        return false;
    }
    let (a, b) = match nodes[en as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => (a, b),
        _ => return false,
    };
    if !((a == off_m && b == len_m) || (a == len_m && b == off_m)) {
        return false;
    }
    if !check_no_ovf_add_step_or_post_exec(nodes, steps, mapped_post, callee_end_no_ovf_step, off_m, len_m) {
        return false;
    }
    if !check_nodes_ule_step_or_post_exec(nodes, steps, mapped_post, callee_end_bound_step, en, cl_m) {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            #![trigger spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)]
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_all_constraints_hold(nodes@, mapped_post@, env)
            implies (spec_eval_node(nodes@, off_m as nat, env) as int)
                + (spec_eval_node(nodes@, len_m as nat, env) as int)
                <= (spec_eval_node(nodes@, cl_m as nat, env) as int)
        by {
            lemma_eval_alu_val_node(
                nodes@, num_vars as int, en as nat,
                AluOp::Add, Width::W64, a, b, false, env,
            );
            let va = spec_eval_node(nodes@, a as nat, env);
            let vb = spec_eval_node(nodes@, b as nat, env);
            lemma_alu_w64_val_props(va, vb);
        };
    }
    true
}

/// Applies `M3ExitRangeTransfer` witnesses on call return, promoting callee exit `PubMemRange`s
/// back into caller `PubMemRange` state.
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
pub(crate) fn apply_m3_exit_range_transfers_exec(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    mapped_post: &[Constraint],
    rdata_base: u64,
    rdata: &[u8],
    callee: &FuncCert<'_>,
    callee_exit_prs: &[PubMemRange],
    full_cal_vs: &[u16],
    full_cal_nm: &[u16],
    binds: &[CalleeRegionBind],
    transfers: &[M3ExitRangeTransfer],
    prs: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
) -> (ok: bool)
    requires
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_pub_ranges_wf(callee_exit_prs@, callee.regions@, callee.func_nodes@.len() as int),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        callee.func_nodes@.len() <= full_cal_nm@.len(),
        (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
        forall|j: int| 0 <= j < callee.func_nodes@.len() ==>
            (#[trigger] full_cal_nm@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee.func_nodes@[j],
                j,
                caller_nodes@,
                full_cal_vs@.subrange(0, callee.num_exit_vars as int),
                full_cal_nm@.subrange(0, callee.func_nodes@.len() as int),
            ),
        binds@.len() == callee.regions@.len(),
        forall|cr: int| 0 <= cr < binds@.len() ==> ((#[trigger] binds@[cr]).caller_region_idx as int) < caller_regions@.len(),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(prs)@.subrange(0, *old(pr_len) as int), caller_regions@, caller_nodes@.len() as int),
        forall|env: PubEnv, cr_b: int|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && 0 <= cr_b < callee.regions@.len()
            ==> spec_callee_bind_geom_ok(
                caller_nodes@,
                caller_regions@,
                callee.func_nodes@,
                full_cal_vs@.subrange(0, callee.num_func_vars as int),
                #[trigger] callee.regions@[cr_b],
                binds@[cr_b],
                env,
            ),
    ensures
        ok ==> (
            *final(pr_len) <= MAX_PUB_RANGES
            && spec_pub_ranges_wf(final(prs)@.subrange(0, *final(pr_len) as int), caller_regions@, caller_nodes@.len() as int)
            && (forall|env_ret: PubEnv, exit_cal_env: PubEnv, a: u64|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_ret)
                    && spec_all_constraints_hold(caller_nodes@, mapped_post@, env_ret)
                    && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_ret)
                    && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                    && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                        #[trigger] exit_cal_env.vars[v]
                            == spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_exit_vars as int), env_ret).vars[v])
                    && (#[trigger] exit_cal_env.pub_mem) == env_ret.pub_mem
                    && #[trigger] spec_addr_in_pub_ranges(
                        caller_nodes@, caller_regions@,
                        final(prs)@.subrange(0, *final(pr_len) as int), env_ret, a,
                    )
                ==> (
                    spec_addr_in_pub_ranges(
                        caller_nodes@, caller_regions@,
                        old(prs)@.subrange(0, *old(pr_len) as int), env_ret, a,
                    )
                    || spec_addr_in_pub_ranges(
                        callee.func_nodes@, callee.regions@,
                        callee_exit_prs@, exit_cal_env, a,
                    )
                ))
        ),
{
    let init_len = *pr_len;
    let ghost init_prs = old(prs)@.subrange(0, init_len as int);
    let fn_len = callee.func_nodes.len();
    let ghost vs_exit = full_cal_vs@.subrange(0, callee.num_exit_vars as int);
    let ghost vs_entry = full_cal_vs@.subrange(0, callee.num_func_vars as int);
    let ghost nm_exit = full_cal_nm@.subrange(0, fn_len as int);
    let ghost csub = callee.func_nodes@.subrange(0, callee.entry_func_node_len as int);

    proof {
        assert(callee.func_nodes@.subrange(0, fn_len as int) =~= callee.func_nodes@);
        assert forall|j: int| 0 <= j < (fn_len as int) implies
            (#[trigger] nm_exit[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(callee.func_nodes@[j], j, caller_nodes@, vs_exit, nm_exit)
        by {
            assert(nm_exit[j] == full_cal_nm@[j]);
        };
    }

    let mut ti: usize = 0;
    while ti < transfers.len()
        invariant
            0 <= ti <= transfers@.len(),
            init_len <= *pr_len <= MAX_PUB_RANGES,
            prs@.len() == MAX_PUB_RANGES,
            init_prs == old(prs)@.subrange(0, init_len as int),
            prs@.subrange(0, init_len as int) =~= init_prs,
            spec_func_wf(*callee, rdata_base, rdata@),
            spec_pub_ranges_wf(callee_exit_prs@, callee.regions@, callee.func_nodes@.len() as int),
            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
            spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            fn_len == callee.func_nodes@.len(),
            (fn_len as nat) <= full_cal_nm@.len(),
            (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
            (callee.entry_func_node_len as nat) <= (fn_len as nat),
            vs_exit == full_cal_vs@.subrange(0, callee.num_exit_vars as int),
            vs_entry == full_cal_vs@.subrange(0, callee.num_func_vars as int),
            nm_exit == full_cal_nm@.subrange(0, fn_len as int),
            csub == callee.func_nodes@.subrange(0, callee.entry_func_node_len as int),
            forall|j: int| 0 <= j < (fn_len as int) ==>
                (#[trigger] nm_exit[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(callee.func_nodes@[j], j, caller_nodes@, vs_exit, nm_exit),
            binds@.len() == callee.regions@.len(),
            forall|cr: int| 0 <= cr < binds@.len() ==> ((#[trigger] binds@[cr]).caller_region_idx as int) < caller_regions@.len(),
            forall|env: PubEnv, cr_b: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && 0 <= cr_b < callee.regions@.len()
                ==> spec_callee_bind_geom_ok(
                    caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry,
                    #[trigger] callee.regions@[cr_b], binds@[cr_b], env,
                ),
            spec_pub_ranges_wf(prs@.subrange(0, *pr_len as int), caller_regions@, caller_nodes@.len() as int),
            forall|k: int, env_ret: PubEnv, exit_cal_env: PubEnv, a: u64|
                #![trigger exit_cal_env.pub_mem, spec_addr_in_pub_range(caller_nodes@, caller_regions@, prs@[k], env_ret, a)]
                (init_len as int) <= k < (*pr_len as int)
                    && spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_ret)
                    && spec_all_constraints_hold(caller_nodes@, mapped_post@, env_ret)
                    && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_ret)
                    && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                    && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                        #[trigger] exit_cal_env.vars[v] == spec_subst_env(caller_nodes@, vs_exit, env_ret).vars[v])
                    && exit_cal_env.pub_mem == env_ret.pub_mem
                    && spec_addr_in_pub_range(caller_nodes@, caller_regions@, prs@[k], env_ret, a)
                ==> spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a),
        decreases transfers@.len() - ti,
    {
        if *pr_len >= MAX_PUB_RANGES {
            return false;
        }
        let tr = transfers[ti];
        if (tr.callee_pr_idx as usize) >= callee_exit_prs.len() {
            return false;
        }
        let cpr = callee_exit_prs[tr.callee_pr_idx as usize];
        proof {
            assert(spec_pub_range_wf(callee_exit_prs@[tr.callee_pr_idx as int], callee.regions@, callee.func_nodes@.len() as int));
            assert(spec_region_wf(callee.regions@[cpr.region_idx as int], csub.len() as int));
        }
        let cr = cpr.region_idx as usize;
        let c_reg = callee.regions[cr];
        let bind = binds[cr];
        let hr = tr.caller_region_idx;
        if hr != bind.caller_region_idx {
            return false;
        }
        let h_reg = caller_regions[hr as usize];
        if !region_uses_overrides_exec(h_reg.kind) || h_reg.is_dma {
            return false;
        }
        if (tr.caller_off_node as usize) >= caller_nodes.len() || (tr.caller_len_node as usize) >= caller_nodes.len() {
            return false;
        }

        let m_off = full_cal_nm[cpr.off_node as usize];
        let m_len = full_cal_nm[cpr.len_node as usize];
        let cl_m = full_cal_nm[c_reg.len_node as usize];
        proof {
            assert(nm_exit[cpr.off_node as int] == m_off);
            assert(nm_exit[cpr.len_node as int] == m_len);
            assert(nm_exit[c_reg.len_node as int] == cl_m);
        }

        if !check_nodes_eq_step_or_post_exec(
            caller_nodes, caller_steps, mapped_post, tr.caller_len_eq_step, tr.caller_len_node, m_len,
        ) {
            return false;
        }
        if !check_m3_callee_subrange_in_bounds_exec(
            caller_nodes, caller_num_vars, caller_steps, mapped_post,
            m_off, m_len, cl_m,
            tr.callee_end_node, tr.callee_end_no_ovf_step, tr.callee_end_bound_step,
        ) {
            return false;
        }

        let off_mode: u8 = match bind.const_sub_off {
            Some(c_off) => {
                if c_off == 0 {
                    if !check_nodes_eq_step_or_post_exec(
                        caller_nodes, caller_steps, mapped_post, tr.caller_off_eq_step, tr.caller_off_node, m_off,
                    ) {
                        return false;
                    }
                    0u8
                } else {
                    if let (SymNode::Const(mv), SymNode::Const(cov)) = (
                        caller_nodes[m_off as usize],
                        caller_nodes[tr.caller_off_node as usize],
                    ) {
                        if (c_off as u64).checked_add(mv) != Some(cov) {
                            return false;
                        }
                        1u8
                    } else {
                        let (a, b) = match caller_nodes[tr.caller_off_node as usize] {
                            SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => (a, b),
                            _ => return false,
                        };
                        let cn = if a == m_off { b } else if b == m_off { a } else { return false; };
                        if (cn as usize) >= caller_nodes.len()
                            || !sym_node_eq(caller_nodes[cn as usize], SymNode::Const(c_off as u64))
                        {
                            return false;
                        }
                        2u8
                    }
                }
            }
            None => {
                let Some(dn) = bind.sub_off_node else { return false; };
                if (dn as usize) >= caller_nodes.len() {
                    return false;
                }
                if sym_node_eq(caller_nodes[m_off as usize], SymNode::Const(0))
                    && check_nodes_eq_step_or_post_exec(
                        caller_nodes, caller_steps, mapped_post, tr.caller_off_eq_step, tr.caller_off_node, dn,
                    )
                {
                    3u8
                } else {
                    let add_ok = match caller_nodes[tr.caller_off_node as usize] {
                        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                            (a == dn && b == m_off) || (a == m_off && b == dn),
                        _ => false,
                    };
                    if !add_ok {
                        return false;
                    }
                    4u8
                }
            }
        };

        let new_pr = PubMemRange {
            region_idx: hr,
            off_node: tr.caller_off_node,
            len_node: tr.caller_len_node,
        };
        let ghost prev_prs = prs@.subrange(0, *pr_len as int);
        let ghost old_len = *pr_len;
        prs[*pr_len] = new_pr;
        *pr_len += 1;

        proof {
            let new_sub = prs@.subrange(0, *pr_len as int);
            assert(new_sub.subrange(0, init_len as int) =~= init_prs);
            assert(prs@.subrange(0, init_len as int) =~= init_prs);
            assert(spec_pub_range_wf(new_pr, caller_regions@, caller_nodes@.len() as int));
            assert forall|i: int| 0 <= i < (*pr_len as int) implies
                spec_pub_range_wf(#[trigger] new_sub[i], caller_regions@, caller_nodes@.len() as int)
            by {
                if i < (old_len as int) {
                    assert(new_sub[i] == prev_prs[i]);
                } else {
                    assert(new_sub[i] == new_pr);
                }
            };
            assert forall|k: int, env_ret: PubEnv, exit_cal_env: PubEnv, a: u64|
                #![trigger exit_cal_env.pub_mem, spec_addr_in_pub_range(caller_nodes@, caller_regions@, prs@[k], env_ret, a)]
                (init_len as int) <= k < (*pr_len as int)
                    && spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_ret)
                    && spec_all_constraints_hold(caller_nodes@, mapped_post@, env_ret)
                    && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_ret)
                    && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                    && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                        #[trigger] exit_cal_env.vars[v] == spec_subst_env(caller_nodes@, vs_exit, env_ret).vars[v])
                    && exit_cal_env.pub_mem == env_ret.pub_mem
                    && spec_addr_in_pub_range(caller_nodes@, caller_regions@, prs@[k], env_ret, a)
                implies spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a)
            by {
                if k == (old_len as int) {
                    let env_cal_entry = spec_subst_env(caller_nodes@, vs_entry, env_ret);
                    let env_cal_exit_sub = spec_subst_env(caller_nodes@, vs_exit, env_ret);
                    lemma_node_embedding_sound(callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env_ret, cpr.off_node as nat);
                    lemma_node_embedding_sound(callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env_ret, cpr.len_node as nat);
                    lemma_node_embedding_sound(callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env_ret, c_reg.len_node as nat);
                    lemma_eval_node_env_prefix(callee.func_nodes@, callee.num_exit_vars as nat, cpr.off_node as nat, env_cal_exit_sub, exit_cal_env);
                    lemma_eval_node_env_prefix(callee.func_nodes@, callee.num_exit_vars as nat, cpr.len_node as nat, env_cal_exit_sub, exit_cal_env);
                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.base_node as nat, env_cal_entry);
                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.base_node as nat, exit_cal_env);
                    lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.base_node as nat, env_cal_entry, exit_cal_env);
                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal_entry);
                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal_exit_sub);
                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, exit_cal_env);
                    lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, env_cal_entry, env_cal_exit_sub);
                    lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, env_cal_entry, exit_cal_env);

                    assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, callee.regions@[cr as int], bind, env_ret));
                    let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr as int], exit_cal_env);
                    let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr as int], exit_cal_env);
                    let hb = spec_region_base(caller_nodes@, caller_regions@[hr as int], env_ret);
                    let hl = spec_region_len(caller_nodes@, caller_regions@[hr as int], env_ret);
                    let m_off_v = spec_eval_node(caller_nodes@, m_off as nat, env_ret);
                    let m_len_v = spec_eval_node(caller_nodes@, m_len as nat, env_ret);
                    let off_h = spec_eval_node(caller_nodes@, tr.caller_off_node as nat, env_ret);
                    let len_h = spec_eval_node(caller_nodes@, tr.caller_len_node as nat, env_ret);

                    assert(len_h == m_len_v);
                    assert(len_h > 0u64);
                    assert((m_off_v as int) + (m_len_v as int) <= (cl as int));
                    assert(cl > 0u64);
                    assert((hb as int) <= (cb as int) && (cb as int) + (cl as int) <= (hb as int) + (hl as int));

                    if off_mode == 0u8 {
                        assert((off_h as int) == ((cb as int) - (hb as int)) + (m_off_v as int));
                    } else if off_mode == 1u8 {
                        match (caller_nodes@[m_off as int], caller_nodes@[tr.caller_off_node as int]) {
                            (SymNode::Const(mv), SymNode::Const(cov)) => {
                                lemma_eval_const_node(caller_nodes@, m_off as nat, mv, env_ret);
                                lemma_eval_const_node(caller_nodes@, tr.caller_off_node as nat, cov, env_ret);
                            }
                            _ => {}
                        }
                        assert((off_h as int) == ((cb as int) - (hb as int)) + (m_off_v as int));
                    } else if off_mode == 2u8 {
                        let c_off = bind.const_sub_off.unwrap();
                        match caller_nodes@[tr.caller_off_node as int] {
                            SymNode::AluVal { a: aa, b: bb, .. } => {
                                let cn = if aa == m_off { bb } else { aa };
                                lemma_eval_const_node(caller_nodes@, cn as nat, c_off as u64, env_ret);
                                lemma_eval_alu_val_node(caller_nodes@, caller_num_vars as int, tr.caller_off_node as nat, AluOp::Add, Width::W64, aa, bb, false, env_ret);
                                let va = spec_eval_node(caller_nodes@, aa as nat, env_ret);
                                let vb = spec_eval_node(caller_nodes@, bb as nat, env_ret);
                                assert((va as int) + (vb as int) == (c_off as int) + (m_off_v as int));
                                assert((c_off as int) + (cl as int) <= (hl as int));
                                assert((va as int) + (vb as int) <= (hl as int));
                                lemma_alu_w64_val_props(va, vb);
                            }
                            _ => {}
                        }
                        assert((off_h as int) == ((cb as int) - (hb as int)) + (m_off_v as int));
                    } else if off_mode == 3u8 {
                        lemma_eval_const_node(caller_nodes@, m_off as nat, 0u64, env_ret);
                        assert((off_h as int) == ((cb as int) - (hb as int)) + (m_off_v as int));
                    } else {
                        let dn = bind.sub_off_node.unwrap();
                        match caller_nodes@[tr.caller_off_node as int] {
                            SymNode::AluVal { a: aa, b: bb, .. } => {
                                lemma_eval_alu_val_node(caller_nodes@, caller_num_vars as int, tr.caller_off_node as nat, AluOp::Add, Width::W64, aa, bb, false, env_ret);
                                let va = spec_eval_node(caller_nodes@, aa as nat, env_ret);
                                let vb = spec_eval_node(caller_nodes@, bb as nat, env_ret);
                                assert((spec_eval_node(caller_nodes@, dn as nat, env_ret) as int) + (cl as int)
                                    == (spec_eval_node(caller_nodes@, bind.sub_end_add_node as nat, env_ret) as int));
                                assert((va as int) + (vb as int) <= (u64::MAX as int));
                                lemma_alu_w64_val_props(va, vb);
                            }
                            _ => {}
                        }
                        assert((off_h as int) == ((cb as int) - (hb as int)) + (m_off_v as int));
                    }

                    assert(spec_eval_node(callee.func_nodes@, cpr.off_node as nat, exit_cal_env) == m_off_v);
                    assert(spec_eval_node(callee.func_nodes@, cpr.len_node as nat, exit_cal_env) == m_len_v);
                    assert(cpr.region_idx == (cr as u8));
                    assert((cb as int) <= (a as int) && (a as int) < (cb as int) + (cl as int));
                    assert(spec_region_contains(cb, cl, a));
                    assert(spec_addr_in_pub_range(callee.func_nodes@, callee.regions@, cpr, exit_cal_env, a));
                    lemma_addr_in_pub_range_implies_in_ranges(
                        callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a, tr.callee_pr_idx as int,
                    );
                }
            };
        }
        ti += 1;
    }

    proof {
        reveal(spec_addr_in_pub_ranges);
        let final_prs = prs@.subrange(0, *pr_len as int);
        assert forall|env_ret: PubEnv, exit_cal_env: PubEnv, a: u64|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_ret)
                && spec_all_constraints_hold(caller_nodes@, mapped_post@, env_ret)
                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_ret)
                && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                    #[trigger] exit_cal_env.vars[v] == spec_subst_env(caller_nodes@, vs_exit, env_ret).vars[v])
                && (#[trigger] exit_cal_env.pub_mem) == env_ret.pub_mem
                && #[trigger] spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, final_prs, env_ret, a)
            implies (
                spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, init_prs, env_ret, a)
                || spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_exit_prs@, exit_cal_env, a)
            )
        by {
            let k = choose|k: int| 0 <= k < (*pr_len as int)
                && spec_addr_in_pub_range(caller_nodes@, caller_regions@, #[trigger] final_prs[k], env_ret, a);
            if k < (init_len as int) {
                assert(init_prs[k] == final_prs[k]);
                lemma_addr_in_pub_range_implies_in_ranges(caller_nodes@, caller_regions@, init_prs, env_ret, a, k);
            } else {
                assert(prs@[k] == final_prs[k]);
            }
        };
    }
    true
}

} // verus!
