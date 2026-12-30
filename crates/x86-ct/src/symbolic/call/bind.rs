//! Interprocedural `Call` region binding, entry register/override, and invariant checks.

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

pub open spec fn spec_callee_region_kind_ok(
    c_reg: MemRegionSpec,
    h_reg: MemRegionSpec,
    bind: CalleeRegionBind,
    fallthrough: u64,
    caller_ovs: Seq<TrackedMemByte>,
) -> bool {
    (spec_region_is_writable(c_reg.kind) ==> spec_region_is_writable(h_reg.kind))
    && (spec_region_is_writable(c_reg.kind) ==> (c_reg.is_sink == h_reg.is_sink))
    && (c_reg.is_dma == h_reg.is_dma)
    && (match c_reg.kind {
        RegionKind::ImageRdata | RegionKind::PublicRo => spec_region_is_pub_ro(h_reg.kind),
        RegionKind::StackRetAddr { .. } =>
            spec_region_uses_overrides(h_reg.kind)
            && bind.const_sub_off.is_some()
            && (forall|k: int| 0 <= k < 8 ==>
                spec_lookup_override_abs(
                    caller_ovs,
                    bind.caller_region_idx,
                    (bind.const_sub_off.unwrap() as int) + k,
                ) == AbsByte::Const(#[trigger] spec_extract_byte(fallthrough, k))),
        _ => true,
    })
}

pub open spec fn spec_callee_bind_geom_ok(
    caller_nodes: Seq<SymNode>,
    caller_regions: Seq<MemRegionSpec>,
    callee_nodes: Seq<SymNode>,
    callee_var_subst: Seq<u16>,
    c_reg: MemRegionSpec,
    bind: CalleeRegionBind,
    env: PubEnv,
) -> bool {
    let env_cal = spec_subst_env(caller_nodes, callee_var_subst, env);
    let cb = spec_region_base(callee_nodes, c_reg, env_cal);
    let cl = spec_region_len(callee_nodes, c_reg, env_cal);
    let h_reg = caller_regions[bind.caller_region_idx as int];
    let hb = spec_region_base(caller_nodes, h_reg, env);
    let hl = spec_region_len(caller_nodes, h_reg, env);
    (cl == 0u64
        || ((hb as int) <= (cb as int)
            && (cb as int) + (cl as int) <= (hb as int) + (hl as int)))
    && (match bind.const_sub_off {
        None => true,
        Some(c_off) => cl == 0u64
            || ((cb as int) == (hb as int) + (c_off as int)
                && (c_off as int) + (cl as int) <= (hl as int)),
    })
    && (match (bind.const_sub_off, bind.sub_off_node) {
        (None, Some(off_n)) => cl == 0u64
            || ((off_n as int) < caller_nodes.len()
                && (bind.sub_end_add_node as int) < caller_nodes.len()
                && (cb as int) == (hb as int) + (spec_eval_node(caller_nodes, off_n as nat, env) as int)
                && (spec_eval_node(caller_nodes, off_n as nat, env) as int) + (cl as int)
                    == (spec_eval_node(caller_nodes, bind.sub_end_add_node as nat, env) as int)),
        _ => true,
    })
    && (match bind.sub_stride_slot {
        None => true,
        Some(ss) =>
            bind.const_sub_off.is_none()
            && ss.stride > 0
            && (cl == 0u64
                || ((ss.field_off as int) + (cl as int) <= (ss.stride as int)
                    && (exists|q: int| 0 <= q && q < (ss.max_count as int)
                        && (#[trigger] (q * (ss.stride as int)))
                            == (cb as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int)))),
    })
}

pub open spec fn spec_callee_bind_default_ok(
    caller_nodes: Seq<SymNode>,
    caller_regions: Seq<MemRegionSpec>,
    caller_ovs: Seq<TrackedMemByte>,
    callee_nodes: Seq<SymNode>,
    callee_var_subst: Seq<u16>,
    c_reg: MemRegionSpec,
    bind: CalleeRegionBind,
    env: PubEnv,
) -> bool {
    let env_cal = spec_subst_env(caller_nodes, callee_var_subst, env);
    let cb = spec_region_base(callee_nodes, c_reg, env_cal);
    let cl = spec_region_len(callee_nodes, c_reg, env_cal);
    let h_reg = caller_regions[bind.caller_region_idx as int];
    let hb = spec_region_base(caller_nodes, h_reg, env);
    forall|c_off: int| 0 <= c_off && c_off < (cl as int) ==> ({
        let h_off = #[trigger] (((cb as int) - (hb as int)) + c_off);
        (spec_region_uses_overrides(c_reg.kind) && spec_region_default_is_pub(c_reg.default_class, c_off) ==> (
            spec_region_is_pub_ro(h_reg.kind)
            || (spec_region_uses_overrides(h_reg.kind)
                && (spec_region_default_is_pub(h_reg.default_class, h_off)
                    || match spec_lookup_override_opt(caller_ovs, bind.caller_region_idx, h_off) {
                        Some(ab) => spec_abs_byte_is_pub(ab),
                        None => false,
                    }))
        ))
        && (spec_region_is_writable(c_reg.kind) && spec_region_default_is_pub(h_reg.default_class, h_off)
            ==> spec_region_default_is_pub(c_reg.default_class, c_off))
    })
}

proof fn lemma_mod_add_multiple_nonneg(delta: int, r: int, s: int)
    requires
        s > 0,
        delta >= 0,
        delta % s == 0,
    ensures
        (delta + r) % s == r % s,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(delta, s);
    let q = delta / s;
    vstd::arithmetic::mul::lemma_mul_is_commutative(s, q);
    assert(delta == q * s);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(q, r, s);
}

#[verifier::rlimit(90)]
pub(crate) fn check_single_callee_region_bind(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    callee_nodes: &[SymNode],
    callee_len: usize,
    callee_num_vars: u16,
    callee_var_subst: &[u16],
    callee_node_map: &[u16],
    c_reg: MemRegionSpec,
    bind: CalleeRegionBind,
    fallthrough: u64,
    caller_ovs: &[TrackedMemByte],
    caller_ov_len: usize,
) -> (ok: bool)
    requires
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
        callee_len <= callee_nodes@.len(),
        spec_nodes_wf(callee_nodes@.subrange(0, callee_len as int), callee_num_vars as int),
        callee_len <= callee_node_map@.len(),
        (callee_num_vars as nat) <= callee_var_subst@.len(),
        forall|j: int| 0 <= j < callee_len ==>
            (#[trigger] callee_node_map@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee_nodes@[j],
                j,
                caller_nodes@,
                callee_var_subst@.subrange(0, callee_num_vars as int),
                callee_node_map@.subrange(0, callee_len as int),
            ),
        spec_region_wf(c_reg, callee_len as int),
        caller_ov_len <= caller_ovs@.len(),
        spec_overrides_wf(caller_ovs@.subrange(0, caller_ov_len as int), caller_regions@.len() as int, caller_nodes@.len() as int),
    ensures
        ok ==> (
            (bind.caller_region_idx as int) < caller_regions@.len()
            && spec_callee_region_kind_ok(
                c_reg,
                caller_regions@[bind.caller_region_idx as int],
                bind,
                fallthrough,
                caller_ovs@.subrange(0, caller_ov_len as int),
            )
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                ==> (
                    spec_callee_bind_geom_ok(
                        caller_nodes@,
                        caller_regions@,
                        callee_nodes@,
                        callee_var_subst@.subrange(0, callee_num_vars as int),
                        c_reg,
                        bind,
                        env,
                    )
                    && spec_callee_bind_default_ok(
                        caller_nodes@,
                        caller_regions@,
                        caller_ovs@.subrange(0, caller_ov_len as int),
                        callee_nodes@,
                        callee_var_subst@.subrange(0, callee_num_vars as int),
                        c_reg,
                        bind,
                        env,
                    )
                ))
        ),
{
    let hr = bind.caller_region_idx as usize;
    if hr >= caller_regions.len() {
        return false;
    }
    let h_reg = caller_regions[hr];
    proof {
        assert(spec_region_wf(caller_regions@[hr as int], caller_nodes@.len() as int));
    }
    if region_is_writable_exec(c_reg.kind) && (!region_is_writable_exec(h_reg.kind) || c_reg.is_sink != h_reg.is_sink) {
        return false;
    }
    if c_reg.is_dma != h_reg.is_dma {
        return false;
    }
    if region_is_pub_ro_exec(c_reg.kind) && !region_is_pub_ro_exec(h_reg.kind) {
        return false;
    }
    if let RegionKind::StackRetAddr { .. } = c_reg.kind {
        if !region_uses_overrides_exec(h_reg.kind) {
            return false;
        }
        let Some(c_off) = bind.const_sub_off else { return false; };
        if c_off > u32::MAX - 8 {
            return false;
        }
        let mut k: usize = 0;
        while k < 8
            invariant
                0 <= k <= 8,
                c_off <= u32::MAX - 8,
                caller_ov_len <= caller_ovs@.len(),
                forall|j: int| 0 <= j < k ==>
                    spec_lookup_override_abs(
                        caller_ovs@.subrange(0, caller_ov_len as int),
                        bind.caller_region_idx,
                        (c_off as int) + j,
                    ) == AbsByte::Const(#[trigger] spec_extract_byte(fallthrough, j)),
            decreases 8 - k,
        {
            let ov_b = lookup_override_abs_exec(caller_ovs, caller_ov_len, bind.caller_region_idx, c_off + (k as u32));
            if !abs_byte_eq_exec(ov_b, AbsByte::Const(extract_byte(fallthrough, k))) {
                return false;
            }
            k += 1;
        }
    }

    let cb_m = callee_node_map[c_reg.base_node as usize];
    let cl_m = callee_node_map[c_reg.len_node as usize];
    proof {
        assert((callee_node_map@[c_reg.base_node as int] as nat) < caller_nodes@.len());
        assert((callee_node_map@[c_reg.len_node as int] as nat) < caller_nodes@.len());
    }

    // Zero-length callee region fast path:
    if sym_node_eq(caller_nodes[cl_m as usize], SymNode::Const(0))
        && !matches!(c_reg.kind, RegionKind::StackRetAddr { .. })
    {
        if bind.sub_stride_slot.is_some() && (bind.const_sub_off.is_some() || bind.sub_stride_slot.unwrap().stride == 0) {
            return false;
        }
        proof {
            let csub = callee_nodes@.subrange(0, callee_len as int);
            let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
            let nm = callee_node_map@.subrange(0, callee_len as int);
            assert forall|j: int| 0 <= j < callee_len implies
                (#[trigger] nm[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
            by {
                assert(csub[j] == callee_nodes@[j]);
                assert(nm[j] == callee_node_map@[j]);
            };
            assert forall|env: PubEnv|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                implies (
                    spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env)
                    && spec_callee_bind_default_ok(caller_nodes@, caller_regions@, caller_ovs@.subrange(0, caller_ov_len as int), callee_nodes@, vs, c_reg, bind, env)
                )
            by {
                lemma_node_embedding_sound(
                    csub, callee_len as nat, callee_num_vars as nat,
                    caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat,
                );
                lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, spec_subst_env(caller_nodes@, vs, env));
                assert(nm[c_reg.len_node as int] == cl_m);
                lemma_eval_const_node(caller_nodes@, cl_m as nat, 0u64, env);
            };
        }
        return true;
    }

    // 1. Check subrange geometry (`const_sub_off` or dynamic `sub_off_node` + optional `sub_stride_slot`).
    match bind.const_sub_off {
        Some(c_off) => {
            if bind.sub_stride_slot.is_some() {
                return false;
            }
            let c_off_u64 = c_off as u64;
            let base_eq_via_step: bool = c_off == 0
                && check_step_proves_eq(caller_steps, bind.base_eq_step, cb_m, h_reg.base_node);
            let base_ok = if c_off == 0 {
                if base_eq_via_step {
                    true
                } else if let (SymNode::Const(v1), SymNode::Const(v2)) =
                    (caller_nodes[cb_m as usize], caller_nodes[h_reg.base_node as usize])
                {
                    v1 == v2
                } else {
                    false
                }
            } else {
                check_node_is_offset64(
                    caller_nodes,
                    caller_num_vars,
                    caller_steps,
                    h_reg.base_node,
                    c_off_u64,
                    bind.sub_base_add_node,
                    cb_m,
                    bind.base_eq_step,
                )
            };
            if !base_ok {
                return false;
            }

            let bound_case: u8 = if let (SymNode::Const(cl_v), SymNode::Const(hl_v)) =
                (caller_nodes[cl_m as usize], caller_nodes[h_reg.len_node as usize])
            {
                if cl_v <= hl_v && (c_off as u64) <= hl_v - cl_v { 1 } else { 0 }
            } else if c_off == 0 && cl_m == h_reg.len_node {
                2
            } else if c_off == 0 {
                if let Some(bs) = bind.end_bound_step {
                    if (bs as usize) < caller_steps.len()
                        && constraint_eq_exec(caller_steps[bs as usize].out, Constraint::Ule { a: cl_m, b: h_reg.len_node })
                    {
                        3
                    } else {
                        0
                    }
                } else {
                    0
                }
            } else {
                if (bind.sub_end_add_node as usize) < caller_nodes.len() {
                    if let (Some(nos), Some(bs), Some(off_cn)) = (bind.end_no_ovf_step, bind.end_bound_step, bind.sub_off_node) {
                        if (nos as usize) < caller_steps.len()
                            && (bs as usize) < caller_steps.len()
                            && (off_cn as usize) < caller_nodes.len()
                            && sym_node_eq(caller_nodes[off_cn as usize], SymNode::Const(c_off_u64))
                            && sym_node_eq(
                                caller_nodes[bind.sub_end_add_node as usize],
                                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: off_cn, b: cl_m, cf_in: AbsFlagPub::Const(false) },
                            )
                            && constraint_eq_exec(caller_steps[nos as usize].out, Constraint::NoOverflowAdd { a: off_cn, b: cl_m })
                            && constraint_eq_exec(caller_steps[bs as usize].out, Constraint::Ule { a: bind.sub_end_add_node, b: h_reg.len_node })
                        {
                            4
                        } else {
                            0
                        }
                    } else {
                        0
                    }
                } else {
                    0
                }
            };
            if bound_case == 0 {
                return false;
            }
            proof {
                let csub = callee_nodes@.subrange(0, callee_len as int);
                let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                let nm = callee_node_map@.subrange(0, callee_len as int);
                assert forall|j: int| 0 <= j < callee_len implies
                    (#[trigger] nm[j] as nat) < caller_nodes@.len()
                    && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                by {
                    assert(csub[j] == callee_nodes@[j]);
                    assert(nm[j] == callee_node_map@[j]);
                };
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    implies spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env)
                by {
                    assert(caller_regions@[hr as int] == h_reg);
                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                    lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.base_node as nat);
                    lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                    lemma_eval_node_prefix(csub, callee_nodes@, c_reg.base_node as nat, env_cal);
                    lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, env_cal);
                    assert(nm[c_reg.base_node as int] == cb_m && nm[c_reg.len_node as int] == cl_m);
                    let cb = spec_eval_node(caller_nodes@, cb_m as nat, env);
                    let cl = spec_eval_node(caller_nodes@, cl_m as nat, env);
                    if cl != 0u64 {
                        let hb = spec_region_base(caller_nodes@, h_reg, env);
                        let hl = spec_region_len(caller_nodes@, h_reg, env);
                        assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);
                        if bound_case == 1 {
                            if let (SymNode::Const(cl_v), SymNode::Const(hl_v)) =
                                (caller_nodes@[cl_m as int], caller_nodes@[h_reg.len_node as int])
                            {
                                lemma_eval_const_node(caller_nodes@, cl_m as nat, cl_v, env);
                                lemma_eval_const_node(caller_nodes@, h_reg.len_node as nat, hl_v, env);
                            }
                        } else if bound_case == 3 {
                            assert(spec_eval_constraint(caller_nodes@, caller_steps@[bind.end_bound_step.unwrap() as int].out, env));
                        } else if bound_case == 4 {
                            let off_cn = bind.sub_off_node.unwrap();
                            lemma_eval_const_node(caller_nodes@, off_cn as nat, c_off_u64, env);
                            lemma_eval_alu_val_node(
                                caller_nodes@, caller_num_vars as int, bind.sub_end_add_node as nat,
                                AluOp::Add, Width::W64, off_cn, cl_m, false, env,
                            );
                            lemma_alu_w64_val_props(c_off_u64, cl);
                            assert(spec_eval_constraint(caller_nodes@, caller_steps@[bind.end_no_ovf_step.unwrap() as int].out, env));
                            assert(spec_eval_constraint(caller_nodes@, caller_steps@[bind.end_bound_step.unwrap() as int].out, env));
                            assert(c_off_u64.wrapping_add(cl) == (c_off_u64 + cl) as u64);
                        }
                        assert((c_off as int) + (cl as int) <= (hl as int));
                        if c_off == 0 {
                            if base_eq_via_step {
                                if cb_m != h_reg.base_node {
                                    assert(spec_eval_constraint(caller_nodes@, caller_steps@[bind.base_eq_step.unwrap() as int].out, env));
                                }
                            } else if let (SymNode::Const(v1), SymNode::Const(v2)) =
                                (caller_nodes@[cb_m as int], caller_nodes@[h_reg.base_node as int])
                            {
                                lemma_eval_const_node(caller_nodes@, cb_m as nat, v1, env);
                                lemma_eval_const_node(caller_nodes@, h_reg.base_node as nat, v2, env);
                            }
                            assert(cb == hb);
                        } else {
                            assert(cb == hb.wrapping_add(c_off_u64));
                            assert((hb as int) + (c_off as int) < (hb as int) + (hl as int));
                            assert((hb as int) + (c_off as int) <= (u64::MAX as int));
                        }
                    }
                };
            }
        }
        None => {
            let (Some(off_n), Some(nos), Some(bs)) = (bind.sub_off_node, bind.end_no_ovf_step, bind.end_bound_step) else {
                return false;
            };
            if (off_n as usize) >= caller_nodes.len()
                || (bind.sub_base_add_node as usize) >= caller_nodes.len()
                || (bind.sub_end_add_node as usize) >= caller_nodes.len()
                || (nos as usize) >= caller_steps.len()
                || (bs as usize) >= caller_steps.len()
            {
                return false;
            }
            if !check_step_proves_eq(caller_steps, bind.base_eq_step, cb_m, bind.sub_base_add_node) {
                return false;
            }
            let base_add_ok = match caller_nodes[bind.sub_base_add_node as usize] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                    (a == h_reg.base_node && b == off_n) || (a == off_n && b == h_reg.base_node),
                SymNode::AddrVal { base: Some(bn), index: Some(ixn), scale: 1, disp: 0, mask: u64::MAX } =>
                    (bn == h_reg.base_node && ixn == off_n) || (bn == off_n && ixn == h_reg.base_node),
                _ => false,
            };
            let end_add_ok = match caller_nodes[bind.sub_end_add_node as usize] {
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                    (a == off_n && b == cl_m) || (a == cl_m && b == off_n),
                _ => false,
            };
            let no_ovf_ok = match caller_steps[nos as usize].out {
                Constraint::NoOverflowAdd { a, b } => (a == off_n && b == cl_m) || (a == cl_m && b == off_n),
                _ => false,
            };
            let ule_ok = constraint_eq_exec(caller_steps[bs as usize].out, Constraint::Ule { a: bind.sub_end_add_node, b: h_reg.len_node });
            if !base_add_ok || !end_add_ok || !no_ovf_ok || !ule_ok {
                return false;
            }
            if let Some(ss) = bind.sub_stride_slot {
                let SymNode::Const(const_cl) = caller_nodes[cl_m as usize] else { return false; };
                if !check_stride_slot_at_off_node(caller_nodes, caller_num_vars, caller_steps, off_n, const_cl, ss) {
                    return false;
                }
            }
            proof {
                let csub = callee_nodes@.subrange(0, callee_len as int);
                let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                let nm = callee_node_map@.subrange(0, callee_len as int);
                assert forall|j: int| 0 <= j < callee_len implies
                    (#[trigger] nm[j] as nat) < caller_nodes@.len()
                    && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                by {
                    assert(csub[j] == callee_nodes@[j]);
                    assert(nm[j] == callee_node_map@[j]);
                };
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    implies spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env)
                by {
                    assert(caller_regions@[hr as int] == h_reg);
                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                    lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.base_node as nat);
                    lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                    lemma_eval_node_prefix(csub, callee_nodes@, c_reg.base_node as nat, env_cal);
                    lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, env_cal);
                    assert(nm[c_reg.base_node as int] == cb_m && nm[c_reg.len_node as int] == cl_m);
                    let cb = spec_eval_node(caller_nodes@, cb_m as nat, env);
                    let cl = spec_eval_node(caller_nodes@, cl_m as nat, env);
                    if cl != 0u64 {
                        let hb = spec_region_base(caller_nodes@, h_reg, env);
                        let hl = spec_region_len(caller_nodes@, h_reg, env);
                        let voff = spec_eval_node(caller_nodes@, off_n as nat, env);
                        assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);
                        if cb_m != bind.sub_base_add_node {
                            assert(spec_eval_constraint(caller_nodes@, caller_steps@[bind.base_eq_step.unwrap() as int].out, env));
                        }
                        match caller_nodes@[bind.sub_base_add_node as int] {
                            SymNode::AluVal { a: ba, b: bb, .. } => {
                                lemma_eval_alu_val_node(
                                    caller_nodes@, caller_num_vars as int, bind.sub_base_add_node as nat,
                                    AluOp::Add, Width::W64, ba, bb, false, env,
                                );
                                let x = spec_eval_node(caller_nodes@, ba as nat, env);
                                let y = spec_eval_node(caller_nodes@, bb as nat, env);
                                lemma_alu_w64_val_props(x, y);
                                assert(hb.wrapping_add(voff) == voff.wrapping_add(hb)) by (bit_vector);
                            }
                            SymNode::AddrVal { base: Some(bn), index: Some(ixn), .. } => {
                                lemma_eval_addr_val_node(
                                    caller_nodes@, caller_num_vars as int, bind.sub_base_add_node as nat,
                                    Some(bn), Some(ixn), 1, 0, u64::MAX, env,
                                );
                                let x = spec_eval_node(caller_nodes@, bn as nat, env);
                                let y = spec_eval_node(caller_nodes@, ixn as nat, env);
                                assert(y.wrapping_mul(1u64) == y);
                                assert((x.wrapping_add(y).wrapping_add(0u64) & 0xffff_ffff_ffff_ffffu64) == x.wrapping_add(y)) by (bit_vector);
                                assert(hb.wrapping_add(voff) == voff.wrapping_add(hb)) by (bit_vector);
                            }
                            _ => {}
                        }
                        if let SymNode::AluVal { a: ea, b: eb, .. } = caller_nodes@[bind.sub_end_add_node as int] {
                            lemma_eval_alu_val_node(
                                caller_nodes@, caller_num_vars as int, bind.sub_end_add_node as nat,
                                AluOp::Add, Width::W64, ea, eb, false, env,
                            );
                            let x = spec_eval_node(caller_nodes@, ea as nat, env);
                            let y = spec_eval_node(caller_nodes@, eb as nat, env);
                            lemma_alu_w64_val_props(x, y);
                            assert(voff.wrapping_add(cl) == cl.wrapping_add(voff)) by (bit_vector);
                        }
                        assert(spec_eval_constraint(caller_nodes@, caller_steps@[nos as int].out, env));
                        assert(spec_eval_constraint(caller_nodes@, caller_steps@[bs as int].out, env));
                        assert(voff.wrapping_add(cl) == (voff + cl) as u64);
                        assert((voff as int) + (cl as int) <= (hl as int));
                        assert((hb as int) + (voff as int) < (hb as int) + (hl as int));
                        assert((hb as int) + (voff as int) <= (u64::MAX as int));
                        assert(hb.wrapping_add(voff) == (hb + voff) as u64);
                        assert((cb as int) - (hb as int) == (voff as int));
                        if let Some(ss) = bind.sub_stride_slot {
                            if let SymNode::Const(const_cl) = caller_nodes@[cl_m as int] {
                                lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                            }
                        }
                    }
                };
            }
        }
    }

    // 2. Check `RegionDefault` compatibility (`spec_callee_bind_default_ok`).
    let c_uses_ov = region_uses_overrides_exec(c_reg.kind);
    let c_writable = region_is_writable_exec(c_reg.kind);
    if !c_uses_ov {
        // Non-override callee region (`ImageRdata`, `PublicRo`, `SecretRo`, `StackRetAddr`): non-writable -> `spec_callee_bind_default_ok` is vacuously `true`!
        return true;
    }

    match c_reg.default_class {
        RegionDefault::Secret => {
            if !c_writable || matches!(h_reg.default_class, RegionDefault::Secret) {
                return true;
            }
            let SymNode::Const(const_cl) = caller_nodes[cl_m as usize] else { return false; };
            match h_reg.default_class {
                RegionDefault::StridedPubPrefix { stride: hs, pub_prefix_len: hp } => {
                    if hs == 0 || const_cl > (hs as u64) {
                        return false;
                    }
                    let tail_ok = if let Some(c_off) = bind.const_sub_off {
                        let rem = c_off % hs;
                        hp <= rem && (rem as u64) + const_cl <= (hs as u64)
                    } else if let Some(ss) = bind.sub_stride_slot {
                        ss.stride == hs && (ss.start_off % hs) == 0 && hp <= ss.field_off && (ss.field_off as u64) + const_cl <= (hs as u64)
                    } else {
                        false
                    };
                    if !tail_ok {
                        return false;
                    }
                    proof {
                        let csub = callee_nodes@.subrange(0, callee_len as int);
                        let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                        let nm = callee_node_map@.subrange(0, callee_len as int);
                        assert forall|j: int| 0 <= j < callee_len implies
                            (#[trigger] nm[j] as nat) < caller_nodes@.len()
                            && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                        by {
                            assert(csub[j] == callee_nodes@[j]);
                            assert(nm[j] == callee_node_map@[j]);
                        };
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                            implies spec_callee_bind_default_ok(
                                caller_nodes@, caller_regions@, caller_ovs@.subrange(0, caller_ov_len as int), callee_nodes@, vs, c_reg, bind, env,
                            )
                        by {
                            assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env));
                            let env_cal = spec_subst_env(caller_nodes@, vs, env);
                            lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                            lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, env_cal);
                            assert(nm[c_reg.len_node as int] == cl_m);
                            lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                            let cb = spec_region_base(callee_nodes@, c_reg, env_cal);
                            let cl = spec_region_len(callee_nodes@, c_reg, env_cal);
                            let hb = spec_region_base(caller_nodes@, h_reg, env);
                            assert(cl == const_cl);
                            assert forall|co: int| 0 <= co && co < (cl as int) implies ({
                                let h_off = #[trigger] (((cb as int) - (hb as int)) + co);
                                !spec_region_default_is_pub(h_reg.default_class, h_off)
                            }) by {
                                let h_off = ((cb as int) - (hb as int)) + co;
                                if let Some(c_off) = bind.const_sub_off {
                                    let s = hs as int;
                                    let r = (c_off % hs) as int;
                                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(c_off as int, s);
                                    let q0 = (c_off as int) / s;
                                    assert(q0 >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(c_off as int, s); };
                                    vstd::arithmetic::mul::lemma_mul_is_commutative(s, q0);
                                    assert(h_off == q0 * s + (r + co));
                                    lemma_stride_slot_mod(q0, s, r + co);
                                } else if let Some(ss) = bind.sub_stride_slot {
                                    let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                        && (#[trigger] (q * (ss.stride as int)))
                                            == (cb as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int);
                                    assert(h_off == (ss.start_off as int) + q * (hs as int) + ((ss.field_off as int) + co));
                                    lemma_aligned_start_stride_mod(ss.start_off, q, hs, (ss.field_off as int) + co);
                                }
                            };
                        };
                    }
                    true
                }
                RegionDefault::StridedSecretRanges { stride: hs, num_ranges: hn, ranges: hr } => {
                    if hs == 0 || const_cl > (hs as u64) {
                        return false;
                    }
                    let tail_ok = if let Some(c_off) = bind.const_sub_off {
                        let rem = c_off % hs;
                        (rem as u64) + const_cl <= (hs as u64)
                            && check_range_inside_one_secret_range(hn, hr, rem as u64, (rem as u64) + const_cl)
                    } else if let Some(ss) = bind.sub_stride_slot {
                        ss.stride == hs
                            && (ss.start_off % hs) == 0
                            && (ss.field_off as u64) + const_cl <= (hs as u64)
                            && check_range_inside_one_secret_range(hn, hr, ss.field_off as u64, (ss.field_off as u64) + const_cl)
                    } else {
                        false
                    };
                    if !tail_ok {
                        return false;
                    }
                    proof {
                        let csub = callee_nodes@.subrange(0, callee_len as int);
                        let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                        let nm = callee_node_map@.subrange(0, callee_len as int);
                        assert forall|j: int| 0 <= j < callee_len implies
                            (#[trigger] nm[j] as nat) < caller_nodes@.len()
                            && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                        by {
                            assert(csub[j] == callee_nodes@[j]);
                            assert(nm[j] == callee_node_map@[j]);
                        };
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                            implies spec_callee_bind_default_ok(
                                caller_nodes@, caller_regions@, caller_ovs@.subrange(0, caller_ov_len as int), callee_nodes@, vs, c_reg, bind, env,
                            )
                        by {
                            assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env));
                            let env_cal = spec_subst_env(caller_nodes@, vs, env);
                            lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                            lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, env_cal);
                            assert(nm[c_reg.len_node as int] == cl_m);
                            lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                            let cb = spec_region_base(callee_nodes@, c_reg, env_cal);
                            let cl = spec_region_len(callee_nodes@, c_reg, env_cal);
                            let hb = spec_region_base(caller_nodes@, h_reg, env);
                            assert(cl == const_cl);
                            assert forall|co: int| 0 <= co && co < (cl as int) implies ({
                                let h_off = #[trigger] (((cb as int) - (hb as int)) + co);
                                !spec_region_default_is_pub(h_reg.default_class, h_off)
                            }) by {
                                let h_off = ((cb as int) - (hb as int)) + co;
                                if let Some(c_off) = bind.const_sub_off {
                                    let s = hs as int;
                                    let r = (c_off % hs) as int;
                                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(c_off as int, s);
                                    let q0 = (c_off as int) / s;
                                    assert(q0 >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(c_off as int, s); };
                                    vstd::arithmetic::mul::lemma_mul_is_commutative(s, q0);
                                    assert(h_off == q0 * s + (r + co));
                                    lemma_stride_slot_mod(q0, s, r + co);
                                    assert(h_off % s == r + co);
                                    lemma_range_inside_implies_in_secret_ranges(
                                        hn,
                                        hr,
                                        r,
                                        r + (const_cl as int),
                                        r + co,
                                    );
                                    assert(spec_in_secret_ranges(hn, hr, h_off % s));
                                } else if let Some(ss) = bind.sub_stride_slot {
                                    let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                        && (#[trigger] (q * (ss.stride as int)))
                                            == (cb as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int);
                                    assert(h_off == (ss.start_off as int) + q * (hs as int) + ((ss.field_off as int) + co));
                                    lemma_aligned_start_stride_mod(ss.start_off, q, hs, (ss.field_off as int) + co);
                                    let r = ss.field_off as int;
                                    assert(h_off % (hs as int) == r + co);
                                    lemma_range_inside_implies_in_secret_ranges(
                                        hn,
                                        hr,
                                        r,
                                        r + (const_cl as int),
                                        r + co,
                                    );
                                    assert(spec_in_secret_ranges(hn, hr, h_off % (hs as int)));
                                }
                            };
                        };
                    }
                    true
                }
                _ => false,
            }
        }
        RegionDefault::PubUnknown => {
            if region_is_pub_ro_exec(h_reg.kind)
                || (region_uses_overrides_exec(h_reg.kind) && matches!(h_reg.default_class, RegionDefault::PubUnknown))
            {
                return true;
            }
            if !region_uses_overrides_exec(h_reg.kind) {
                return false;
            }
            let SymNode::Const(const_cl) = caller_nodes[cl_m as usize] else { return false; };
            if let RegionDefault::StridedPubPrefix { stride: hs, pub_prefix_len: hp } = h_reg.default_class {
                let in_pref = if let Some(c_off) = bind.const_sub_off {
                    hs > 0 && const_cl <= (hp as u64) && ((c_off % hs) as u64) + const_cl <= (hp as u64)
                } else if let Some(ss) = bind.sub_stride_slot {
                    hs > 0 && ss.stride == hs && (ss.start_off % hs) == 0 && (ss.field_off as u64) + const_cl <= (hp as u64)
                } else {
                    false
                };
                if in_pref {
                    proof {
                        let csub = callee_nodes@.subrange(0, callee_len as int);
                        let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                        let nm = callee_node_map@.subrange(0, callee_len as int);
                        assert forall|j: int| 0 <= j < callee_len implies
                            (#[trigger] nm[j] as nat) < caller_nodes@.len()
                            && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                        by {
                            assert(csub[j] == callee_nodes@[j]);
                            assert(nm[j] == callee_node_map@[j]);
                        };
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                            implies spec_callee_bind_default_ok(
                                caller_nodes@, caller_regions@, caller_ovs@.subrange(0, caller_ov_len as int), callee_nodes@, vs, c_reg, bind, env,
                            )
                        by {
                            assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env));
                            let env_cal = spec_subst_env(caller_nodes@, vs, env);
                            lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                            lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, env_cal);
                            assert(nm[c_reg.len_node as int] == cl_m);
                            lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                            let cb = spec_region_base(callee_nodes@, c_reg, env_cal);
                            let cl = spec_region_len(callee_nodes@, c_reg, env_cal);
                            let hb = spec_region_base(caller_nodes@, h_reg, env);
                            assert(cl == const_cl);
                            assert forall|co: int| 0 <= co && co < (cl as int) implies ({
                                let h_off = #[trigger] (((cb as int) - (hb as int)) + co);
                                spec_region_default_is_pub(h_reg.default_class, h_off)
                            }) by {
                                let h_off = ((cb as int) - (hb as int)) + co;
                                if let Some(c_off) = bind.const_sub_off {
                                    let s = hs as int;
                                    let r = (c_off % hs) as int;
                                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(c_off as int, s);
                                    let q0 = (c_off as int) / s;
                                    assert(q0 >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(c_off as int, s); };
                                    vstd::arithmetic::mul::lemma_mul_is_commutative(s, q0);
                                    assert(h_off == q0 * s + (r + co));
                                    lemma_stride_slot_mod(q0, s, r + co);
                                } else if let Some(ss) = bind.sub_stride_slot {
                                    let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                        && (#[trigger] (q * (ss.stride as int)))
                                            == (cb as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int);
                                    assert(h_off == (ss.start_off as int) + q * (hs as int) + ((ss.field_off as int) + co));
                                    lemma_aligned_start_stride_mod(ss.start_off, q, hs, (ss.field_off as int) + co);
                                }
                            };
                        };
                    }
                    return true;
                }
            } else if let RegionDefault::StridedSecretRanges { stride: hs, num_ranges: hn, ranges: hr } = h_reg.default_class {
                let in_pub = if hs > 0 && const_cl <= (hs as u64) {
                    if let Some(c_off) = bind.const_sub_off {
                        let rem = c_off % hs;
                        (rem as u64) + const_cl <= (hs as u64)
                            && check_range_disjoint_secret_ranges(hn, hr, rem as u64, (rem as u64) + const_cl)
                    } else if let Some(ss) = bind.sub_stride_slot {
                        ss.stride == hs
                            && (ss.start_off % hs) == 0
                            && (ss.field_off as u64) + const_cl <= (hs as u64)
                            && check_range_disjoint_secret_ranges(hn, hr, ss.field_off as u64, (ss.field_off as u64) + const_cl)
                    } else {
                        false
                    }
                } else {
                    false
                };
                if in_pub {
                    proof {
                        let csub = callee_nodes@.subrange(0, callee_len as int);
                        let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                        let nm = callee_node_map@.subrange(0, callee_len as int);
                        assert forall|j: int| 0 <= j < callee_len implies
                            (#[trigger] nm[j] as nat) < caller_nodes@.len()
                            && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                        by {
                            assert(csub[j] == callee_nodes@[j]);
                            assert(nm[j] == callee_node_map@[j]);
                        };
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                            implies spec_callee_bind_default_ok(
                                caller_nodes@, caller_regions@, caller_ovs@.subrange(0, caller_ov_len as int), callee_nodes@, vs, c_reg, bind, env,
                            )
                        by {
                            assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env));
                            let env_cal = spec_subst_env(caller_nodes@, vs, env);
                            lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                            lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, env_cal);
                            assert(nm[c_reg.len_node as int] == cl_m);
                            lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                            let cb = spec_region_base(callee_nodes@, c_reg, env_cal);
                            let cl = spec_region_len(callee_nodes@, c_reg, env_cal);
                            let hb = spec_region_base(caller_nodes@, h_reg, env);
                            assert(cl == const_cl);
                            assert forall|co: int| 0 <= co && co < (cl as int) implies ({
                                let h_off = #[trigger] (((cb as int) - (hb as int)) + co);
                                spec_region_default_is_pub(h_reg.default_class, h_off)
                            }) by {
                                let h_off = ((cb as int) - (hb as int)) + co;
                                if let Some(c_off) = bind.const_sub_off {
                                    let s = hs as int;
                                    let r = (c_off % hs) as int;
                                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(c_off as int, s);
                                    let q0 = (c_off as int) / s;
                                    assert(q0 >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(c_off as int, s); };
                                    vstd::arithmetic::mul::lemma_mul_is_commutative(s, q0);
                                    assert(h_off == q0 * s + (r + co));
                                    lemma_stride_slot_mod(q0, s, r + co);
                                    assert(h_off % s == r + co);
                                    lemma_range_disjoint_implies_not_in_secret_ranges(
                                        hn,
                                        hr,
                                        r,
                                        r + (const_cl as int),
                                        r + co,
                                    );
                                    assert(!spec_in_secret_ranges(hn, hr, h_off % s));
                                } else if let Some(ss) = bind.sub_stride_slot {
                                    let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                        && (#[trigger] (q * (ss.stride as int)))
                                            == (cb as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int);
                                    assert(h_off == (ss.start_off as int) + q * (hs as int) + ((ss.field_off as int) + co));
                                    lemma_aligned_start_stride_mod(ss.start_off, q, hs, (ss.field_off as int) + co);
                                    let r = ss.field_off as int;
                                    assert(h_off % (hs as int) == r + co);
                                    lemma_range_disjoint_implies_not_in_secret_ranges(
                                        hn,
                                        hr,
                                        r,
                                        r + (const_cl as int),
                                        r + co,
                                    );
                                    assert(!spec_in_secret_ranges(hn, hr, h_off % (hs as int)));
                                }
                            };
                        };
                    }
                    return true;
                }
            }
            // Fallback for `PubUnknown` callee slice over constant-offset caller overrides (`const_cl <= 4096`):
            let Some(c_off) = bind.const_sub_off else { return false; };
            if const_cl > 4096 || (c_off as u64) + const_cl > (u32::MAX as u64) {
                return false;
            }
            let cl_usz = const_cl as usize;
            let mut k: usize = 0;
            while k < cl_usz
                invariant
                    0 <= k <= cl_usz,
                    cl_usz == const_cl as usize,
                    (c_off as u64) + const_cl <= (u32::MAX as u64),
                    caller_ov_len <= caller_ovs@.len(),
                    forall|j: int| 0 <= j < k ==> match #[trigger] spec_lookup_override_opt(
                        caller_ovs@.subrange(0, caller_ov_len as int),
                        bind.caller_region_idx,
                        (c_off as int) + j,
                    ) {
                        Some(ab) => spec_abs_byte_is_pub(ab),
                        None => false,
                    },
                decreases cl_usz - k,
            {
                let Some(ab) = lookup_override_opt_exec(caller_ovs, caller_ov_len, bind.caller_region_idx, c_off + (k as u32)) else {
                    return false;
                };
                if !check_abs_byte_is_pub(ab) {
                    return false;
                }
                k += 1;
            }
            proof {
                let csub = callee_nodes@.subrange(0, callee_len as int);
                let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                let nm = callee_node_map@.subrange(0, callee_len as int);
                assert forall|j: int| 0 <= j < callee_len implies
                    (#[trigger] nm[j] as nat) < caller_nodes@.len()
                    && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                by {
                    assert(csub[j] == callee_nodes@[j]);
                    assert(nm[j] == callee_node_map@[j]);
                };
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    implies spec_callee_bind_default_ok(
                        caller_nodes@, caller_regions@, caller_ovs@.subrange(0, caller_ov_len as int), callee_nodes@, vs, c_reg, bind, env,
                    )
                by {
                    assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env));
                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                    lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                    lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, env_cal);
                    assert(nm[c_reg.len_node as int] == cl_m);
                    lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                    let cb = spec_region_base(callee_nodes@, c_reg, env_cal);
                    let cl = spec_region_len(callee_nodes@, c_reg, env_cal);
                    let hb = spec_region_base(caller_nodes@, h_reg, env);
                    assert(cl == const_cl);
                    assert forall|co: int| 0 <= co && co < (cl as int) implies ({
                        let h_off = #[trigger] (((cb as int) - (hb as int)) + co);
                        match spec_lookup_override_opt(caller_ovs@.subrange(0, caller_ov_len as int), bind.caller_region_idx, h_off) {
                            Some(ab) => spec_abs_byte_is_pub(ab),
                            None => false,
                        }
                    }) by {
                        assert(((cb as int) - (hb as int)) + co == (c_off as int) + co);
                    };
                };
            }
            true
        }
        RegionDefault::StridedPubPrefix { stride: cs, pub_prefix_len: cp } => {
            if !c_writable
                && (region_is_pub_ro_exec(h_reg.kind)
                    || (region_uses_overrides_exec(h_reg.kind) && matches!(h_reg.default_class, RegionDefault::PubUnknown)))
            {
                return true;
            }
            if !region_uses_overrides_exec(h_reg.kind) {
                return false;
            }
            let RegionDefault::StridedPubPrefix { stride: hs, pub_prefix_len: hp } = h_reg.default_class else {
                return false;
            };
            if cs == 0 || cs != hs || cp > hp || (c_writable && cp != hp) {
                return false;
            }
            let aligned_ok = if let Some(c_off) = bind.const_sub_off {
                (c_off % cs) == 0
            } else if let Some(ss) = bind.sub_stride_slot {
                ss.stride == cs && (ss.start_off % cs) == 0 && ss.field_off == 0
            } else {
                false
            };
            if !aligned_ok {
                return false;
            }
            proof {
                let csub = callee_nodes@.subrange(0, callee_len as int);
                let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    implies spec_callee_bind_default_ok(
                        caller_nodes@, caller_regions@, caller_ovs@.subrange(0, caller_ov_len as int), callee_nodes@, vs, c_reg, bind, env,
                    )
                by {
                    assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env));
                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                    let cb = spec_region_base(callee_nodes@, c_reg, env_cal);
                    let cl = spec_region_len(callee_nodes@, c_reg, env_cal);
                    let hb = spec_region_base(caller_nodes@, h_reg, env);
                    assert forall|co: int| 0 <= co && co < (cl as int) implies ({
                        let h_off = #[trigger] (((cb as int) - (hb as int)) + co);
                        h_off >= 0 && (h_off % (cs as int)) == (co % (cs as int))
                    }) by {
                        let delta = (cb as int) - (hb as int);
                        assert(delta >= 0);
                        if let Some(c_off) = bind.const_sub_off {
                            assert(delta == c_off as int);
                            assert(delta % (cs as int) == 0);
                            lemma_mod_add_multiple_nonneg(delta, co, cs as int);
                        } else if let Some(ss) = bind.sub_stride_slot {
                            let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                && (#[trigger] (q * (ss.stride as int)))
                                    == (cb as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int);
                            assert(delta == (ss.start_off as int) + q * (cs as int));
                            lemma_aligned_start_stride_mod(ss.start_off, q, cs, 0);
                            assert(delta % (cs as int) == 0);
                            lemma_mod_add_multiple_nonneg(delta, co, cs as int);
                        }
                    };
                };
            }
            true
        }
        RegionDefault::StridedSecretRanges { stride: cs, .. } => {
            if !c_writable
                && (region_is_pub_ro_exec(h_reg.kind)
                    || (region_uses_overrides_exec(h_reg.kind) && matches!(h_reg.default_class, RegionDefault::PubUnknown)))
            {
                return true;
            }
            if !region_uses_overrides_exec(h_reg.kind)
                || cs == 0
                || !region_default_eq_exec(c_reg.default_class, h_reg.default_class)
            {
                return false;
            }
            let aligned_ok = if let Some(c_off) = bind.const_sub_off {
                (c_off % cs) == 0
            } else if let Some(ss) = bind.sub_stride_slot {
                ss.stride == cs && (ss.start_off % cs) == 0 && ss.field_off == 0
            } else {
                false
            };
            if !aligned_ok {
                return false;
            }
            proof {
                let csub = callee_nodes@.subrange(0, callee_len as int);
                let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    implies spec_callee_bind_default_ok(
                        caller_nodes@, caller_regions@, caller_ovs@.subrange(0, caller_ov_len as int), callee_nodes@, vs, c_reg, bind, env,
                    )
                by {
                    assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env));
                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                    let cb = spec_region_base(callee_nodes@, c_reg, env_cal);
                    let cl = spec_region_len(callee_nodes@, c_reg, env_cal);
                    let hb = spec_region_base(caller_nodes@, h_reg, env);
                    assert(c_reg.default_class == h_reg.default_class);
                    assert forall|co: int| 0 <= co && co < (cl as int) implies ({
                        let h_off = #[trigger] (((cb as int) - (hb as int)) + co);
                        h_off >= 0 && (h_off % (cs as int)) == (co % (cs as int))
                    }) by {
                        let delta = (cb as int) - (hb as int);
                        assert(delta >= 0);
                        if let Some(c_off) = bind.const_sub_off {
                            assert(delta == c_off as int);
                            assert(delta % (cs as int) == 0);
                            lemma_mod_add_multiple_nonneg(delta, co, cs as int);
                        } else if let Some(ss) = bind.sub_stride_slot {
                            let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                && (#[trigger] (q * (ss.stride as int)))
                                    == (cb as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int);
                            assert(delta == (ss.start_off as int) + q * (cs as int));
                            lemma_aligned_start_stride_mod(ss.start_off, q, cs, 0);
                            assert(delta % (cs as int) == 0);
                            lemma_mod_add_multiple_nonneg(delta, co, cs as int);
                        }
                    };
                };
            }
            true
        }
    }
}


/// Checks unconditional `Jmp` terminator (`EdgeCert`).

proof fn lemma_unreadable_scan_secret(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        !spec_region_addr_readable(nodes, regions, env, a),
    ensures
        spec_scan_region_byte(nodes, regions, overrides, env, a, idx) == SecByte::Secret,
    decreases regions.len() - idx,
{
    if idx < regions.len() {
        assert(!spec_region_contains(
            spec_region_base(nodes, regions[idx as int], env),
            spec_region_len(nodes, regions[idx as int], env),
            a,
        ));
        lemma_unreadable_scan_secret(nodes, regions, overrides, env, a, idx + 1);
    }
}

proof fn lemma_override_oob_u32_secret(
    ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
)
    requires
        off < 0 || off > (u32::MAX as int),
    ensures
        spec_lookup_override_abs(ovs, r_idx, off) == AbsByte::Secret,
{
    lemma_lookup_override_in_seq(ovs, r_idx, off);
}

pub(crate) fn check_callee_entry_regs(
    callee_nodes: &[SymNode],
    callee_len: usize,
    callee_num_vars: u16,
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    var_subst: &[u16],
    node_map: &[u16],
    steps: &[VerifiedStep],
    callee_regs: &[AbsByte; 128],
    caller_regs: &[AbsByte; 128],
    eq_steps: &[Option<u16>; 128],
) -> (ok: bool)
    requires
        callee_len <= callee_nodes@.len(),
        spec_nodes_wf(callee_nodes@.subrange(0, callee_len as int), callee_num_vars as int),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        callee_len <= node_map@.len(),
        (callee_num_vars as nat) <= var_subst@.len(),
        forall|j: int| 0 <= j < callee_len ==>
            (#[trigger] node_map@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee_nodes@[j],
                j,
                caller_nodes@,
                var_subst@.subrange(0, callee_num_vars as int),
                node_map@.subrange(0, callee_len as int),
            ),
        spec_abs_regs_wf(callee_regs@, callee_len as int),
        spec_abs_regs_wf(caller_regs@, caller_nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv, caller_param_env: Seq<u8>, s_m: SpecConcreteState, i: int|
            spec_steps_hold_prefix(caller_nodes@, steps@, steps@.len() as int, env)
                && s_m.regs.len() == 128
                && 0 <= i < 128
                && #[trigger] sec_byte_matches(
                    spec_instantiate_regs(caller_nodes@, caller_regs@, env)[i],
                    caller_param_env,
                    s_m.regs[i],
                )
            ==> sec_byte_matches(
                spec_instantiate_regs(
                    callee_nodes@,
                    callee_regs@,
                    spec_subst_env(caller_nodes@, var_subst@.subrange(0, callee_num_vars as int), env),
                )[i],
                s_m.regs,
                s_m.regs[i],
            ),
{
    let mut i: usize = 0;
    while i < 128
        invariant
            0 <= i <= 128,
            callee_len <= callee_nodes@.len(),
            spec_nodes_wf(callee_nodes@.subrange(0, callee_len as int), callee_num_vars as int),
            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
            callee_len <= node_map@.len(),
            (callee_num_vars as nat) <= var_subst@.len(),
            forall|j: int| 0 <= j < callee_len ==>
                (#[trigger] node_map@[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(
                    callee_nodes@[j],
                    j,
                    caller_nodes@,
                    var_subst@.subrange(0, callee_num_vars as int),
                    node_map@.subrange(0, callee_len as int),
                ),
            spec_abs_regs_wf(callee_regs@, callee_len as int),
            spec_abs_regs_wf(caller_regs@, caller_nodes@.len() as int),
            forall|env: PubEnv, caller_param_env: Seq<u8>, s_m: SpecConcreteState, k: int|
                spec_steps_hold_prefix(caller_nodes@, steps@, steps@.len() as int, env)
                    && s_m.regs.len() == 128
                    && 0 <= k < i
                    && #[trigger] sec_byte_matches(
                        spec_instantiate_byte(caller_nodes@, caller_regs@[k], env),
                        caller_param_env,
                        s_m.regs[k],
                    )
                ==> sec_byte_matches(
                    spec_instantiate_byte(
                        callee_nodes@,
                        callee_regs@[k],
                        spec_subst_env(caller_nodes@, var_subst@.subrange(0, callee_num_vars as int), env),
                    ),
                    s_m.regs,
                    s_m.regs[k],
                ),
        decreases 128 - i,
    {
        let cb = callee_regs[i];
        let hb = caller_regs[i];
        proof {
            assert(spec_abs_byte_wf(callee_regs@[i as int], callee_len as int));
            assert(spec_abs_byte_wf(caller_regs@[i as int], caller_nodes@.len() as int));
        }
        match cb {
            AbsByte::Secret => {}
            AbsByte::Param(slot) => {
                if slot != (i as u8) {
                    return false;
                }
            }
            AbsByte::CallerXmm(_) => return false,
            AbsByte::Const(_) | AbsByte::PubExpr { .. } => {
                if !check_abs_byte_embed_subsumes(
                    callee_nodes,
                    callee_len,
                    callee_num_vars,
                    caller_nodes,
                    caller_num_vars,
                    var_subst,
                    node_map,
                    steps,
                    cb,
                    hb,
                    eq_steps[i],
                ) {
                    return false;
                }
                proof {
                    let vs = var_subst@.subrange(0, callee_num_vars as int);
                    assert forall|env: PubEnv, caller_param_env: Seq<u8>, s_m: SpecConcreteState|
                        spec_steps_hold_prefix(caller_nodes@, steps@, steps@.len() as int, env)
                            && s_m.regs.len() == 128
                            && #[trigger] sec_byte_matches(
                                spec_instantiate_byte(caller_nodes@, hb, env),
                                caller_param_env,
                                s_m.regs[i as int],
                            )
                        implies sec_byte_matches(
                            spec_instantiate_byte(callee_nodes@, cb, spec_subst_env(caller_nodes@, vs, env)),
                            s_m.regs,
                            s_m.regs[i as int],
                        )
                    by {
                        let env_cal = spec_subst_env(caller_nodes@, vs, env);
                        let sc_cal = spec_instantiate_byte(callee_nodes@, cb, env_cal);
                        let sc_caller = spec_instantiate_byte(caller_nodes@, hb, env);
                        assert(sec_byte_subsumes(sc_cal, sc_caller));
                        assert(matches!(sc_cal, SecByte::Public(_)));
                    };
                }
            }
        }
        i += 1;
    }
    true
}

pub(crate) fn check_callee_entry_overrides(
    callee_nodes: &[SymNode],
    callee_len: usize,
    callee_num_vars: u16,
    callee_regions: &[MemRegionSpec],
    callee_entry_ovs: &[TrackedMemByte],
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_regions: &[MemRegionSpec],
    var_subst: &[u16],
    node_map: &[u16],
    steps: &[VerifiedStep],
    binds: &[CalleeRegionBind],
    caller_ovs: &[TrackedMemByte],
    caller_ov_len: usize,
    ov_eq_steps: &[Option<u16>],
) -> (ok: bool)
    requires
        callee_len <= callee_nodes@.len(),
        spec_nodes_wf(callee_nodes@.subrange(0, callee_len as int), callee_num_vars as int),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        spec_regions_wf(callee_regions@, callee_len as int),
        spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
        binds@.len() == callee_regions@.len(),
        forall|cr: int| 0 <= cr < binds@.len() ==> ((#[trigger] binds@[cr]).caller_region_idx as int) < caller_regions@.len(),
        callee_len <= node_map@.len(),
        (callee_num_vars as nat) <= var_subst@.len(),
        forall|j: int| 0 <= j < callee_len ==>
            (#[trigger] node_map@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee_nodes@[j],
                j,
                caller_nodes@,
                var_subst@.subrange(0, callee_num_vars as int),
                node_map@.subrange(0, callee_len as int),
            ),
        spec_overrides_wf(callee_entry_ovs@, callee_regions@.len() as int, callee_len as int),
        caller_ov_len <= caller_ovs@.len(),
        spec_overrides_wf(caller_ovs@.subrange(0, caller_ov_len as int), caller_regions@.len() as int, caller_nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv, cr: u8, off: int|
            #![trigger
                spec_steps_hold_prefix(caller_nodes@, steps@, steps@.len() as int, env),
                spec_lookup_override_opt(callee_entry_ovs@, cr, off)
            ]
            spec_steps_hold_prefix(caller_nodes@, steps@, steps@.len() as int, env)
                && (cr as int) < callee_regions@.len()
                && spec_lookup_override_opt(callee_entry_ovs@, cr, off).is_some()
            ==> ({
                let cal_ab = spec_lookup_override_opt(callee_entry_ovs@, cr, off).unwrap();
                let vs = var_subst@.subrange(0, callee_num_vars as int);
                let cal_sb = spec_instantiate_byte(
                    callee_nodes@,
                    cal_ab,
                    spec_subst_env(caller_nodes@, vs, env),
                );
                let bind = binds@[cr as int];
                let hr = bind.caller_region_idx;
                cal_sb == SecByte::Secret
                    || (matches!(cal_sb, SecByte::Public(_))
                        && spec_region_uses_overrides(caller_regions@[hr as int].kind)
                        && bind.const_sub_off.is_some()
                        && match spec_lookup_override_opt(
                            caller_ovs@.subrange(0, caller_ov_len as int),
                            hr,
                            (bind.const_sub_off.unwrap() as int) + off,
                        ) {
                            Some(src_ab) => sec_byte_subsumes(
                                cal_sb,
                                spec_instantiate_byte(caller_nodes@, src_ab, env),
                            ),
                            None => false,
                        })
            }),
{
    if ov_eq_steps.len() != callee_entry_ovs.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < callee_entry_ovs.len()
        invariant
            0 <= i <= callee_entry_ovs@.len(),
            ov_eq_steps@.len() == callee_entry_ovs@.len(),
            binds@.len() == callee_regions@.len(),
            caller_ov_len <= caller_ovs@.len(),
            callee_len <= callee_nodes@.len(),
            callee_len <= node_map@.len(),
            (callee_num_vars as nat) <= var_subst@.len(),
            spec_nodes_wf(callee_nodes@.subrange(0, callee_len as int), callee_num_vars as int),
            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
            spec_overrides_wf(callee_entry_ovs@, callee_regions@.len() as int, callee_len as int),
            spec_overrides_wf(caller_ovs@.subrange(0, caller_ov_len as int), caller_regions@.len() as int, caller_nodes@.len() as int),
            forall|cr: int| 0 <= cr < binds@.len() ==> ((#[trigger] binds@[cr]).caller_region_idx as int) < caller_regions@.len(),
            forall|j: int| 0 <= j < callee_len ==>
                (#[trigger] node_map@[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(
                    callee_nodes@[j],
                    j,
                    caller_nodes@,
                    var_subst@.subrange(0, callee_num_vars as int),
                    node_map@.subrange(0, callee_len as int),
                ),
            forall|env: PubEnv, k: int|
                spec_steps_hold_prefix(caller_nodes@, steps@, steps@.len() as int, env)
                    && 0 <= k < i
                ==> ({
                    let dov = callee_entry_ovs@[k];
                    let cal_sb = #[trigger] spec_instantiate_byte(
                        callee_nodes@,
                        callee_entry_ovs@[k].val,
                        spec_subst_env(caller_nodes@, var_subst@.subrange(0, callee_num_vars as int), env),
                    );
                    let bind = binds@[dov.region_idx as int];
                    let hr = bind.caller_region_idx;
                    cal_sb == SecByte::Secret
                        || (matches!(cal_sb, SecByte::Public(_))
                            && spec_region_uses_overrides(caller_regions@[hr as int].kind)
                            && bind.const_sub_off.is_some()
                            && match spec_lookup_override_opt(
                                caller_ovs@.subrange(0, caller_ov_len as int),
                                hr,
                                (bind.const_sub_off.unwrap() as int) + (dov.off as int),
                            ) {
                                Some(src_ab) => sec_byte_subsumes(
                                    cal_sb,
                                    spec_instantiate_byte(caller_nodes@, src_ab, env),
                                ),
                                None => false,
                            })
                }),
        decreases callee_entry_ovs@.len() - i,
    {
        let dov = callee_entry_ovs[i];
        proof {
            assert(spec_override_wf(callee_entry_ovs@[i as int], callee_regions@.len() as int, callee_len as int));
        }
        if matches!(dov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_)) {
            return false;
        }
        if !matches!(dov.val, AbsByte::Secret) {
            let bind = binds[dov.region_idx as usize];
            let hr = bind.caller_region_idx;
            if !region_uses_overrides_exec(caller_regions[hr as usize].kind) {
                return false;
            }
            let Some(base_off) = bind.const_sub_off else { return false; };
            let tot_u64 = (base_off as u64) + (dov.off as u64);
            if tot_u64 > (u32::MAX as u64) {
                return false;
            }
            let Some(src_val) = lookup_override_opt_exec(caller_ovs, caller_ov_len, hr, tot_u64 as u32) else {
                return false;
            };
            proof {
                lemma_lookup_override_some_in_seq(
                    caller_ovs@.subrange(0, caller_ov_len as int),
                    hr,
                    tot_u64 as int,
                    src_val,
                );
                let oi = choose|oi: int| 0 <= oi < caller_ov_len as int
                    && (#[trigger] caller_ovs@.subrange(0, caller_ov_len as int)[oi]).region_idx == hr
                    && (caller_ovs@.subrange(0, caller_ov_len as int)[oi].off as int) == (tot_u64 as int)
                    && caller_ovs@.subrange(0, caller_ov_len as int)[oi].val == src_val;
                assert(spec_override_wf(caller_ovs@.subrange(0, caller_ov_len as int)[oi], caller_regions@.len() as int, caller_nodes@.len() as int));
            }
            if !check_abs_byte_embed_subsumes(
                callee_nodes,
                callee_len,
                callee_num_vars,
                caller_nodes,
                caller_num_vars,
                var_subst,
                node_map,
                steps,
                dov.val,
                src_val,
                ov_eq_steps[i],
            ) {
                return false;
            }
        }
        i += 1;
    }

    proof {
        assert forall|env: PubEnv, cr: u8, off: int|
            #![trigger
                spec_steps_hold_prefix(caller_nodes@, steps@, steps@.len() as int, env),
                spec_lookup_override_opt(callee_entry_ovs@, cr, off)
            ]
            spec_steps_hold_prefix(caller_nodes@, steps@, steps@.len() as int, env)
                && (cr as int) < callee_regions@.len()
                && spec_lookup_override_opt(callee_entry_ovs@, cr, off).is_some()
            implies ({
                let cal_ab = spec_lookup_override_opt(callee_entry_ovs@, cr, off).unwrap();
                let vs = var_subst@.subrange(0, callee_num_vars as int);
                let cal_sb = spec_instantiate_byte(
                    callee_nodes@,
                    cal_ab,
                    spec_subst_env(caller_nodes@, vs, env),
                );
                let bind = binds@[cr as int];
                let hr = bind.caller_region_idx;
                cal_sb == SecByte::Secret
                    || (matches!(cal_sb, SecByte::Public(_))
                        && spec_region_uses_overrides(caller_regions@[hr as int].kind)
                        && bind.const_sub_off.is_some()
                        && match spec_lookup_override_opt(
                            caller_ovs@.subrange(0, caller_ov_len as int),
                            hr,
                            (bind.const_sub_off.unwrap() as int) + off,
                        ) {
                            Some(src_ab) => sec_byte_subsumes(
                                cal_sb,
                                spec_instantiate_byte(caller_nodes@, src_ab, env),
                            ),
                            None => false,
                        })
            })
        by {
            let cal_ab = spec_lookup_override_opt(callee_entry_ovs@, cr, off).unwrap();
            lemma_lookup_override_some_in_seq(callee_entry_ovs@, cr, off, cal_ab);
            let k = choose|k: int| 0 <= k < callee_entry_ovs@.len()
                && (#[trigger] callee_entry_ovs@[k]).region_idx == cr
                && (callee_entry_ovs@[k].off as int) == off
                && callee_entry_ovs@[k].val == cal_ab;
            assert(callee_entry_ovs@[k].region_idx == cr);
        };
    }
    true
}

#[verifier::opaque]
spec fn spec_slot_byte_idx(k_b: int) -> bool {
    true
}

proof fn lemma_slot_byte_idx(k_b: int)
    ensures
        spec_slot_byte_idx(k_b),
{
    reveal(spec_slot_byte_idx);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn find_matching_caller_inv_exec(
    func: &FuncCert<'_>,
    callee: &FuncCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    cc: &CallCert<'_>,
    c_inv: RegionValInv,
    hr: u8,
) -> (found_hi: Option<usize>)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        spec_func_wf(*callee, rdata_base, rdata@),
        cc.region_binds@.len() == callee.regions@.len(),
        (callee.entry_func_node_len as usize) <= cc.callee_node_map@.len(),
        forall|cr: int| 0 <= cr < cc.region_binds@.len() ==>
            ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len(),
        c_inv.stride > 0,
        c_inv.start_off <= c_inv.end_off,
        match c_inv.kind {
            RegionValInvKind::WordRange { .. } => true,
            RegionValInvKind::PtrInRegion { target_region, .. } => (target_region as int) < callee.regions@.len(),
        },
    ensures
        match found_hi {
            None => true,
            Some(idx) => idx < func.region_invs@.len() && ({
                let h_inv = func.region_invs@[idx as int];
                h_inv.region_idx == hr
                    && h_inv.stride == c_inv.stride
                    && h_inv.field_off == c_inv.field_off
                    && h_inv.start_off <= c_inv.start_off
                    && c_inv.end_off <= h_inv.end_off
                    && (((c_inv.start_off as int) - (h_inv.start_off as int)) % (h_inv.stride as int)) == 0
                    && match (c_inv.kind, h_inv.kind) {
                        (RegionValInvKind::WordRange { width: cw, lo: clo, hi: chi },
                         RegionValInvKind::WordRange { width: hw, lo: hlo, hi: hhi }) =>
                            cw == hw && clo <= hlo && hhi <= chi,
                        (RegionValInvKind::PtrInRegion { target_region: ct, min_rem_len: cm, .. },
                         RegionValInvKind::PtrInRegion { target_region: ht, min_rem_len: hm, .. }) =>
                            cc.region_binds@[ct as int].caller_region_idx == ht
                            && cc.region_binds@[ct as int].const_sub_off == Some(0u32)
                            && cc.callee_node_map@[callee.regions@[ct as int].base_node as int] == func.regions@[ht as int].base_node
                            && cc.callee_node_map@[callee.regions@[ct as int].len_node as int] == func.regions@[ht as int].len_node
                            && cm <= hm,
                        _ => false,
                    }
            }),
        },
{
    let cal_efn = callee.entry_func_node_len as usize;
    let mut hi: usize = 0;
    while hi < func.region_invs.len()
        invariant
            0 <= hi <= func.region_invs@.len(),
            spec_func_wf(*func, rdata_base, rdata@),
            spec_func_wf(*callee, rdata_base, rdata@),
            cc.region_binds@.len() == callee.regions@.len(),
            cal_efn == callee.entry_func_node_len as usize,
            cal_efn <= cc.callee_node_map@.len(),
            forall|cr: int| 0 <= cr < cc.region_binds@.len() ==>
                ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len(),
            c_inv.stride > 0,
            c_inv.start_off <= c_inv.end_off,
            match c_inv.kind {
                RegionValInvKind::WordRange { .. } => true,
                RegionValInvKind::PtrInRegion { target_region, .. } => (target_region as int) < callee.regions@.len(),
            },
        decreases func.region_invs@.len() - hi,
    {
        let h_inv = func.region_invs[hi];
        proof {
            assert(spec_region_inv_wf(h_inv, func.regions@, func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.precond_steps@));
        }
        if h_inv.region_idx == hr
            && h_inv.stride == c_inv.stride
            && h_inv.field_off == c_inv.field_off
            && h_inv.start_off <= c_inv.start_off
            && c_inv.end_off <= h_inv.end_off
            && ((c_inv.start_off - h_inv.start_off) % h_inv.stride) == 0
        {
            let kind_ok = match (c_inv.kind, h_inv.kind) {
                (RegionValInvKind::WordRange { width: cw, lo: clo, hi: chi },
                 RegionValInvKind::WordRange { width: hw, lo: hlo, hi: hhi }) =>
                    width_eq_exec(cw, hw) && clo <= hlo && hhi <= chi,
                (RegionValInvKind::PtrInRegion { target_region: ct, min_rem_len: cm, .. },
                 RegionValInvKind::PtrInRegion { target_region: ht, min_rem_len: hm, .. }) => {
                    let tbind = cc.region_binds[ct as usize];
                    proof {
                        assert(spec_region_wf(callee.regions@[ct as int], cal_efn as int));
                        assert(spec_region_wf(func.regions@[ht as int], func.entry_func_node_len as int));
                    }
                    let tb_m = cc.callee_node_map[callee.regions[ct as usize].base_node as usize];
                    let tl_m = cc.callee_node_map[callee.regions[ct as usize].len_node as usize];
                    tbind.caller_region_idx == ht
                        && tbind.const_sub_off == Some(0u32)
                        && tb_m == func.regions[ht as usize].base_node
                        && tl_m == func.regions[ht as usize].len_node
                        && cm <= hm
                }
                _ => false,
            };
            if kind_ok {
                return Some(hi);
            }
        }
        hi += 1;
    }
    None
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub(crate) fn check_call_entry_region_invs_exec(
    func: &FuncCert<'_>,
    callee: &FuncCert<'_>,
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    cc: &CallCert<'_>,
) -> (ok: bool)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        (func.entry_func_node_len as nat) <= caller_nodes@.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] caller_nodes@[i] == func.func_nodes@[i],
        cc.region_binds@.len() == callee.regions@.len(),
        (callee.entry_func_node_len as usize) <= cc.callee_node_map@.len(),
        (callee.num_func_vars as nat) <= cc.callee_var_subst@.len(),
        forall|j: int| 0 <= j < (callee.entry_func_node_len as int) ==>
            (#[trigger] cc.callee_node_map@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee.func_nodes@[j],
                j,
                caller_nodes@,
                cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                cc.callee_node_map@.subrange(0, callee.entry_func_node_len as int),
            ),
        forall|cr: int| 0 <= cr < cc.region_binds@.len() ==>
            ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len(),
        forall|env: PubEnv, cr: int|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                && 0 <= cr < callee.regions@.len()
            ==> spec_callee_bind_geom_ok(
                caller_nodes@,
                func.regions@,
                callee.func_nodes@,
                cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                #[trigger] callee.regions@[cr],
                cc.region_binds@[cr],
                env,
            ),
    ensures
        ok ==> (forall|env: PubEnv, s_m: SpecConcreteState|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                && #[trigger] spec_region_invs_hold(caller_nodes@, func.regions@, func.region_invs@, env, s_m)
            ==> spec_func_region_invs_hold(
                *callee,
                spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env),
                s_m,
            )),
{
    let cal_efn = callee.entry_func_node_len as usize;
    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, caller_nodes@.len() as int);
    }
    let mut ci: usize = 0;
    while ci < callee.region_invs.len()
        invariant
            0 <= ci <= callee.region_invs@.len(),
            cal_efn == callee.entry_func_node_len as usize,
            spec_func_wf(*func, rdata_base, rdata@),
            spec_func_wf(*callee, rdata_base, rdata@),
            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
            spec_regions_wf(func.regions@, caller_nodes@.len() as int),
            (func.entry_func_node_len as nat) <= caller_nodes@.len(),
            forall|m: int| 0 <= m < (func.entry_func_node_len as int) ==> #[trigger] caller_nodes@[m] == func.func_nodes@[m],
            cc.region_binds@.len() == callee.regions@.len(),
            cal_efn <= cc.callee_node_map@.len(),
            (callee.num_func_vars as nat) <= cc.callee_var_subst@.len(),
            forall|j: int| 0 <= j < (cal_efn as int) ==>
                (#[trigger] cc.callee_node_map@[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(
                    callee.func_nodes@[j],
                    j,
                    caller_nodes@,
                    cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                    cc.callee_node_map@.subrange(0, cal_efn as int),
                ),
            forall|cr: int| 0 <= cr < cc.region_binds@.len() ==>
                ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len(),
            forall|env: PubEnv, cr: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                    && 0 <= cr < callee.regions@.len()
                ==> spec_callee_bind_geom_ok(
                    caller_nodes@,
                    func.regions@,
                    callee.func_nodes@,
                    cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                    #[trigger] callee.regions@[cr],
                    cc.region_binds@[cr],
                    env,
                ),
            forall|env: PubEnv, s_m: SpecConcreteState, k: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                    && #[trigger] spec_region_invs_hold(caller_nodes@, func.regions@, func.region_invs@, env, s_m)
                    && 0 <= k < ci
                ==> #[trigger] spec_single_region_inv_holds(
                    callee.func_nodes@,
                    callee.regions@,
                    callee.region_invs@[k],
                    spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env),
                    s_m,
                ),
        decreases callee.region_invs@.len() - ci,
    {
        let c_inv = callee.region_invs[ci];
        proof {
            assert(spec_region_inv_wf(c_inv, callee.regions@, callee.func_nodes@.subrange(0, cal_efn as int), callee.precond_steps@));
        }
        let cr = c_inv.region_idx as usize;
        let bind = cc.region_binds[cr];
        let hr = bind.caller_region_idx;
        if let Some(c_off) = bind.const_sub_off {
            if c_off > (u32::MAX - 8u32) - c_inv.end_off {
                return false;
            }
            if c_off != 0u32 && !matches!(c_inv.kind, RegionValInvKind::WordRange { .. }) {
                return false;
            }
            let c_inv_shifted = RegionValInv {
                region_idx: c_inv.region_idx,
                start_off: c_inv.start_off + c_off,
                end_off: c_inv.end_off + c_off,
                stride: c_inv.stride,
                field_off: c_inv.field_off,
                kind: c_inv.kind,
            };
            let Some(m_hi) = find_matching_caller_inv_exec(func, callee, rdata_base, rdata, cc, c_inv_shifted, hr) else {
                return false;
            };
            proof {
                let h_inv = func.region_invs@[m_hi as int];
                assert(spec_region_inv_wf(h_inv, func.regions@, func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.precond_steps@));
                let csub = callee.func_nodes@.subrange(0, cal_efn as int);
                let vs = cc.callee_var_subst@.subrange(0, callee.num_func_vars as int);
                let nm = cc.callee_node_map@.subrange(0, cal_efn as int);
                assert forall|j: int| 0 <= j < (cal_efn as int) implies
                    (#[trigger] nm[j] as nat) < caller_nodes@.len()
                    && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                by {
                    assert(csub[j] == callee.func_nodes@[j]);
                    assert(nm[j] == cc.callee_node_map@[j]);
                };
                assert forall|env: PubEnv, s_m: SpecConcreteState|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                        && #[trigger] spec_region_invs_hold(caller_nodes@, func.regions@, func.region_invs@, env, s_m)
                    implies #[trigger] spec_single_region_inv_holds(
                        callee.func_nodes@, callee.regions@, c_inv, spec_subst_env(caller_nodes@, vs, env), s_m,
                    )
                by {
                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                    assert(spec_single_region_inv_holds(caller_nodes@, func.regions@, h_inv, env, s_m));
                    assert(spec_callee_bind_geom_ok(caller_nodes@, func.regions@, callee.func_nodes@, vs, callee.regions@[cr as int], bind, env));
                    let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr as int], env_cal);
                    let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr as int], env_cal);
                    let hb = spec_region_base(caller_nodes@, func.regions@[hr as int], env);
                    let hl = spec_region_len(caller_nodes@, func.regions@[hr as int], env);
                    assert forall|off: int| #[trigger] spec_inv_slot_active(c_inv, cl, off) implies
                        spec_inv_value_ok(
                            callee.func_nodes@, callee.regions@, c_inv, env_cal,
                            spec_post_mem_word_concrete(s_m.mem, (cb + off) as u64, c_inv.spec_width()),
                        )
                    by {
                        assert(cl > 0u64);
                        assert((cb as int) == (hb as int) + (c_off as int));
                        assert((c_off as int) + (cl as int) <= (hl as int));
                        let off_h = (c_off as int) + off;
                        assert(((cb + off) as u64) == ((hb + off_h) as u64));
                        let delta = (c_inv_shifted.start_off - h_inv.start_off) as int;
                        assert(off_h - (h_inv.start_off as int) == delta + (off - (c_inv.start_off as int)));
                        lemma_mod_add_multiple_nonneg(delta, off - (c_inv.start_off as int), h_inv.stride as int);
                        assert(spec_inv_slot_active(h_inv, hl, off_h));
                        assert(c_inv.spec_width() == h_inv.spec_width());
                        if let (RegionValInvKind::PtrInRegion { target_region: ct, .. },
                                RegionValInvKind::PtrInRegion { target_region: ht, .. }) = (c_inv.kind, h_inv.kind)
                        {
                            let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
                            assert(spec_region_wf(func.regions@[ht as int], func.entry_func_node_len as int));
                            lemma_eval_node_prefix(entry_fn, caller_nodes@, func.regions@[ht as int].base_node as nat, env);
                            lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.regions@[ht as int].base_node as nat, env);
                            lemma_eval_node_prefix(entry_fn, caller_nodes@, func.regions@[ht as int].len_node as nat, env);
                            lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.regions@[ht as int].len_node as nat, env);
                            let tbase_c = callee.regions@[ct as int].base_node;
                            let tlen_c = callee.regions@[ct as int].len_node;
                            assert(spec_region_wf(callee.regions@[ct as int], cal_efn as int));
                            lemma_node_embedding_sound(csub, cal_efn as nat, callee.num_func_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, tbase_c as nat);
                            lemma_eval_node_prefix(csub, callee.func_nodes@, tbase_c as nat, env_cal);
                            assert(nm[tbase_c as int] == func.regions@[ht as int].base_node);
                            lemma_node_embedding_sound(csub, cal_efn as nat, callee.num_func_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, tlen_c as nat);
                            lemma_eval_node_prefix(csub, callee.func_nodes@, tlen_c as nat, env_cal);
                            assert(nm[tlen_c as int] == func.regions@[ht as int].len_node);
                            assert(spec_region_base(callee.func_nodes@, callee.regions@[ct as int], env_cal)
                                == spec_region_base(caller_nodes@, func.regions@[ht as int], env));
                            assert(spec_region_len(callee.func_nodes@, callee.regions@[ct as int], env_cal)
                                == spec_region_len(caller_nodes@, func.regions@[ht as int], env));
                        }
                    };
                };
            }
        } else if let Some(ss) = bind.sub_stride_slot {
            if ss.field_off != 0u32 || ss.stride == 0u32 || c_inv.start_off != 0u32 || c_inv.stride != ss.stride || c_inv.end_off != ss.stride {
                return false;
            }
            let RegionValInvKind::WordRange { width: cw, lo: clo, hi: chi } = c_inv.kind else {
                return false;
            };
            proof {
                assert(c_inv.stride > 0);
                assert((ss.max_count as u128) * (ss.stride as u128) <= 0xffff_ffffu128 * 0xffff_ffffu128)
                    by (nonlinear_arith)
                    requires ss.max_count <= 0xffff_ffffu32, ss.stride <= 0xffff_ffffu32;
            }
            let end_span: u128 = (ss.start_off as u128) + (ss.max_count as u128) * (ss.stride as u128);
            let mut found_hi: Option<usize> = None;
            let mut hi: usize = 0;
            while hi < func.region_invs.len()
                invariant
                    0 <= hi <= func.region_invs@.len(),
                    ss.stride > 0,
                    spec_func_wf(*func, rdata_base, rdata@),
                    found_hi.is_some() ==> ({
                        let idx = found_hi.unwrap();
                        idx < func.region_invs@.len() && ({
                            let h_inv = func.region_invs@[idx as int];
                            h_inv.region_idx == hr
                                && h_inv.stride == ss.stride
                                && h_inv.field_off == c_inv.field_off
                                && h_inv.start_off <= ss.start_off
                                && end_span <= (h_inv.end_off as u128)
                                && (((ss.start_off as int) - (h_inv.start_off as int)) % (ss.stride as int)) == 0
                                && match h_inv.kind {
                                    RegionValInvKind::WordRange { width: hw, lo: hlo, hi: hhi } =>
                                        cw == hw && clo <= hlo && hhi <= chi,
                                    _ => false,
                                }
                        })
                    }),
                decreases func.region_invs@.len() - hi,
            {
                let h_inv = func.region_invs[hi];
                if h_inv.region_idx == hr
                    && h_inv.stride == ss.stride
                    && h_inv.field_off == c_inv.field_off
                    && h_inv.start_off <= ss.start_off
                    && end_span <= (h_inv.end_off as u128)
                    && ((ss.start_off - h_inv.start_off) % ss.stride) == 0
                {
                    if let RegionValInvKind::WordRange { width: hw, lo: hlo, hi: hhi } = h_inv.kind {
                        if width_eq_exec(cw, hw) && clo <= hlo && hhi <= chi {
                            found_hi = Some(hi);
                            break;
                        }
                    }
                }
                hi += 1;
            }
            let Some(m_hi) = found_hi else {
                return false;
            };
            proof {
                let h_inv = func.region_invs@[m_hi as int];
                assert(spec_region_inv_wf(h_inv, func.regions@, func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.precond_steps@));
                let vs = cc.callee_var_subst@.subrange(0, callee.num_func_vars as int);
                assert forall|env: PubEnv, s_m: SpecConcreteState|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                        && #[trigger] spec_region_invs_hold(caller_nodes@, func.regions@, func.region_invs@, env, s_m)
                    implies #[trigger] spec_single_region_inv_holds(
                        callee.func_nodes@, callee.regions@, c_inv, spec_subst_env(caller_nodes@, vs, env), s_m,
                    )
                by {
                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                    assert(spec_single_region_inv_holds(caller_nodes@, func.regions@, h_inv, env, s_m));
                    assert(spec_callee_bind_geom_ok(caller_nodes@, func.regions@, callee.func_nodes@, vs, callee.regions@[cr as int], bind, env));
                    let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr as int], env_cal);
                    let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr as int], env_cal);
                    let hb = spec_region_base(caller_nodes@, func.regions@[hr as int], env);
                    let hl = spec_region_len(caller_nodes@, func.regions@[hr as int], env);
                    assert forall|off: int| #[trigger] spec_inv_slot_active(c_inv, cl, off) implies
                        spec_inv_value_ok(
                            callee.func_nodes@, callee.regions@, c_inv, env_cal,
                            spec_post_mem_word_concrete(s_m.mem, (cb + off) as u64, c_inv.spec_width()),
                        )
                    by {
                        assert(cl > 0u64);
                        let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                            && (#[trigger] (q * (ss.stride as int)))
                                == (cb as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int);
                        let off_h = (ss.start_off as int) + q * (ss.stride as int) + off;
                        assert((cb as int) + off == (hb as int) + off_h);
                        assert(((cb + off) as u64) == ((hb + off_h) as u64));
                        assert(off < (ss.stride as int));
                        assert(q + 1 <= (ss.max_count as int));
                        assert((q + 1) * (ss.stride as int) == q * (ss.stride as int) + (ss.stride as int)) by (nonlinear_arith);
                        assert((q + 1) * (ss.stride as int) <= (ss.max_count as int) * (ss.stride as int)) by (nonlinear_arith)
                            requires q + 1 <= (ss.max_count as int), (ss.stride as int) > 0;
                        assert(off_h + c_inv.spec_slot_bytes() <= (h_inv.end_off as int));
                        assert(off_h + c_inv.spec_slot_bytes() <= (hl as int));
                        let delta = (ss.start_off - h_inv.start_off) as int;
                        assert(delta >= 0);
                        assert(off_h - (h_inv.start_off as int) == (delta + q * (ss.stride as int)) + off);
                        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q, ss.stride as int);
                        assert(q * (ss.stride as int) >= 0) by (nonlinear_arith)
                            requires 0 <= q, (ss.stride as int) > 0;
                        lemma_mod_add_multiple_nonneg(q * (ss.stride as int), off, ss.stride as int);
                        lemma_mod_add_multiple_nonneg(delta, q * (ss.stride as int) + off, ss.stride as int);
                        assert(spec_inv_slot_active(h_inv, hl, off_h));
                    };
                };
            }
        } else {
            return false;
        }
        ci += 1;
    }
    true
}

/// Checks interprocedural `RegionValInv` entailment at callee entry and frame/preservation at callee return.
#[verifier::spinoff_prover]
#[verifier::rlimit(180)]
pub(crate) fn check_call_region_invs_exec(
    func: &FuncCert<'_>,
    callee: &FuncCert<'_>,
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    cc: &CallCert<'_>,
) -> (ok: bool)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        (func.entry_func_node_len as nat) <= caller_nodes@.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] caller_nodes@[i] == func.func_nodes@[i],
        cc.region_binds@.len() == callee.regions@.len(),
        (callee.entry_func_node_len as usize) <= cc.callee_node_map@.len(),
        (callee.num_func_vars as nat) <= cc.callee_var_subst@.len(),
        forall|j: int| 0 <= j < (callee.entry_func_node_len as int) ==>
            (#[trigger] cc.callee_node_map@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee.func_nodes@[j],
                j,
                caller_nodes@,
                cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                cc.callee_node_map@.subrange(0, callee.entry_func_node_len as int),
            ),
        forall|cr: int| 0 <= cr < cc.region_binds@.len() ==> (
            ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len()
            && (spec_region_is_writable(callee.regions@[cr].kind)
                ==> spec_region_is_writable(func.regions@[cc.region_binds@[cr].caller_region_idx as int].kind))
        ),
        forall|env: PubEnv, cr: int|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                && 0 <= cr < callee.regions@.len()
            ==> spec_callee_bind_geom_ok(
                caller_nodes@,
                func.regions@,
                callee.func_nodes@,
                cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                #[trigger] callee.regions@[cr],
                cc.region_binds@[cr],
                env,
            ),
    ensures
        ok ==> (
            // (1) Callee entry `callee.region_invs` hold on any `s_m` satisfying `func.region_invs`.
            (forall|env: PubEnv, s_m: SpecConcreteState|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                    && #[trigger] spec_region_invs_hold(caller_nodes@, func.regions@, func.region_invs@, env, s_m)
                ==> spec_func_region_invs_hold(
                    *callee,
                    spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env),
                    s_m,
                ))
            // (2) Caller `func.region_invs` are preserved across any callee execution `(s_m -> s_cal_ret)`
            //     that respects `callee` writability/DMA framing and establishes `callee.region_invs` at exit.
            && (forall|env: PubEnv, exit_cal_env: PubEnv, s_m: SpecConcreteState, s_cal_ret: SpecConcreteState|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                    && ({
                        let env_cal = spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env);
                        spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                            && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                            && (forall|a: u64|
                                !#[trigger] spec_func_entry_rel(*callee, env_cal).mem_writable[a] && !s_m.mem_dma[a]
                                ==> s_cal_ret.mem[a] == s_m.mem[a])
                    })
                    && (forall|a: u64|
                        #[trigger] spec_instantiate_rel(
                            caller_nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                            func.entry_core.rip, Seq::empty(), env,
                        ).mem_readable[a]
                        ==> (s_m.mem_dma[a]
                            == spec_instantiate_rel(
                                caller_nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                                func.entry_core.rip, Seq::empty(), env,
                            ).mem_dma[a]))
                    && #[trigger] spec_region_invs_hold(caller_nodes@, func.regions@, func.region_invs@, env, s_m)
                    && #[trigger] spec_func_region_invs_hold(*callee, exit_cal_env, s_cal_ret)
                ==> spec_region_invs_hold(caller_nodes@, func.regions@, func.region_invs@, env, s_cal_ret))
        ),
{
    if !check_call_entry_region_invs_exec(
        func, callee, caller_nodes, caller_num_vars, caller_steps, rdata_base, rdata, cc,
    ) {
        return false;
    }
    let cal_efn = callee.entry_func_node_len as usize;
    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, caller_nodes@.len() as int);
    }

    // 2. Check every `h_inv` in `func.region_invs` is preserved across every writable `callee.regions[cw]`.
    let mut hi_p: usize = 0;
    while hi_p < func.region_invs.len()
        invariant
            0 <= hi_p <= func.region_invs@.len(),
            cal_efn == callee.entry_func_node_len as usize,
            spec_func_wf(*func, rdata_base, rdata@),
            spec_func_wf(*callee, rdata_base, rdata@),
            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
            spec_regions_wf(func.regions@, caller_nodes@.len() as int),
            (func.entry_func_node_len as nat) <= caller_nodes@.len(),
            forall|m: int| 0 <= m < (func.entry_func_node_len as int) ==> #[trigger] caller_nodes@[m] == func.func_nodes@[m],
            cc.region_binds@.len() == callee.regions@.len(),
            cal_efn <= cc.callee_node_map@.len(),
            (callee.num_func_vars as nat) <= cc.callee_var_subst@.len(),
            forall|j: int| 0 <= j < (cal_efn as int) ==>
                (#[trigger] cc.callee_node_map@[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(
                    callee.func_nodes@[j],
                    j,
                    caller_nodes@,
                    cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                    cc.callee_node_map@.subrange(0, cal_efn as int),
                ),
            forall|cr: int| 0 <= cr < cc.region_binds@.len() ==> (
                ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len()
                && (spec_region_is_writable(callee.regions@[cr].kind)
                    ==> spec_region_is_writable(func.regions@[cc.region_binds@[cr].caller_region_idx as int].kind))
            ),
            forall|env: PubEnv, cr: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                    && 0 <= cr < callee.regions@.len()
                ==> spec_callee_bind_geom_ok(
                    caller_nodes@,
                    func.regions@,
                    callee.func_nodes@,
                    cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                    #[trigger] callee.regions@[cr],
                    cc.region_binds@[cr],
                    env,
                ),
            forall|env: PubEnv, exit_cal_env: PubEnv, s_m: SpecConcreteState, s_cal_ret: SpecConcreteState, k: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                    && ({
                        let env_cal = spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env);
                        spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                            && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                            && (forall|a: u64|
                                !#[trigger] spec_func_entry_rel(*callee, env_cal).mem_writable[a] && !s_m.mem_dma[a]
                                ==> s_cal_ret.mem[a] == s_m.mem[a])
                    })
                    && (forall|a: u64|
                        #[trigger] spec_instantiate_rel(
                            caller_nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                            func.entry_core.rip, Seq::empty(), env,
                        ).mem_readable[a]
                        ==> (s_m.mem_dma[a]
                            == spec_instantiate_rel(
                                caller_nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                                func.entry_core.rip, Seq::empty(), env,
                            ).mem_dma[a]))
                    && #[trigger] spec_region_invs_hold(caller_nodes@, func.regions@, func.region_invs@, env, s_m)
                    && #[trigger] spec_func_region_invs_hold(*callee, exit_cal_env, s_cal_ret)
                    && 0 <= k < hi_p
                ==> #[trigger] spec_single_region_inv_holds(caller_nodes@, func.regions@, func.region_invs@[k], env, s_cal_ret),
        decreases func.region_invs@.len() - hi_p,
    {
        let h_inv = func.region_invs[hi_p];
        let hr = h_inv.region_idx;
        let sb_u64 = h_inv.slot_bytes_exec() as u64;
        proof {
            assert(spec_region_inv_wf(h_inv, func.regions@, func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.precond_steps@));
        }

        // Check every writable `cw` bound to `hr`:
        let mut cw: usize = 0;
        while cw < callee.regions.len()
            invariant
                0 <= cw <= callee.regions@.len(),
                cal_efn == callee.entry_func_node_len as usize,
                spec_func_wf(*func, rdata_base, rdata@),
                spec_func_wf(*callee, rdata_base, rdata@),
                spec_nodes_wf(caller_nodes@, caller_num_vars as int),
                spec_regions_wf(func.regions@, caller_nodes@.len() as int),
                spec_region_inv_wf(h_inv, func.regions@, func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.precond_steps@),
                hr == h_inv.region_idx,
                (hr as usize) < func.regions@.len(),
                sb_u64 == h_inv.spec_slot_bytes(),
                (func.entry_func_node_len as nat) <= caller_nodes@.len(),
                forall|m: int| 0 <= m < (func.entry_func_node_len as int) ==> #[trigger] caller_nodes@[m] == func.func_nodes@[m],
                cc.region_binds@.len() == callee.regions@.len(),
                cal_efn <= cc.callee_node_map@.len(),
                (callee.num_func_vars as nat) <= cc.callee_var_subst@.len(),
                forall|j: int| 0 <= j < (cal_efn as int) ==>
                    (#[trigger] cc.callee_node_map@[j] as nat) < caller_nodes@.len()
                    && spec_node_embed_step_ok(
                        callee.func_nodes@[j],
                        j,
                        caller_nodes@,
                        cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                        cc.callee_node_map@.subrange(0, cal_efn as int),
                    ),
                forall|env: PubEnv, cr_g: int|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && #[trigger] spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                        && 0 <= cr_g < callee.regions@.len()
                    ==> spec_callee_bind_geom_ok(
                        caller_nodes@,
                        func.regions@,
                        callee.func_nodes@,
                        cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                        #[trigger] callee.regions@[cr_g],
                        cc.region_binds@[cr_g],
                        env,
                    ),
                // Every writable `0 <= kw < cw` with `binds[kw].caller_region_idx == hr` either never overlaps any active slot `(off, k)` of `h_inv`, or `callee.region_invs` re-establishes `h_inv`!
                forall|env: PubEnv, exit_cal_env: PubEnv, s_cal_ret: SpecConcreteState, kw: int, off: int, k_b: int|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                        && ({
                            let env_cal = spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env);
                            spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                        })
                        && #[trigger] spec_func_region_invs_hold(*callee, exit_cal_env, s_cal_ret)
                        && 0 <= kw < cw
                        && spec_region_is_writable((#[trigger] callee.regions@[kw]).kind)
                        && cc.region_binds@[kw].caller_region_idx == hr
                        && #[trigger] spec_inv_slot_active(h_inv, spec_region_len(caller_nodes@, func.regions@[hr as int], env), off)
                        && 0 <= k_b < h_inv.spec_slot_bytes()
                        && #[trigger] spec_slot_byte_idx(k_b)
                        && spec_region_contains(
                            spec_region_base(callee.func_nodes@, callee.regions@[kw], spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env)),
                            spec_region_len(callee.func_nodes@, callee.regions@[kw], spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env)),
                            ((spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64 + k_b) as u64,
                        )
                    ==> spec_inv_value_ok(
                        caller_nodes@,
                        func.regions@,
                        h_inv,
                        env,
                        spec_post_mem_word_concrete(
                            s_cal_ret.mem,
                            (spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64,
                            h_inv.spec_width(),
                        ),
                    ),
            decreases callee.regions@.len() - cw,
        {
            let c_reg = callee.regions[cw];
            let bind = cc.region_binds[cw];
            if region_is_writable_exec(c_reg.kind) && bind.caller_region_idx == hr {
                proof {
                    assert(spec_region_wf(c_reg, cal_efn as int));
                    assert((cc.callee_node_map@[c_reg.len_node as int] as nat) < caller_nodes@.len());
                }
                let cl_m = cc.callee_node_map[c_reg.len_node as usize];
                let mut cw_ok = false;

                // (a) Constant subrange disjoint from `[h_inv.start_off, h_inv.end_off)`:
                if let (Some(c_off), SymNode::Const(const_cl)) = (bind.const_sub_off, caller_nodes[cl_m as usize]) {
                    if (const_cl <= (h_inv.start_off as u64) && (c_off as u64) + const_cl <= (h_inv.start_off as u64))
                        || (h_inv.end_off as u64) <= (c_off as u64)
                    {
                        cw_ok = true;
                        proof {
                            let csub = callee.func_nodes@.subrange(0, cal_efn as int);
                            let vs = cc.callee_var_subst@.subrange(0, callee.num_func_vars as int);
                            let nm = cc.callee_node_map@.subrange(0, cal_efn as int);
                            assert forall|j: int| 0 <= j < (cal_efn as int) implies
                                (#[trigger] nm[j] as nat) < caller_nodes@.len()
                                && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                            by {
                                assert(csub[j] == callee.func_nodes@[j]);
                                assert(nm[j] == cc.callee_node_map@[j]);
                            };
                            assert forall|env: PubEnv, off: int, k_b: int|
                                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                    && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                                    && #[trigger] spec_inv_slot_active(h_inv, spec_region_len(caller_nodes@, func.regions@[hr as int], env), off)
                                    && 0 <= k_b < h_inv.spec_slot_bytes()
                                    && #[trigger] spec_slot_byte_idx(k_b)
                                implies !spec_region_contains(
                                    spec_region_base(callee.func_nodes@, c_reg, spec_subst_env(caller_nodes@, vs, env)),
                                    spec_region_len(callee.func_nodes@, c_reg, spec_subst_env(caller_nodes@, vs, env)),
                                    ((spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64 + k_b) as u64,
                                )
                            by {
                                let env_cal = spec_subst_env(caller_nodes@, vs, env);
                                assert(spec_callee_bind_geom_ok(caller_nodes@, func.regions@, callee.func_nodes@, vs, callee.regions@[cw as int], bind, env));
                                lemma_node_embedding_sound(csub, cal_efn as nat, callee.num_func_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                                lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
                                assert(nm[c_reg.len_node as int] == cl_m);
                                lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                                let hb = spec_region_base(caller_nodes@, func.regions@[hr as int], env);
                                let hl = spec_region_len(caller_nodes@, func.regions@[hr as int], env);
                                assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);
                                let ak = ((hb + off) as u64 + k_b) as u64;
                                assert((ak as int) == (hb as int) + off + k_b);
                            };
                        }
                    }
                }

                // (b) Dynamic `sub_stride_slot` field-disjoint from `h_inv`:
                if !cw_ok {
                    if let (Some(ss), SymNode::Const(const_cl)) = (bind.sub_stride_slot, caller_nodes[cl_m as usize]) {
                        let start_diff: i64 = (ss.start_off as i64) - (h_inv.start_off as i64);
                        let stride_i64: i64 = h_inv.stride as i64;
                        let aligned = if start_diff >= 0 {
                            (start_diff as u64) % (h_inv.stride as u64) == 0
                        } else {
                            ((-start_diff) as u64) % (h_inv.stride as u64) == 0
                        };
                        if ss.stride == h_inv.stride
                            && aligned
                            && ((const_cl <= (h_inv.field_off as u64) && (ss.field_off as u64) + const_cl <= (h_inv.field_off as u64))
                                || (h_inv.field_off as u64) + sb_u64 <= (ss.field_off as u64))
                        {
                            cw_ok = true;
                            proof {
                                let csub = callee.func_nodes@.subrange(0, cal_efn as int);
                                let vs = cc.callee_var_subst@.subrange(0, callee.num_func_vars as int);
                                let nm = cc.callee_node_map@.subrange(0, cal_efn as int);
                                assert forall|j: int| 0 <= j < (cal_efn as int) implies
                                    (#[trigger] nm[j] as nat) < caller_nodes@.len()
                                    && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                                by {
                                    assert(csub[j] == callee.func_nodes@[j]);
                                    assert(nm[j] == cc.callee_node_map@[j]);
                                };
                                assert forall|env: PubEnv, off: int, k_b: int|
                                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                        && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                                        && #[trigger] spec_inv_slot_active(h_inv, spec_region_len(caller_nodes@, func.regions@[hr as int], env), off)
                                        && 0 <= k_b < h_inv.spec_slot_bytes()
                                        && #[trigger] spec_slot_byte_idx(k_b)
                                    implies !spec_region_contains(
                                        spec_region_base(callee.func_nodes@, c_reg, spec_subst_env(caller_nodes@, vs, env)),
                                        spec_region_len(callee.func_nodes@, c_reg, spec_subst_env(caller_nodes@, vs, env)),
                                        ((spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64 + k_b) as u64,
                                    )
                                by {
                                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                                    assert(spec_callee_bind_geom_ok(caller_nodes@, func.regions@, callee.func_nodes@, vs, callee.regions@[cw as int], bind, env));
                                    lemma_node_embedding_sound(csub, cal_efn as nat, callee.num_func_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
                                    assert(nm[c_reg.len_node as int] == cl_m);
                                    lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                                    let cb = spec_region_base(callee.func_nodes@, c_reg, env_cal);
                                    let cl = spec_region_len(callee.func_nodes@, c_reg, env_cal);
                                    let hb = spec_region_base(caller_nodes@, func.regions@[hr as int], env);
                                    let hl = spec_region_len(caller_nodes@, func.regions@[hr as int], env);
                                    assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);
                                    let ak = ((hb + off) as u64 + k_b) as u64;
                                    assert((ak as int) == (hb as int) + off + k_b);
                                    if spec_region_contains(cb, cl, ak) {
                                        assert(cl > 0u64);
                                        let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                            && (#[trigger] (q * (ss.stride as int)))
                                                == (cb as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int);
                                        let c_byte = (ak as int) - (cb as int);
                                        assert(0 <= c_byte && c_byte < (const_cl as int));
                                        let s = h_inv.stride as int;
                                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(off - (h_inv.start_off as int), s);
                                        let q_inv = (off - (h_inv.start_off as int)) / s;
                                        assert(q_inv >= 0) by {
                                            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(off - (h_inv.start_off as int), s);
                                        };
                                        vstd::arithmetic::mul::lemma_mul_is_commutative(s, q_inv);
                                        assert(off == (h_inv.start_off as int) + q_inv * s + (h_inv.field_off as int));
                                        if start_diff >= 0 {
                                            let sd = start_diff as int;
                                            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(sd, s);
                                            let qd = sd / s;
                                            assert(qd >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(sd, s); };
                                            vstd::arithmetic::mul::lemma_mul_is_commutative(s, qd);
                                            assert(sd == qd * s);
                                            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(s, qd, q);
                                            assert((ak as int) - (hb as int) - (h_inv.start_off as int)
                                                == (qd + q) * s + ((ss.field_off as int) + c_byte));
                                            lemma_stride_slots_disjoint(
                                                q_inv, (h_inv.field_off as int) + k_b, 1,
                                                qd + q, (ss.field_off as int) + c_byte, 1, s,
                                            );
                                        } else {
                                            let nd = (-start_diff) as int;
                                            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(nd, s);
                                            let qd = nd / s;
                                            assert(qd >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(nd, s); };
                                            vstd::arithmetic::mul::lemma_mul_is_commutative(s, qd);
                                            assert(nd == qd * s);
                                            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(s, qd, q_inv);
                                            assert((ak as int) - (hb as int) - (ss.start_off as int)
                                                == (qd + q_inv) * s + ((h_inv.field_off as int) + k_b));
                                            lemma_stride_slots_disjoint(
                                                qd + q_inv, (h_inv.field_off as int) + k_b, 1,
                                                q, (ss.field_off as int) + c_byte, 1, s,
                                            );
                                        }
                                        assert(false);
                                    }
                                };
                            }
                        }
                    }
                }

                // (c) Re-established by a matching `c_inv` in `callee.region_invs` (`const_sub_off == Some(0)` and `cl_m == h_reg.len_node`):
                if !cw_ok && bind.const_sub_off == Some(0u32) && cl_m == func.regions[hr as usize].len_node {
                    let mut c_i: usize = 0;
                    while c_i < callee.region_invs.len()
                        invariant
                            0 <= c_i <= callee.region_invs@.len(),
                            cw < callee.regions@.len(),
                            c_reg == callee.regions@[cw as int],
                            bind == cc.region_binds@[cw as int],
                            bind.caller_region_idx == hr,
                            bind.const_sub_off == Some(0u32),
                            (hr as usize) < func.regions@.len(),
                            (func.entry_func_node_len as nat) <= caller_nodes@.len(),
                            forall|m: int| 0 <= m < (func.entry_func_node_len as int) ==> #[trigger] caller_nodes@[m] == func.func_nodes@[m],
                            cal_efn == callee.entry_func_node_len as usize,
                            spec_func_wf(*func, rdata_base, rdata@),
                            spec_func_wf(*callee, rdata_base, rdata@),
                            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
                            spec_regions_wf(func.regions@, caller_nodes@.len() as int),
                            spec_region_inv_wf(h_inv, func.regions@, func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.precond_steps@),
                            cc.region_binds@.len() == callee.regions@.len(),
                            cal_efn <= cc.callee_node_map@.len(),
                            (callee.num_func_vars as nat) <= cc.callee_var_subst@.len(),
                            spec_region_wf(c_reg, cal_efn as int),
                            cl_m == cc.callee_node_map@[c_reg.len_node as int],
                            cl_m == func.regions@[hr as int].len_node,
                            forall|j: int| 0 <= j < (cal_efn as int) ==>
                                (#[trigger] cc.callee_node_map@[j] as nat) < caller_nodes@.len()
                                && spec_node_embed_step_ok(
                                    callee.func_nodes@[j],
                                    j,
                                    caller_nodes@,
                                    cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                                    cc.callee_node_map@.subrange(0, cal_efn as int),
                                ),
                            forall|env: PubEnv, cr_g: int|
                                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                    && #[trigger] spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                                    && 0 <= cr_g < callee.regions@.len()
                                ==> spec_callee_bind_geom_ok(
                                    caller_nodes@,
                                    func.regions@,
                                    callee.func_nodes@,
                                    cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                                    #[trigger] callee.regions@[cr_g],
                                    cc.region_binds@[cr_g],
                                    env,
                                ),
                            cw_ok ==> forall|env: PubEnv, exit_cal_env: PubEnv, s_cal_ret: SpecConcreteState, off: int|
                                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                    && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                                    && spec_env_agrees_func_prefix(
                                        callee.num_func_vars as nat,
                                        exit_cal_env,
                                        spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env),
                                    )
                                    && #[trigger] spec_func_region_invs_hold(*callee, exit_cal_env, s_cal_ret)
                                    && #[trigger] spec_inv_slot_active(h_inv, spec_region_len(caller_nodes@, func.regions@[hr as int], env), off)
                                ==> spec_inv_value_ok(
                                    caller_nodes@,
                                    func.regions@,
                                    h_inv,
                                    env,
                                    spec_post_mem_word_concrete(
                                        s_cal_ret.mem,
                                        (spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64,
                                        h_inv.spec_width(),
                                    ),
                                ),
                        decreases callee.region_invs@.len() - c_i,
                    {
                        let c_inv = callee.region_invs[c_i];
                        proof {
                            assert(spec_region_inv_wf(c_inv, callee.regions@, callee.func_nodes@.subrange(0, cal_efn as int), callee.precond_steps@));
                        }
                        if c_inv.region_idx == (cw as u8)
                            && c_inv.stride == h_inv.stride
                            && c_inv.field_off == h_inv.field_off
                            && c_inv.start_off <= h_inv.start_off
                            && h_inv.end_off <= c_inv.end_off
                            && ((h_inv.start_off - c_inv.start_off) % c_inv.stride) == 0
                        {
                            if let (RegionValInvKind::WordRange { width: hw, lo: hlo, hi: hhi },
                                    RegionValInvKind::WordRange { width: cw_w, lo: clo, hi: chi }) = (h_inv.kind, c_inv.kind)
                            {
                                if width_eq_exec(hw, cw_w) && hlo <= clo && chi <= hhi {
                                    cw_ok = true;
                                    proof {
                                        let csub = callee.func_nodes@.subrange(0, cal_efn as int);
                                        let vs = cc.callee_var_subst@.subrange(0, callee.num_func_vars as int);
                                        let nm = cc.callee_node_map@.subrange(0, cal_efn as int);
                                        assert forall|j: int| 0 <= j < (cal_efn as int) implies
                                            (#[trigger] nm[j] as nat) < caller_nodes@.len()
                                            && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                                        by {
                                            assert(csub[j] == callee.func_nodes@[j]);
                                            assert(nm[j] == cc.callee_node_map@[j]);
                                        };
                                        assert forall|env: PubEnv, exit_cal_env: PubEnv, s_cal_ret: SpecConcreteState, off: int|
                                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                                && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                                                && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, spec_subst_env(caller_nodes@, vs, env))
                                                && #[trigger] spec_func_region_invs_hold(*callee, exit_cal_env, s_cal_ret)
                                                && #[trigger] spec_inv_slot_active(h_inv, spec_region_len(caller_nodes@, func.regions@[hr as int], env), off)
                                            implies spec_inv_value_ok(
                                                caller_nodes@, func.regions@, h_inv, env,
                                                spec_post_mem_word_concrete(s_cal_ret.mem, (spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64, h_inv.spec_width()),
                                            )
                                        by {
                                            let env_cal = spec_subst_env(caller_nodes@, vs, env);
                                            assert(spec_callee_bind_geom_ok(caller_nodes@, func.regions@, callee.func_nodes@, vs, callee.regions@[cw as int], bind, env));
                                            lemma_node_embedding_sound(csub, cal_efn as nat, callee.num_func_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                                            lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
                                            assert(nm[c_reg.len_node as int] == cl_m);
                                            let cb_in = spec_region_base(callee.func_nodes@, c_reg, env_cal);
                                            let cl_in = spec_region_len(callee.func_nodes@, c_reg, env_cal);
                                            lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.base_node as nat, env_cal);
                                            lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.base_node as nat, exit_cal_env);
                                            lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.base_node as nat, exit_cal_env, env_cal);
                                            lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, exit_cal_env);
                                            lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, exit_cal_env, env_cal);
                                            let cb_out = spec_region_base(callee.func_nodes@, c_reg, exit_cal_env);
                                            let cl_out = spec_region_len(callee.func_nodes@, c_reg, exit_cal_env);
                                            let hb = spec_region_base(caller_nodes@, func.regions@[hr as int], env);
                                            let hl = spec_region_len(caller_nodes@, func.regions@[hr as int], env);
                                            assert(cl_in == hl && cl_out == hl && hl > 0u64);
                                            assert(cb_in == hb && cb_out == hb);
                                            let delta = (h_inv.start_off - c_inv.start_off) as int;
                                            assert(off - (c_inv.start_off as int) == delta + (off - (h_inv.start_off as int)));
                                            lemma_mod_add_multiple_nonneg(delta, off - (h_inv.start_off as int), c_inv.stride as int);
                                            assert(spec_inv_slot_active(c_inv, cl_out, off));
                                            assert(spec_single_region_inv_holds(callee.func_nodes@, callee.regions@, callee.region_invs@[c_i as int], exit_cal_env, s_cal_ret));
                                        };
                                    }
                                }
                            }
                        }
                        c_i += 1;
                    }
                }

                // (d) Re-established by a matching single-stride `WordRange` `c_inv` in `callee.region_invs`
                //     for a shifted `const_sub_off == Some(c_off)` or dynamic `sub_stride_slot == Some(ss)`:
                if !cw_ok {
                    if let SymNode::Const(const_cl) = caller_nodes[cl_m as usize] {
                        let sub_aligned_ok = match (bind.const_sub_off, bind.sub_stride_slot) {
                            (Some(c_off), _) =>
                                h_inv.start_off <= c_off
                                && ((c_off - h_inv.start_off) % h_inv.stride) == 0,
                            (None, Some(ss)) =>
                                ss.field_off == 0u32
                                && ss.stride == h_inv.stride
                                && h_inv.start_off <= ss.start_off
                                && ((ss.start_off - h_inv.start_off) % h_inv.stride) == 0,
                            (None, None) => false,
                        };
                        if sub_aligned_ok
                            && const_cl >= (h_inv.stride as u64)
                            && const_cl <= (h_inv.stride as u64) + (h_inv.field_off as u64)
                        {
                            let mut c_i2: usize = 0;
                            while c_i2 < callee.region_invs.len()
                                invariant
                                    0 <= c_i2 <= callee.region_invs@.len(),
                                    cw < callee.regions@.len(),
                                    c_reg == callee.regions@[cw as int],
                                    bind == cc.region_binds@[cw as int],
                                    bind.caller_region_idx == hr,
                                    (hr as usize) < func.regions@.len(),
                                    cal_efn == callee.entry_func_node_len as usize,
                                    spec_func_wf(*func, rdata_base, rdata@),
                                    spec_func_wf(*callee, rdata_base, rdata@),
                                    spec_nodes_wf(caller_nodes@, caller_num_vars as int),
                                    spec_regions_wf(func.regions@, caller_nodes@.len() as int),
                                    spec_region_inv_wf(h_inv, func.regions@, func.func_nodes@.subrange(0, func.entry_func_node_len as int), func.precond_steps@),
                                    cc.region_binds@.len() == callee.regions@.len(),
                                    cal_efn <= cc.callee_node_map@.len(),
                                    (callee.num_func_vars as nat) <= cc.callee_var_subst@.len(),
                                    spec_region_wf(c_reg, cal_efn as int),
                                    cl_m == cc.callee_node_map@[c_reg.len_node as int],
                                    caller_nodes@[cl_m as int] == SymNode::Const(const_cl),
                                    const_cl >= (h_inv.stride as u64),
                                    const_cl <= (h_inv.stride as u64) + (h_inv.field_off as u64),
                                    sub_aligned_ok,
                                    match (bind.const_sub_off, bind.sub_stride_slot) {
                                        (Some(c_off), _) =>
                                            h_inv.start_off <= c_off
                                            && (((c_off as int) - (h_inv.start_off as int)) % (h_inv.stride as int)) == 0,
                                        (None, Some(ss)) =>
                                            ss.field_off == 0u32
                                            && ss.stride == h_inv.stride
                                            && h_inv.start_off <= ss.start_off
                                            && (((ss.start_off as int) - (h_inv.start_off as int)) % (h_inv.stride as int)) == 0,
                                        (None, None) => false,
                                    },
                                    forall|j: int| 0 <= j < (cal_efn as int) ==>
                                        (#[trigger] cc.callee_node_map@[j] as nat) < caller_nodes@.len()
                                        && spec_node_embed_step_ok(
                                            callee.func_nodes@[j],
                                            j,
                                            caller_nodes@,
                                            cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                                            cc.callee_node_map@.subrange(0, cal_efn as int),
                                        ),
                                    forall|env: PubEnv, cr_g: int|
                                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                            && #[trigger] spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                                            && 0 <= cr_g < callee.regions@.len()
                                        ==> spec_callee_bind_geom_ok(
                                            caller_nodes@,
                                            func.regions@,
                                            callee.func_nodes@,
                                            cc.callee_var_subst@.subrange(0, callee.num_func_vars as int),
                                            #[trigger] callee.regions@[cr_g],
                                            cc.region_binds@[cr_g],
                                            env,
                                        ),
                                    cw_ok ==> forall|env: PubEnv, exit_cal_env: PubEnv, s_cal_ret: SpecConcreteState, off: int, k_b: int|
                                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                            && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                                            && spec_env_agrees_func_prefix(
                                                callee.num_func_vars as nat,
                                                exit_cal_env,
                                                spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env),
                                            )
                                            && #[trigger] spec_func_region_invs_hold(*callee, exit_cal_env, s_cal_ret)
                                            && #[trigger] spec_inv_slot_active(h_inv, spec_region_len(caller_nodes@, func.regions@[hr as int], env), off)
                                            && 0 <= k_b < h_inv.spec_slot_bytes()
                                            && #[trigger] spec_slot_byte_idx(k_b)
                                            && spec_region_contains(
                                                spec_region_base(callee.func_nodes@, c_reg, spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env)),
                                                spec_region_len(callee.func_nodes@, c_reg, spec_subst_env(caller_nodes@, cc.callee_var_subst@.subrange(0, callee.num_func_vars as int), env)),
                                                ((spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64 + k_b) as u64,
                                            )
                                        ==> spec_inv_value_ok(
                                            caller_nodes@,
                                            func.regions@,
                                            h_inv,
                                            env,
                                            spec_post_mem_word_concrete(
                                                s_cal_ret.mem,
                                                (spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64,
                                                h_inv.spec_width(),
                                            ),
                                        ),
                                decreases callee.region_invs@.len() - c_i2,
                            {
                                let c_inv = callee.region_invs[c_i2];
                                proof {
                                    assert(spec_region_inv_wf(c_inv, callee.regions@, callee.func_nodes@.subrange(0, cal_efn as int), callee.precond_steps@));
                                }
                                if c_inv.region_idx == (cw as u8)
                                    && c_inv.start_off == 0u32
                                    && c_inv.end_off == h_inv.stride
                                    && c_inv.stride == h_inv.stride
                                    && c_inv.field_off == h_inv.field_off
                                {
                                    if let (RegionValInvKind::WordRange { width: hw, lo: hlo, hi: hhi },
                                            RegionValInvKind::WordRange { width: cw_w, lo: clo, hi: chi }) = (h_inv.kind, c_inv.kind)
                                    {
                                        if width_eq_exec(hw, cw_w) && hlo <= clo && chi <= hhi {
                                            cw_ok = true;
                                            proof {
                                                let csub = callee.func_nodes@.subrange(0, cal_efn as int);
                                                let vs = cc.callee_var_subst@.subrange(0, callee.num_func_vars as int);
                                                let nm = cc.callee_node_map@.subrange(0, cal_efn as int);
                                                assert forall|j: int| 0 <= j < (cal_efn as int) implies
                                                    (#[trigger] nm[j] as nat) < caller_nodes@.len()
                                                    && spec_node_embed_step_ok(csub[j], j, caller_nodes@, vs, nm)
                                                by {
                                                    assert(csub[j] == callee.func_nodes@[j]);
                                                    assert(nm[j] == cc.callee_node_map@[j]);
                                                };
                                                assert forall|env: PubEnv, exit_cal_env: PubEnv, s_cal_ret: SpecConcreteState, off: int, k_b: int|
                                                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                                        && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                                                        && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, spec_subst_env(caller_nodes@, vs, env))
                                                        && #[trigger] spec_func_region_invs_hold(*callee, exit_cal_env, s_cal_ret)
                                                        && #[trigger] spec_inv_slot_active(h_inv, spec_region_len(caller_nodes@, func.regions@[hr as int], env), off)
                                                        && 0 <= k_b < h_inv.spec_slot_bytes()
                                                        && #[trigger] spec_slot_byte_idx(k_b)
                                                        && spec_region_contains(
                                                            spec_region_base(callee.func_nodes@, c_reg, spec_subst_env(caller_nodes@, vs, env)),
                                                            spec_region_len(callee.func_nodes@, c_reg, spec_subst_env(caller_nodes@, vs, env)),
                                                            ((spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64 + k_b) as u64,
                                                        )
                                                    implies spec_inv_value_ok(
                                                        caller_nodes@, func.regions@, h_inv, env,
                                                        spec_post_mem_word_concrete(s_cal_ret.mem, (spec_region_base(caller_nodes@, func.regions@[hr as int], env) + off) as u64, h_inv.spec_width()),
                                                    )
                                                by {
                                                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                                                    assert(spec_callee_bind_geom_ok(caller_nodes@, func.regions@, callee.func_nodes@, vs, callee.regions@[cw as int], bind, env));
                                                    lemma_node_embedding_sound(csub, cal_efn as nat, callee.num_func_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                                                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
                                                    assert(nm[c_reg.len_node as int] == cl_m);
                                                    lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env);
                                                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.base_node as nat, env_cal);
                                                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.base_node as nat, exit_cal_env);
                                                    lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.base_node as nat, exit_cal_env, env_cal);
                                                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, exit_cal_env);
                                                    lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, exit_cal_env, env_cal);
                                                    let cb_in = spec_region_base(callee.func_nodes@, c_reg, env_cal);
                                                    let cl_in = spec_region_len(callee.func_nodes@, c_reg, env_cal);
                                                    let cb_out = spec_region_base(callee.func_nodes@, c_reg, exit_cal_env);
                                                    let cl_out = spec_region_len(callee.func_nodes@, c_reg, exit_cal_env);
                                                    let hb = spec_region_base(caller_nodes@, func.regions@[hr as int], env);
                                                    let hl = spec_region_len(caller_nodes@, func.regions@[hr as int], env);
                                                    assert(cb_out == cb_in && cl_in == const_cl && cl_out == const_cl);
                                                    assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);
                                                    let ak = ((hb + off) as u64 + k_b) as u64;
                                                    assert((ak as int) == (hb as int) + off + k_b);
                                                    let s = h_inv.stride as int;
                                                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(off - (h_inv.start_off as int), s);
                                                    let q_inv = (off - (h_inv.start_off as int)) / s;
                                                    assert(q_inv >= 0) by {
                                                        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(off - (h_inv.start_off as int), s);
                                                    };
                                                    vstd::arithmetic::mul::lemma_mul_is_commutative(s, q_inv);
                                                    assert(off == (h_inv.start_off as int) + q_inv * s + (h_inv.field_off as int));
                                                    let base_off = (cb_in as int) - (hb as int);
                                                    let q_sub: int = if let Some(c_off) = bind.const_sub_off {
                                                        let sd = (c_off - h_inv.start_off) as int;
                                                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(sd, s);
                                                        let qs = sd / s;
                                                        assert(qs >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(sd, s); };
                                                        vstd::arithmetic::mul::lemma_mul_is_commutative(s, qs);
                                                        assert(base_off == (h_inv.start_off as int) + qs * s);
                                                        qs
                                                    } else {
                                                        let ss = bind.sub_stride_slot.unwrap();
                                                        let q = choose|q: int| 0 <= q && q < (ss.max_count as int)
                                                            && (#[trigger] (q * (ss.stride as int)))
                                                                == (cb_in as int) - (hb as int) - (ss.start_off as int) - (ss.field_off as int);
                                                        let sd = (ss.start_off - h_inv.start_off) as int;
                                                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(sd, s);
                                                        let qd = sd / s;
                                                        assert(qd >= 0) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(sd, s); };
                                                        vstd::arithmetic::mul::lemma_mul_is_commutative(s, qd);
                                                        vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(s, qd, q);
                                                        assert(base_off == (h_inv.start_off as int) + (qd + q) * s);
                                                        qd + q
                                                    };
                                                    assert(q_inv == q_sub) by (nonlinear_arith)
                                                        requires
                                                            off == (h_inv.start_off as int) + q_inv * s + (h_inv.field_off as int),
                                                            base_off == (h_inv.start_off as int) + q_sub * s,
                                                            (cb_in as int) == (hb as int) + base_off,
                                                            (cb_in as int) <= (hb as int) + off + k_b,
                                                            (hb as int) + off + k_b < (cb_in as int) + (const_cl as int),
                                                            0 <= k_b && k_b < h_inv.spec_slot_bytes(),
                                                            (h_inv.field_off as int) + h_inv.spec_slot_bytes() <= s,
                                                            (const_cl as int) <= s + (h_inv.field_off as int),
                                                            s > 0;
                                                    assert(off == base_off + (h_inv.field_off as int));
                                                    assert(((hb + off) as u64) == ((cb_out + (c_inv.field_off as int)) as u64));
                                                    assert(spec_region_inv_wf(c_inv, callee.regions@, callee.func_nodes@.subrange(0, cal_efn as int), callee.precond_steps@));
                                                    assert(cl_out >= (c_inv.stride as u64));
                                                    assert((c_inv.field_off as int) + c_inv.spec_slot_bytes() <= (c_inv.stride as int));
                                                    vstd::arithmetic::div_mod::lemma_small_mod(c_inv.field_off as nat, c_inv.stride as nat);
                                                    assert(spec_inv_slot_active(c_inv, cl_out, c_inv.field_off as int));
                                                    assert(spec_single_region_inv_holds(callee.func_nodes@, callee.regions@, callee.region_invs@[c_i2 as int], exit_cal_env, s_cal_ret));
                                                };
                                            }
                                            break;
                                        }
                                    }
                                }
                                c_i2 += 1;
                            }
                        }
                    }
                }

                if !cw_ok {
                    return false;
                }
            }
            cw += 1;
        }

        proof {
            let vs = cc.callee_var_subst@.subrange(0, callee.num_func_vars as int);
            assert forall|env: PubEnv, exit_cal_env: PubEnv, s_m: SpecConcreteState, s_cal_ret: SpecConcreteState|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                    && ({
                        let env_cal = spec_subst_env(caller_nodes@, vs, env);
                        spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                            && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                            && (forall|a: u64|
                                !#[trigger] spec_func_entry_rel(*callee, env_cal).mem_writable[a] && !s_m.mem_dma[a]
                                ==> s_cal_ret.mem[a] == s_m.mem[a])
                    })
                    && (forall|a: u64|
                        #[trigger] spec_instantiate_rel(
                            caller_nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                            func.entry_core.rip, Seq::empty(), env,
                        ).mem_readable[a]
                        ==> (s_m.mem_dma[a]
                            == spec_instantiate_rel(
                                caller_nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                                func.entry_core.rip, Seq::empty(), env,
                            ).mem_dma[a]))
                    && #[trigger] spec_region_invs_hold(caller_nodes@, func.regions@, func.region_invs@, env, s_m)
                    && #[trigger] spec_func_region_invs_hold(*callee, exit_cal_env, s_cal_ret)
                implies #[trigger] spec_single_region_inv_holds(caller_nodes@, func.regions@, h_inv, env, s_cal_ret)
            by {
                let env_cal = spec_subst_env(caller_nodes@, vs, env);
                let hb = spec_region_base(caller_nodes@, func.regions@[hr as int], env);
                let hl = spec_region_len(caller_nodes@, func.regions@[hr as int], env);
                assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);
                assert(!func.regions@[hr as int].is_dma);

                // Notice `target_region` base/len only depend on `caller_nodes` & `env`, which haven't changed!
                assert(spec_single_region_inv_holds(caller_nodes@, func.regions@, h_inv, env, s_m));
                assert forall|off: int| #[trigger] spec_inv_slot_active(h_inv, hl, off) implies
                    spec_inv_value_ok(
                        caller_nodes@, func.regions@, h_inv, env,
                        spec_post_mem_word_concrete(s_cal_ret.mem, (hb + off) as u64, h_inv.spec_width()),
                    )
                by {
                    let rel_cal_in = spec_func_entry_rel(*callee, env_cal);
                    let rel_dummy = spec_instantiate_rel(
                        caller_nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                        func.entry_core.rip, Seq::empty(), env,
                    );
                    if exists|k_b: int| 0 <= k_b < h_inv.spec_slot_bytes()
                        && #[trigger] rel_cal_in.mem_writable[((hb + off) as u64 + k_b) as u64]
                    {
                        let k_b = choose|k_b: int| 0 <= k_b < h_inv.spec_slot_bytes()
                            && #[trigger] rel_cal_in.mem_writable[((hb + off) as u64 + k_b) as u64];
                        let ak = ((hb + off) as u64 + k_b) as u64;
                        lemma_all_u64_contains(ak);
                        assert((ak as int) == (hb as int) + off + k_b);
                        assert(spec_region_contains(hb, hl, ak));
                        let kw = choose|kw: int| 0 <= kw < callee.regions@.len()
                            && spec_region_is_writable((#[trigger] callee.regions@[kw]).kind)
                            && spec_region_contains(
                                spec_region_base(callee.func_nodes@, callee.regions@[kw], env_cal),
                                spec_region_len(callee.func_nodes@, callee.regions@[kw], env_cal),
                                ak,
                            );
                        let hw = cc.region_binds@[kw].caller_region_idx as int;
                        assert(spec_callee_bind_geom_ok(caller_nodes@, func.regions@, callee.func_nodes@, vs, callee.regions@[kw], cc.region_binds@[kw], env));
                        assert(spec_region_contains(
                            spec_region_base(caller_nodes@, func.regions@[hw], env),
                            spec_region_len(caller_nodes@, func.regions@[hw], env),
                            ak,
                        ));
                        if hw != (hr as int) {
                            assert(spec_region_is_writable(func.regions@[hw].kind));
                            assert(!spec_regions_may_overlap(func.regions@[hr as int].kind, func.regions@[hw].kind));
                            assert(spec_ranges_disjoint(
                                hb, hl as nat,
                                spec_region_base(caller_nodes@, func.regions@[hw], env),
                                spec_region_len(caller_nodes@, func.regions@[hw], env) as nat,
                            ));
                            assert(false);
                        }
                        assert(cc.region_binds@[kw].caller_region_idx == hr);
                        lemma_slot_byte_idx(k_b);
                    } else {
                        let ea = (hb + off) as u64;
                        assert forall|k_b: int| 0 <= k_b < h_inv.spec_slot_bytes() implies
                            s_cal_ret.mem[#[trigger] ((ea + k_b) as u64)] == s_m.mem[(ea + k_b) as u64]
                        by {
                            let ak = (ea + k_b) as u64;
                            lemma_all_u64_contains(ak);
                            assert((ea as int) == (hb as int) + off);
                            assert((ak as int) == (hb as int) + off + k_b);
                            assert(ak == (((hb + off) as u64 + k_b) as u64));
                            assert(spec_region_contains(hb, hl, ak));
                            assert(spec_region_addr_readable(caller_nodes@, func.regions@, env, ak));
                            assert(rel_dummy.mem_readable[ak]);
                            if rel_dummy.mem_dma[ak] {
                                let rdma = choose|rdma: int| 0 <= rdma < func.regions@.len()
                                    && (#[trigger] func.regions@[rdma]).is_dma
                                    && spec_region_contains(
                                        spec_region_base(caller_nodes@, func.regions@[rdma], env),
                                        spec_region_len(caller_nodes@, func.regions@[rdma], env),
                                        ak,
                                    );
                                assert(spec_region_wf(func.regions@[rdma], caller_nodes@.len() as int));
                                assert(func.regions@[rdma].kind == RegionKind::BufferRw || func.regions@[rdma].kind == RegionKind::StackArgRo);
                                assert(rdma != (hr as int));
                                assert(!spec_regions_may_overlap(func.regions@[hr as int].kind, func.regions@[rdma].kind));
                                assert(spec_ranges_disjoint(
                                    hb, hl as nat,
                                    spec_region_base(caller_nodes@, func.regions@[rdma], env),
                                    spec_region_len(caller_nodes@, func.regions@[rdma], env) as nat,
                                ));
                                assert(false);
                            }
                            assert(!s_m.mem_dma[ak]);
                            assert(!rel_cal_in.mem_writable[ak]);
                        };
                        crate::symbolic::step::lemma_unchanged_slot_bytes_eq_word(s_m.mem, s_cal_ret.mem, ea, h_inv.spec_width());
                    }
                };
            };
        }
        hi_p += 1;
    }

    true
}

} // verus!
