//! M3 callee-return byte preservation, state assembly, edge check, and `check_m3_term_call`.

use super::bind::*;
use super::release_entry::*;
use super::release_wipe::*;
use super::transfer::*;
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
// 4. M3 Callee-Return Byte Preservation, State Assembly & Edge Check
// ============================================================================

/// Shows that if `a` lies inside `prs[pj]` and no override on `prs` is `Param(_)`, then
/// `rel_m1.mem[a]` is not `SecByte::Param(_)`.
proof fn lemma_scan_pub_range_byte_not_param(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    overrides: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    env: PubEnv,
    rel_m1: SpecRelState,
    pj: int,
    a: u64,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        spec_no_param_ov_on_pub_ranges(overrides, prs),
        0 <= pj < prs.len(),
        spec_addr_in_pub_range(nodes, regions, prs[pj], env, a),
        rel_m1.mem == Map::new(
            spec_all_u64_set(),
            |x: u64| spec_scan_region_byte(nodes, regions, overrides, env, x, 0),
        ),
        rel_m1.mem_readable == Map::new(
            spec_all_u64_set(),
            |x: u64| spec_region_addr_readable(nodes, regions, env, x),
        ),
    ensures
        rel_m1.mem_readable[a],
        match rel_m1.mem[a] {
            SecByte::Param(_) | SecByte::CallerXmm(_) => false,
            _ => true,
        },
{
    let r = prs[pj].region_idx as int;
    assert(spec_pub_range_wf(prs[pj], regions, nodes.len() as int));
    assert(spec_region_wf(regions[r], nodes.len() as int));
    assert(spec_region_uses_overrides(regions[r].kind));
    let base = spec_region_base(nodes, regions[r], env);
    let rlen = spec_region_len(nodes, regions[r], env);
    assert(spec_region_contains(base, rlen, a));
    lemma_all_u64_contains(a);
    assert(rel_m1.mem_readable[a]);
    lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, overrides, env, r, a, 0);
    let off = (a as int) - (base as int);
    if let Some(ab) = spec_lookup_override_opt(overrides, r as u8, off) {
        lemma_lookup_override_some_in_seq(overrides, r as u8, off, ab);
        let oi = choose|oi: int|
            0 <= oi < overrides.len()
            && (#[trigger] overrides[oi]).region_idx == (r as u8)
            && (overrides[oi].off as int) == off
            && overrides[oi].val == ab;
        assert(overrides[oi].region_idx == prs[pj].region_idx);
        assert(!(ab is Param) && !(ab is CallerXmm));
    }
}

/// M3 single-address byte preservation across `Call` return (`apply_m3_callee_return_state_exec`).
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
proof fn lemma_m3_callee_ret_single_addr_matches(
    caller_nodes: Seq<SymNode>,
    caller_regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    callee: FuncCert<'_>,
    callee_exit_prs: Seq<PubMemRange>,
    untouched_callee_regions: u64,
    vs_entry: Seq<u16>,
    binds: Seq<CalleeRegionBind>,
    post_push_core: SymCoreState,
    post_push_ovs: Seq<TrackedMemByte>,
    post_wipe_ovs: Seq<TrackedMemByte>,
    res_core: SymCoreState,
    final_ovs: Seq<TrackedMemByte>,
    post_push_prs: Seq<PubMemRange>,
    post_wipe_prs: Seq<PubMemRange>,
    final_prs: Seq<PubMemRange>,
    env_pp: PubEnv,
    env_ret: PubEnv,
    exit_cal_env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    s1_cal_ret: SpecConcreteState,
    s2_cal_ret: SpecConcreteState,
    a: u64,
    single_trace: bool,
)
    requires
        spec_func_wf(callee, rdata_base, rdata),
        spec_pub_ranges_wf(callee_exit_prs, callee.regions@, callee.func_nodes@.len() as int),
        spec_no_param_ov_on_pub_ranges(callee.exit_overrides@, callee_exit_prs),
        spec_untouched_mask_wf(untouched_callee_regions, callee.regions@),
        spec_regions_wf(caller_regions, caller_nodes.len() as int),
        vs_entry.len() == (callee.num_func_vars as nat),
        binds.len() == callee.regions@.len(),
        forall|cr: int| 0 <= cr < binds.len() ==> (
            ((#[trigger] binds[cr]).caller_region_idx as int) < caller_regions.len()
            && (spec_region_is_writable(callee.regions@[cr].kind)
                ==> spec_region_is_writable(caller_regions[binds[cr].caller_region_idx as int].kind))
        ),
        spec_overrides_wf(post_push_ovs, caller_regions.len() as int, caller_nodes.len() as int),
        spec_overrides_default_compat(caller_regions, post_push_ovs),
        spec_pub_ranges_wf(post_push_prs, caller_regions, caller_nodes.len() as int),
        spec_pub_ranges_wf(final_prs, caller_regions, caller_nodes.len() as int),
        spec_no_param_ov_on_pub_ranges(post_push_ovs, post_push_prs),
        spec_no_param_ov_on_pub_ranges(final_ovs, final_prs),
        spec_regions_env_valid(caller_nodes, caller_regions, rdata_base, rdata, env_pp),
        spec_regions_env_valid(caller_nodes, caller_regions, rdata_base, rdata, env_ret),
        spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata, exit_cal_env),
        exit_cal_env.vars.len() >= (callee.num_func_vars as nat),
        exit_cal_env.pub_mem == env_ret.pub_mem,
        forall|v: int| 0 <= v < (callee.num_func_vars as int) ==>
            #[trigger] exit_cal_env.vars[v] == spec_subst_env(caller_nodes, vs_entry, env_ret).vars[v],
        env_ret.pub_mem == env_pp.pub_mem,
        env_ret.rw_pub_mem == s1_cal_ret.mem,
        s1_cal_ret.mem_dma == s1_m.mem_dma,
        s2_cal_ret.mem_dma == s2_m.mem_dma,
        forall|k: int| 0 <= k < post_push_ovs.len() ==>
            #[trigger] spec_instantiate_byte(caller_nodes, post_push_ovs[k].val, env_ret)
                == spec_instantiate_byte(caller_nodes, post_push_ovs[k].val, env_pp),
        forall|r: int| 0 <= r < caller_regions.len() ==> (
            spec_region_base(caller_nodes, #[trigger] caller_regions[r], env_ret)
                == spec_region_base(caller_nodes, caller_regions[r], env_pp)
            && spec_region_len(caller_nodes, caller_regions[r], env_ret)
                == spec_region_len(caller_nodes, caller_regions[r], env_pp)
            && match caller_regions[r].kind {
                RegionKind::StackRetAddr { ret_node } =>
                    spec_eval_node(caller_nodes, ret_node as nat, env_ret)
                        == spec_eval_node(caller_nodes, ret_node as nat, env_pp),
                _ => true,
            }
        ),
        forall|cr: int| 0 <= cr < callee.regions@.len() ==> (
            spec_callee_bind_geom_ok(
                caller_nodes, caller_regions, callee.func_nodes@, vs_entry,
                #[trigger] callee.regions@[cr], binds[cr], env_ret,
            )
            && spec_m3_callee_bind_default_ok(
                caller_nodes, caller_regions, post_push_ovs, post_push_prs, callee.func_nodes@, vs_entry,
                callee.regions@[cr], binds[cr], env_ret, single_trace,
            )
        ),
        forall|qr: u8, qo: int| ({
            let cur_v = #[trigger] spec_lookup_override_opt(post_wipe_ovs, qr, qo);
            cur_v.is_none() || cur_v == spec_lookup_override_opt(post_push_ovs, qr, qo)
        }),
        forall|k: int, qo: int|
            0 <= k < callee.regions@.len()
                && spec_region_is_writable((#[trigger] callee.regions@[k]).kind)
                && !spec_mask_has_region(untouched_callee_regions, k)
            ==> ({
                let env_cal = spec_subst_env(caller_nodes, vs_entry, env_ret);
                let c_reg = callee.regions@[k];
                let bind = binds[k];
                let hr = bind.caller_region_idx;
                let cb = spec_region_base(callee.func_nodes@, c_reg, env_cal);
                let cl = spec_region_len(callee.func_nodes@, c_reg, env_cal);
                let hb = spec_region_base(caller_nodes, caller_regions[hr as int], env_ret);
                (cl > 0u64
                    && spec_region_uses_overrides(caller_regions[hr as int].kind)
                    && (cb as int) <= (hb as int) + qo
                    && (hb as int) + qo < (cb as int) + (cl as int))
                ==> (#[trigger] spec_lookup_override_opt(post_wipe_ovs, binds[k].caller_region_idx, qo)).is_none()
            }),
        forall|qr: u8, qo: int| ({
            let cur_opt = #[trigger] spec_lookup_override_opt(final_ovs, qr, qo);
            cur_opt == spec_lookup_override_opt(post_wipe_ovs, qr, qo)
                || (cur_opt.is_some()
                    && exists|cr_t: int, c_off_t: int|
                        0 <= cr_t < callee.regions@.len()
                        && binds[cr_t].caller_region_idx == qr
                        && spec_region_uses_overrides((#[trigger] callee.regions@[cr_t]).kind)
                        && ({
                            let env_cal = spec_subst_env(caller_nodes, vs_entry, env_ret);
                            let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                            let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                            let hb = spec_region_base(caller_nodes, caller_regions[qr as int], env_ret);
                            let cal_opt = #[trigger] spec_lookup_override_opt(callee.exit_overrides@, cr_t as u8, c_off_t);
                            0 <= c_off_t && c_off_t < (cl as int)
                                && (hb as int) + qo == (cb as int) + c_off_t
                                && cal_opt.is_some()
                                && !(cal_opt.unwrap() is Param)
                                && !(cal_opt.unwrap() is CallerXmm)
                                && spec_instantiate_byte(caller_nodes, cur_opt.unwrap(), env_ret)
                                    == spec_instantiate_byte(callee.func_nodes@, cal_opt.unwrap(), exit_cal_env)
                        }))
        }),
        (spec_addr_in_pub_ranges(caller_nodes, caller_regions, final_prs, env_ret, a)
            ==> (
                spec_addr_in_pub_ranges(caller_nodes, caller_regions, post_wipe_prs, env_ret, a)
                || spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_exit_prs, exit_cal_env, a)
            )),
        (spec_addr_in_pub_ranges(caller_nodes, caller_regions, post_wipe_prs, env_ret, a)
            ==> (
                (
                    !spec_func_entry_rel(callee, spec_subst_env(caller_nodes, vs_entry, env_ret)).mem_writable[a]
                    || spec_addr_in_region_mask(
                        callee.func_nodes@,
                        callee.regions@,
                        untouched_callee_regions,
                        spec_subst_env(caller_nodes, vs_entry, env_ret),
                        a,
                    )
                    || spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_exit_prs, exit_cal_env, a)
                    || spec_addr_in_pub_unknown_exit_region(
                        callee.func_nodes@,
                        callee.regions@,
                        callee.exit_overrides@,
                        spec_subst_env(caller_nodes, vs_entry, env_ret),
                        a,
                    )
                )
                && spec_addr_in_pub_ranges(caller_nodes, caller_regions, post_push_prs, env_pp, a)
            )),
        ({
            let rel_pp_m1 = spec_instantiate_rel(
                caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags,
                post_push_core.rip, post_push_ovs, env_pp,
            );
            let rel_pp_w = spec_with_pub_ranges(caller_nodes, caller_regions, post_push_prs, env_pp, rel_pp_m1);
            let rel_res_m1 = spec_instantiate_rel(
                caller_nodes, caller_regions, res_core.regs@, res_core.flags, res_core.rip, final_ovs, env_ret,
            );
            let env_cal = spec_subst_env(caller_nodes, vs_entry, env_ret);
            let rel_cal_in = spec_func_entry_rel(callee, env_cal);
            let rel_cal_out_m1 = spec_func_exit_rel(callee, exit_cal_env);
            let rel_cal_out_w = spec_with_pub_ranges(
                callee.func_nodes@, callee.regions@, callee_exit_prs, exit_cal_env, rel_cal_out_m1,
            );
            rel_res_m1.mem_readable[a]
                && rel_res_m1.mem_readable == rel_pp_m1.mem_readable
                && rel_res_m1.mem_dma == rel_pp_m1.mem_dma
                && rel_matches(rel_pp_m1, param_env1, s1_m)
                && rel_matches(rel_pp_m1, param_env2, s2_m)
                && rel_matches(rel_pp_w, param_env1, s1_m)
                && rel_matches(rel_pp_w, param_env2, s2_m)
                && rel_matches(rel_cal_out_w, spec_callee_param_env(callee, s1_m), s1_cal_ret)
                && rel_matches(rel_cal_out_w, spec_callee_param_env(callee, s2_m), s2_cal_ret)
                && (!rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==> s1_cal_ret.mem[a] == s1_m.mem[a])
                && (!rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==> s2_cal_ret.mem[a] == s2_m.mem[a])
                && (!rel_cal_in.mem_writable[a] && s1_m.mem_dma[a] == s2_m.mem_dma[a] && s1_m.mem[a] == s2_m.mem[a]
                    ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
                && (single_trace ==> s1_m == s2_m && param_env1 == param_env2 && s1_cal_ret == s2_cal_ret)
                && spec_untouched_mem_holds(
                    callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s1_m, s1_cal_ret,
                )
                && spec_untouched_mem_holds(
                    callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s2_m, s2_cal_ret,
                )
        }),
    ensures
        ({
            let rel_res_m1 = spec_instantiate_rel(
                caller_nodes, caller_regions, res_core.regs@, res_core.flags, res_core.rip, final_ovs, env_ret,
            );
            let rel_res_w = spec_with_pub_ranges(
                caller_nodes, caller_regions, final_prs, env_ret, rel_res_m1,
            );
            s1_cal_ret.mem_dma[a] == rel_res_w.mem_dma[a]
                && s2_cal_ret.mem_dma[a] == rel_res_w.mem_dma[a]
                && sec_byte_matches(rel_res_w.mem[a], param_env1, s1_cal_ret.mem[a])
                && sec_byte_matches(rel_res_w.mem[a], param_env2, s2_cal_ret.mem[a])
        }),
{
    let env_cal = spec_subst_env(caller_nodes, vs_entry, env_ret);
    let csub = callee.func_nodes@.subrange(0, callee.entry_func_node_len as int);
    let rel_pp = spec_instantiate_rel(
        caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags,
        post_push_core.rip, post_push_ovs, env_pp,
    );
    let rel_cal_in = spec_func_entry_rel(callee, env_cal);
    let rel_cal_out = spec_func_exit_rel(callee, exit_cal_env);
    let rel_cal_out_w = spec_with_pub_ranges(
        callee.func_nodes@, callee.regions@, callee_exit_prs, exit_cal_env, rel_cal_out,
    );
    let rel_res = spec_instantiate_rel(
        caller_nodes, caller_regions, res_core.regs@, res_core.flags, res_core.rip, final_ovs, env_ret,
    );
    let rel_res_w = spec_with_pub_ranges(
        caller_nodes, caller_regions, final_prs, env_ret, rel_res,
    );
    lemma_all_u64_contains(a);
    assert(rel_cal_out.regs.len() == 128);
    lemma_with_pub_ranges_subsumes_base(
        callee.func_nodes@, callee.regions@, callee_exit_prs, exit_cal_env, rel_cal_out,
    );
    lemma_rel_subsumes_matches(rel_cal_out, rel_cal_out_w, spec_callee_param_env(callee, s1_m), s1_cal_ret);
    lemma_rel_subsumes_matches(rel_cal_out, rel_cal_out_w, spec_callee_param_env(callee, s2_m), s2_cal_ret);

    assert(rel_pp.mem_readable[a]);
    assert(rel_res.mem_dma[a] == rel_pp.mem_dma[a]);
    assert(s1_m.mem_dma[a] == rel_pp.mem_dma[a] && s2_m.mem_dma[a] == rel_pp.mem_dma[a]);
    let hr = choose|r: int| 0 <= r < caller_regions.len() && spec_region_contains(
        spec_region_base(caller_nodes, #[trigger] caller_regions[r], env_ret),
        spec_region_len(caller_nodes, caller_regions[r], env_ret),
        a,
    );
    assert(spec_region_base(caller_nodes, caller_regions[hr], env_ret) == spec_region_base(caller_nodes, caller_regions[hr], env_pp));
    assert(spec_region_len(caller_nodes, caller_regions[hr], env_ret) == spec_region_len(caller_nodes, caller_regions[hr], env_pp));
    lemma_scan_region_byte_exact(caller_nodes, caller_regions, rdata_base, rdata, final_ovs, env_ret, hr, a, 0);
    lemma_scan_region_byte_exact(caller_nodes, caller_regions, rdata_base, rdata, post_push_ovs, env_pp, hr, a, 0);
    let h_reg = caller_regions[hr];
    let hb = spec_region_base(caller_nodes, h_reg, env_ret);
    let hl = spec_region_len(caller_nodes, h_reg, env_ret);
    let qo = (a as int) - (hb as int);
    assert(spec_region_wf(h_reg, caller_nodes.len() as int));
    assert(0 <= hr && hr <= 255);
    assert(((hr as u8) as int) == hr);

    match h_reg.kind {
        RegionKind::SecretRo => {}
        RegionKind::ImageRdata | RegionKind::PublicRo | RegionKind::StackRetAddr { .. } => {
            assert(!spec_region_is_writable(h_reg.kind));
            if rel_cal_in.mem_writable[a] {
                let cw = choose|cw: int| 0 <= cw < callee.regions@.len()
                    && spec_region_is_writable((#[trigger] callee.regions@[cw]).kind)
                    && spec_region_contains(
                        spec_region_base(callee.func_nodes@, callee.regions@[cw], env_cal),
                        spec_region_len(callee.func_nodes@, callee.regions@[cw], env_cal),
                        a,
                    );
                let hw = binds[cw].caller_region_idx as int;
                assert(spec_callee_bind_geom_ok(caller_nodes, caller_regions, callee.func_nodes@, vs_entry, callee.regions@[cw], binds[cw], env_ret));
                assert(spec_region_is_writable(caller_regions[hw].kind));
                assert(hw != hr);
                assert(!spec_regions_may_overlap(caller_regions[hr].kind, caller_regions[hw].kind));
                assert(spec_ranges_disjoint(
                    hb, hl as nat,
                    spec_region_base(caller_nodes, caller_regions[hw], env_ret),
                    spec_region_len(caller_nodes, caller_regions[hw], env_ret) as nat,
                ));
                assert(false);
            }
            if rel_pp.mem_dma[a] {
                let rdma = choose|rdma: int| 0 <= rdma < caller_regions.len()
                    && (#[trigger] caller_regions[rdma]).is_dma
                    && spec_region_contains(
                        spec_region_base(caller_nodes, caller_regions[rdma], env_pp),
                        spec_region_len(caller_nodes, caller_regions[rdma], env_pp),
                        a,
                    );
                assert(spec_region_wf(caller_regions[rdma], caller_nodes.len() as int));
                assert(caller_regions[rdma].kind == RegionKind::BufferRw || caller_regions[rdma].kind == RegionKind::StackArgRo);
                assert(rdma != hr);
                assert(!spec_regions_may_overlap(h_reg.kind, caller_regions[rdma].kind));
                assert(spec_ranges_disjoint(
                    hb, hl as nat,
                    spec_region_base(caller_nodes, caller_regions[rdma], env_pp),
                    spec_region_len(caller_nodes, caller_regions[rdma], env_pp) as nat,
                ));
                assert(false);
            }
            if let RegionKind::StackRetAddr { ret_node } = h_reg.kind {
                assert(spec_eval_node(caller_nodes, ret_node as nat, env_ret) == spec_eval_node(caller_nodes, ret_node as nat, env_pp));
            }
            assert(rel_res.mem[a] == rel_pp.mem[a]);
            assert(!s1_m.mem_dma[a] && !s2_m.mem_dma[a]);
            assert(s1_cal_ret.mem[a] == s1_m.mem[a] && s2_cal_ret.mem[a] == s2_m.mem[a]);
            assert(sec_byte_matches(rel_pp.mem[a], param_env1, s1_m.mem[a]));
            assert(sec_byte_matches(rel_pp.mem[a], param_env2, s2_m.mem[a]));
        }
        RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
            match spec_lookup_override_opt(final_ovs, hr as u8, qo) {
                Some(cur_v) => {
                    if cur_v == AbsByte::Secret {
                    } else if Some(cur_v) == spec_lookup_override_opt(post_wipe_ovs, hr as u8, qo) {
                        assert(spec_lookup_override_opt(post_push_ovs, hr as u8, qo) == Some(cur_v));
                        lemma_lookup_override_some_in_seq(post_push_ovs, hr as u8, qo, cur_v);
                        let oi = choose|oi: int| 0 <= oi < post_push_ovs.len()
                            && (#[trigger] post_push_ovs[oi]).region_idx == (hr as u8)
                            && (post_push_ovs[oi].off as int) == qo
                            && post_push_ovs[oi].val == cur_v;
                        assert(spec_instantiate_byte(caller_nodes, post_push_ovs[oi].val, env_ret)
                            == spec_instantiate_byte(caller_nodes, post_push_ovs[oi].val, env_pp));
                        assert(rel_res.mem[a] == rel_pp.mem[a]);
                        assert(!caller_regions[post_push_ovs[oi].region_idx as int].is_dma);
                        if rel_pp.mem_dma[a] {
                            let rdma = choose|rdma: int| 0 <= rdma < caller_regions.len()
                                && (#[trigger] caller_regions[rdma]).is_dma
                                && spec_region_contains(
                                    spec_region_base(caller_nodes, caller_regions[rdma], env_pp),
                                    spec_region_len(caller_nodes, caller_regions[rdma], env_pp),
                                    a,
                                );
                            assert(spec_region_wf(caller_regions[rdma], caller_nodes.len() as int));
                            assert(caller_regions[rdma].kind == RegionKind::BufferRw || caller_regions[rdma].kind == RegionKind::StackArgRo);
                            assert(rdma != hr);
                            assert(!spec_regions_may_overlap(h_reg.kind, caller_regions[rdma].kind));
                            assert(spec_ranges_disjoint(
                                hb, hl as nat,
                                spec_region_base(caller_nodes, caller_regions[rdma], env_pp),
                                spec_region_len(caller_nodes, caller_regions[rdma], env_pp) as nat,
                            ));
                            assert(false);
                        }
                        if rel_cal_in.mem_writable[a] {
                            let cw = choose|cw: int| 0 <= cw < callee.regions@.len()
                                && spec_region_is_writable((#[trigger] callee.regions@[cw]).kind)
                                && spec_region_contains(
                                    spec_region_base(callee.func_nodes@, callee.regions@[cw], env_cal),
                                    spec_region_len(callee.func_nodes@, callee.regions@[cw], env_cal),
                                    a,
                                );
                            let hw = binds[cw].caller_region_idx as int;
                            assert(spec_callee_bind_geom_ok(caller_nodes, caller_regions, callee.func_nodes@, vs_entry, callee.regions@[cw], binds[cw], env_ret));
                            assert(spec_region_contains(
                                spec_region_base(caller_nodes, caller_regions[hw], env_ret),
                                spec_region_len(caller_nodes, caller_regions[hw], env_ret),
                                a,
                            ));
                            if hw != hr {
                                assert(!spec_regions_may_overlap(caller_regions[hr].kind, caller_regions[hw].kind));
                                assert(spec_ranges_disjoint(
                                    hb, hl as nat,
                                    spec_region_base(caller_nodes, caller_regions[hw], env_ret),
                                    spec_region_len(caller_nodes, caller_regions[hw], env_ret) as nat,
                                ));
                                assert(false);
                            } else {
                                assert(binds[cw].caller_region_idx == (hr as u8));
                                if !spec_mask_has_region(untouched_callee_regions, cw) {
                                    assert(spec_lookup_override_opt(post_wipe_ovs, binds[cw].caller_region_idx, qo).is_none());
                                    assert(spec_lookup_override_opt(post_wipe_ovs, hr as u8, qo).is_none());
                                    assert(false);
                                }
                                assert(spec_region_wf(callee.regions@[cw], csub.len() as int));
                                lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].base_node as nat, env_cal);
                                lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].base_node as nat, exit_cal_env);
                                lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[cw].base_node as nat, exit_cal_env, env_cal);
                                lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].len_node as nat, env_cal);
                                lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].len_node as nat, exit_cal_env);
                                lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[cw].len_node as nat, exit_cal_env, env_cal);
                                assert(spec_addr_in_region_mask(callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, a));
                            }
                        }
                        assert(!s1_m.mem_dma[a] && !s2_m.mem_dma[a]);
                        assert(s1_cal_ret.mem[a] == s1_m.mem[a] && s2_cal_ret.mem[a] == s2_m.mem[a]);
                        assert(sec_byte_matches(rel_pp.mem[a], param_env1, s1_m.mem[a]));
                        assert(sec_byte_matches(rel_pp.mem[a], param_env2, s2_m.mem[a]));
                    } else {
                        let cur_opt_u = spec_lookup_override_opt(final_ovs, hr as u8, qo);
                        assert(cur_opt_u == Some(cur_v));
                        let (cr_t, c_off_t) = choose|cr_t: int, c_off_t: int|
                            0 <= cr_t < callee.regions@.len()
                            && binds[cr_t].caller_region_idx == (hr as u8)
                            && spec_region_uses_overrides((#[trigger] callee.regions@[cr_t]).kind)
                            && ({
                                let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                                let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                                let hb_u = spec_region_base(caller_nodes, caller_regions[(hr as u8) as int], env_ret);
                                let cal_opt = #[trigger] spec_lookup_override_opt(callee.exit_overrides@, cr_t as u8, c_off_t);
                                0 <= c_off_t && c_off_t < (cl as int)
                                    && (hb_u as int) + qo == (cb as int) + c_off_t
                                    && cal_opt.is_some()
                                    && !(cal_opt.unwrap() is Param)
                                    && !(cal_opt.unwrap() is CallerXmm)
                                    && spec_instantiate_byte(caller_nodes, cur_opt_u.unwrap(), env_ret)
                                        == spec_instantiate_byte(callee.func_nodes@, cal_opt.unwrap(), exit_cal_env)
                            });
                        let cal_ab = spec_lookup_override_opt(callee.exit_overrides@, cr_t as u8, c_off_t).unwrap();
                        assert(spec_region_wf(callee.regions@[cr_t], csub.len() as int));
                        lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cr_t].base_node as nat, env_cal);
                        lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cr_t].base_node as nat, exit_cal_env);
                        lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[cr_t].base_node as nat, exit_cal_env, env_cal);
                        lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cr_t].len_node as nat, env_cal);
                        lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cr_t].len_node as nat, exit_cal_env);
                        lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[cr_t].len_node as nat, exit_cal_env, env_cal);
                        let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr_t], exit_cal_env);
                        let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr_t], exit_cal_env);
                        assert(spec_region_contains(cb, cl, a));
                        assert(rel_cal_out.mem_readable[a]);
                        lemma_scan_region_byte_exact(
                            callee.func_nodes@, callee.regions@, rdata_base, rdata,
                            callee.exit_overrides@, exit_cal_env, cr_t, a, 0,
                        );
                        assert((a as int) - (cb as int) == c_off_t);
                        assert(rel_cal_out.mem[a] == spec_instantiate_byte(callee.func_nodes@, cal_ab, exit_cal_env));
                        assert(!(rel_cal_out.mem[a] is Param) && !(rel_cal_out.mem[a] is CallerXmm));
                        assert(rel_res.mem[a] == rel_cal_out.mem[a]);
                        assert(sec_byte_matches(rel_cal_out.mem[a], spec_callee_param_env(callee, s1_m), s1_cal_ret.mem[a]));
                        assert(sec_byte_matches(rel_cal_out.mem[a], spec_callee_param_env(callee, s2_m), s2_cal_ret.mem[a]));
                    }
                }
                None => {
                    if spec_region_default_is_pub(h_reg.default_class, qo) {
                        assert(rel_res.mem[a] == SecByte::Public(s1_cal_ret.mem[a]));
                        if single_trace {
                            assert(s1_cal_ret.mem[a] == s2_cal_ret.mem[a]);
                        } else if rel_cal_in.mem_writable[a] {
                            let cw = choose|cw: int| 0 <= cw < callee.regions@.len()
                                && spec_region_is_writable((#[trigger] callee.regions@[cw]).kind)
                                && spec_region_contains(
                                    spec_region_base(callee.func_nodes@, callee.regions@[cw], env_cal),
                                    spec_region_len(callee.func_nodes@, callee.regions@[cw], env_cal),
                                    a,
                                );
                            let hw = binds[cw].caller_region_idx as int;
                            assert(spec_callee_bind_geom_ok(caller_nodes, caller_regions, callee.func_nodes@, vs_entry, callee.regions@[cw], binds[cw], env_ret));
                            assert(spec_m3_callee_bind_default_ok(caller_nodes, caller_regions, post_push_ovs, post_push_prs, callee.func_nodes@, vs_entry, callee.regions@[cw], binds[cw], env_ret, single_trace));
                            assert(spec_region_contains(
                                spec_region_base(caller_nodes, caller_regions[hw], env_ret),
                                spec_region_len(caller_nodes, caller_regions[hw], env_ret),
                                a,
                            ));
                            if hw != hr {
                                assert(!spec_regions_may_overlap(caller_regions[hr].kind, caller_regions[hw].kind));
                                assert(spec_ranges_disjoint(
                                    hb, hl as nat,
                                    spec_region_base(caller_nodes, caller_regions[hw], env_ret),
                                    spec_region_len(caller_nodes, caller_regions[hw], env_ret) as nat,
                                ));
                                assert(false);
                            }
                            assert(spec_region_wf(callee.regions@[cw], csub.len() as int));
                            lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].base_node as nat, env_cal);
                            lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].base_node as nat, exit_cal_env);
                            lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[cw].base_node as nat, exit_cal_env, env_cal);
                            lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].len_node as nat, env_cal);
                            lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].len_node as nat, exit_cal_env);
                            lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[cw].len_node as nat, exit_cal_env, env_cal);
                            let cb = spec_region_base(callee.func_nodes@, callee.regions@[cw], exit_cal_env);
                            let cl = spec_region_len(callee.func_nodes@, callee.regions@[cw], exit_cal_env);
                            let c_off_a = (a as int) - (cb as int);
                            assert(0 <= c_off_a && c_off_a < (cl as int));
                            assert(((cb as int) - (hb as int)) + c_off_a == qo);
                            assert(spec_region_default_is_pub(callee.regions@[cw].default_class, c_off_a));
                            assert(rel_cal_out.mem_readable[a]);
                            lemma_scan_region_byte_exact(
                                callee.func_nodes@, callee.regions@, rdata_base, rdata,
                                callee.exit_overrides@, exit_cal_env, cw, a, 0,
                            );
                            lemma_region_one_byte_default_pub_is_public(
                                callee.func_nodes@, callee.regions@, cw as u8,
                                callee.exit_overrides@, exit_cal_env, a,
                            );
                            assert(sec_byte_matches(rel_cal_out.mem[a], spec_callee_param_env(callee, s1_m), s1_cal_ret.mem[a]));
                            assert(sec_byte_matches(rel_cal_out.mem[a], spec_callee_param_env(callee, s2_m), s2_cal_ret.mem[a]));
                            assert(s1_cal_ret.mem[a] == s2_cal_ret.mem[a]);
                        } else {
                            lemma_region_one_byte_default_pub_is_public(
                                caller_nodes, caller_regions, hr as u8, post_push_ovs, env_pp, a,
                            );
                            assert(sec_byte_matches(rel_pp.mem[a], param_env1, s1_m.mem[a]));
                            assert(sec_byte_matches(rel_pp.mem[a], param_env2, s2_m.mem[a]));
                            assert(s1_m.mem[a] == s2_m.mem[a]);
                            assert(s1_cal_ret.mem[a] == s2_cal_ret.mem[a]);
                        }
                    }
                }
            }
        }
    }

    if final_prs.len() > 0
        && rel_res.mem[a] == SecByte::Secret
        && spec_addr_in_pub_ranges(caller_nodes, caller_regions, final_prs, env_ret, a)
    {
        if spec_addr_in_pub_ranges(caller_nodes, caller_regions, post_wipe_prs, env_ret, a)
            && (!rel_cal_in.mem_writable[a]
                || spec_addr_in_region_mask(callee.func_nodes@, callee.regions@, untouched_callee_regions, env_cal, a))
        {
            if spec_addr_in_region_mask(callee.func_nodes@, callee.regions@, untouched_callee_regions, env_cal, a) {
                let ru = choose|r: int|
                    0 <= r < callee.regions@.len()
                    && spec_mask_has_region(untouched_callee_regions, r)
                    && spec_region_contains(
                        spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal),
                        spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal),
                        a,
                    );
                assert(spec_region_wf(callee.regions@[ru], csub.len() as int));
                lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[ru].base_node as nat, env_cal);
                lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[ru].base_node as nat, exit_cal_env);
                lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[ru].base_node as nat, exit_cal_env, env_cal);
                lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[ru].len_node as nat, env_cal);
                lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[ru].len_node as nat, exit_cal_env);
                lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[ru].len_node as nat, exit_cal_env, env_cal);
                assert(spec_addr_in_region_mask(callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, a));
                assert(s1_cal_ret.mem[a] == s1_m.mem[a] && s2_cal_ret.mem[a] == s2_m.mem[a]);
            } else {
                assert(!rel_cal_in.mem_writable[a]);
            }
            assert(spec_addr_in_pub_ranges(caller_nodes, caller_regions, post_push_prs, env_pp, a));
            lemma_in_pub_ranges_implies_not_dma(caller_nodes, caller_regions, rdata_base, rdata, post_push_prs, env_pp, a);
            assert(!rel_pp.mem_dma[a]);
            assert(!s1_m.mem_dma[a] && !s2_m.mem_dma[a]);
            reveal(spec_addr_in_pub_ranges);
            let pj = choose|pj: int|
                0 <= pj < post_push_prs.len()
                && spec_addr_in_pub_range(caller_nodes, caller_regions, #[trigger] post_push_prs[pj], env_pp, a);
            lemma_scan_pub_range_byte_not_param(
                caller_nodes, caller_regions, rdata_base, rdata, post_push_ovs, post_push_prs, env_pp, rel_pp, pj, a,
            );
            lemma_with_pub_ranges_in_range_is_pub(
                caller_nodes, caller_regions, post_push_prs, env_pp, rel_pp, param_env1, s1_m, pj, a,
            );
            lemma_with_pub_ranges_in_range_is_pub(
                caller_nodes, caller_regions, post_push_prs, env_pp, rel_pp, param_env2, s2_m, pj, a,
            );
            assert(s1_cal_ret.mem[a] == s2_cal_ret.mem[a]);
        } else if spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_exit_prs, exit_cal_env, a) {
            reveal(spec_addr_in_pub_ranges);
            let cpj = choose|cpj: int|
                0 <= cpj < callee_exit_prs.len()
                && spec_addr_in_pub_range(
                    callee.func_nodes@, callee.regions@, #[trigger] callee_exit_prs[cpj], exit_cal_env, a,
                );
            lemma_scan_pub_range_byte_not_param(
                callee.func_nodes@, callee.regions@, rdata_base, rdata, callee.exit_overrides@,
                callee_exit_prs, exit_cal_env, rel_cal_out, cpj, a,
            );
            lemma_with_pub_ranges_in_range_is_pub(
                callee.func_nodes@, callee.regions@, callee_exit_prs, exit_cal_env,
                rel_cal_out, spec_callee_param_env(callee, s1_m), s1_cal_ret, cpj, a,
            );
            lemma_with_pub_ranges_in_range_is_pub(
                callee.func_nodes@, callee.regions@, callee_exit_prs, exit_cal_env,
                rel_cal_out, spec_callee_param_env(callee, s2_m), s2_cal_ret, cpj, a,
            );
            assert(s1_cal_ret.mem[a] == s2_cal_ret.mem[a]);
        } else {
            assert(spec_addr_in_pub_unknown_exit_region(
                callee.func_nodes@, callee.regions@, callee.exit_overrides@, env_cal, a,
            ));
            let cw = choose|cw: int|
                0 <= cw < callee.regions@.len()
                && (#[trigger] callee.regions@[cw]).default_class == RegionDefault::PubUnknown
                && !callee.regions@[cw].is_dma
                && spec_region_uses_overrides(callee.regions@[cw].kind)
                && spec_region_is_writable(callee.regions@[cw].kind)
                && spec_no_secret_or_param_ov_in_region(callee.exit_overrides@, cw)
                && spec_region_contains(
                    spec_region_base(callee.func_nodes@, callee.regions@[cw], env_cal),
                    spec_region_len(callee.func_nodes@, callee.regions@[cw], env_cal),
                    a,
                );
            assert(spec_region_wf(callee.regions@[cw], csub.len() as int));
            lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].base_node as nat, env_cal);
            lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].base_node as nat, exit_cal_env);
            lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[cw].base_node as nat, exit_cal_env, env_cal);
            lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].len_node as nat, env_cal);
            lemma_eval_node_prefix(csub, callee.func_nodes@, callee.regions@[cw].len_node as nat, exit_cal_env);
            lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, callee.regions@[cw].len_node as nat, exit_cal_env, env_cal);
            assert(spec_region_contains(
                spec_region_base(callee.func_nodes@, callee.regions@[cw], exit_cal_env),
                spec_region_len(callee.func_nodes@, callee.regions@[cw], exit_cal_env),
                a,
            ));
            assert(rel_cal_out.mem_readable[a]);
            lemma_scan_region_byte_exact(
                callee.func_nodes@, callee.regions@, rdata_base, rdata,
                callee.exit_overrides@, exit_cal_env, cw, a, 0,
            );
            let cb = spec_region_base(callee.func_nodes@, callee.regions@[cw], exit_cal_env);
            let c_off_a = (a as int) - (cb as int);
            match spec_lookup_override_opt(callee.exit_overrides@, cw as u8, c_off_a) {
                Some(ab) => {
                    assert(match ab {
                        AbsByte::Const(_) | AbsByte::PubExpr { .. } => true,
                        _ => false,
                    }) by {
                        lemma_lookup_override_no_secret_or_param(
                            callee.exit_overrides@,
                            cw,
                            c_off_a,
                            ab,
                        );
                    };
                }
                None => {
                    lemma_region_one_byte_default_pub_is_public(
                        callee.func_nodes@, callee.regions@, cw as u8,
                        callee.exit_overrides@, exit_cal_env, a,
                    );
                }
            }
            assert(sec_byte_matches(rel_cal_out.mem[a], spec_callee_param_env(callee, s1_m), s1_cal_ret.mem[a]));
            assert(sec_byte_matches(rel_cal_out.mem[a], spec_callee_param_env(callee, s2_m), s2_cal_ret.mem[a]));
            assert(s1_cal_ret.mem[a] == s2_cal_ret.mem[a]);
        }
        assert(rel_res_w.mem[a] == SecByte::Public(s1_cal_ret.mem[a]));
        assert(sec_byte_matches(rel_res_w.mem[a], param_env1, s1_cal_ret.mem[a]));
        assert(sec_byte_matches(rel_res_w.mem[a], param_env2, s2_cal_ret.mem[a]));
    }
}

/// Applies callee exit registers, flags, memory wipes/transfers, and `PubMemRange` wipe/transfers.
#[verifier::spinoff_prover]
#[verifier::rlimit(110)]
fn apply_m3_callee_return_state_exec(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    mapped_post: &[Constraint],
    rdata_base: u64,
    rdata: &[u8],
    callee: &FuncCert<'_>,
    m3_callee: Option<&M3FuncCert<'_>>,
    untouched_callee_regions: u64,
    full_cal_vs: &[u16],
    full_cal_nm: &[u16],
    binds: &[CalleeRegionBind],
    transfers: &[CalleeMemTransfer],
    m3_transfers: &[M3ExitRangeTransfer],
    fallthrough: u64,
    post_push_core: &SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    single_trace: bool,
) -> (res_opt: Option<(SymCoreState, [PubMemRange; MAX_PUB_RANGES], usize)>)
    requires
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_m3_func_opt_wf(*callee, spec_m3_func_opt_of_ref(m3_callee)),
        spec_untouched_mask_wf(untouched_callee_regions, callee.regions@),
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
        forall|cr: int| 0 <= cr < binds@.len() ==> (
            ((#[trigger] binds@[cr]).caller_region_idx as int) < caller_regions@.len()
            && (spec_region_is_writable(callee.regions@[cr].kind)
                ==> spec_region_is_writable(caller_regions@[binds@[cr].caller_region_idx as int].kind))
        ),
        spec_abs_regs_wf(post_push_core.regs@, caller_nodes@.len() as int),
        spec_sym_flags_wf(post_push_core.flags, caller_nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), caller_regions@.len() as int, caller_nodes@.len() as int),
        spec_overrides_default_compat(caller_regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), caller_regions@, caller_nodes@.len() as int),
        spec_no_param_ov_on_pub_ranges(
            old(overrides)@.subrange(0, *old(ov_len) as int),
            pub_ranges@.subrange(0, pr_len as int),
        ),
        forall|env: PubEnv, cr_b: int|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                && 0 <= cr_b < callee.regions@.len()
            ==> (
                spec_callee_bind_geom_ok(
                    caller_nodes@, caller_regions@, callee.func_nodes@,
                    full_cal_vs@.subrange(0, callee.num_func_vars as int),
                    #[trigger] callee.regions@[cr_b], binds@[cr_b], env,
                )
                && spec_m3_callee_bind_default_ok(
                    caller_nodes@, caller_regions@,
                    old(overrides)@.subrange(0, *old(ov_len) as int),
                    pub_ranges@.subrange(0, pr_len as int),
                    callee.func_nodes@,
                    full_cal_vs@.subrange(0, callee.num_func_vars as int),
                    callee.regions@[cr_b], binds@[cr_b], env, single_trace,
                )
            ),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        match res_opt {
            None => true,
            Some((res_core, res_prs, res_pr_len)) => (
                *final(ov_len) <= final(overrides)@.len()
                && res_pr_len <= MAX_PUB_RANGES
                && spec_abs_regs_wf(res_core.regs@, caller_nodes@.len() as int)
                && spec_sym_flags_wf(res_core.flags, caller_nodes@.len() as int)
                && res_core.rip == fallthrough
                && spec_overrides_wf(
                    final(overrides)@.subrange(0, *final(ov_len) as int),
                    caller_regions@.len() as int,
                    caller_nodes@.len() as int,
                )
                && spec_overrides_default_compat(
                    caller_regions@,
                    final(overrides)@.subrange(0, *final(ov_len) as int),
                )
                && spec_pub_ranges_wf(
                    res_prs@.subrange(0, res_pr_len as int),
                    caller_regions@,
                    caller_nodes@.len() as int,
                )
                && spec_no_param_ov_on_pub_ranges(
                    final(overrides)@.subrange(0, *final(ov_len) as int),
                    res_prs@.subrange(0, res_pr_len as int),
                )
                && (forall|env_pp: PubEnv, env_ret: PubEnv, exit_cal_env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>,
                        s1_m: SpecConcreteState, s2_m: SpecConcreteState,
                        s1_cal_ret: SpecConcreteState, s2_cal_ret: SpecConcreteState|
                    #![trigger
                        rel_matches(
                            spec_with_pub_ranges(
                                caller_nodes@, caller_regions@, pub_ranges@.subrange(0, pr_len as int), env_pp,
                                spec_instantiate_rel(
                                    caller_nodes@, caller_regions@, post_push_core.regs@, post_push_core.flags,
                                    post_push_core.rip, old(overrides)@.subrange(0, *old(ov_len) as int), env_pp,
                                ),
                            ),
                            param_env1, s1_m,
                        ),
                        rel_matches(
                            spec_with_pub_ranges(
                                caller_nodes@, caller_regions@, pub_ranges@.subrange(0, pr_len as int), env_pp,
                                spec_instantiate_rel(
                                    caller_nodes@, caller_regions@, post_push_core.regs@, post_push_core.flags,
                                    post_push_core.rip, old(overrides)@.subrange(0, *old(ov_len) as int), env_pp,
                                ),
                            ),
                            param_env2, s2_m,
                        ),
                        rel_matches(
                            spec_with_pub_ranges(
                                callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env,
                                spec_func_exit_rel(*callee, exit_cal_env),
                            ),
                            spec_callee_param_env(*callee, s1_m), s1_cal_ret,
                        ),
                        rel_matches(
                            spec_with_pub_ranges(
                                callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env,
                                spec_func_exit_rel(*callee, exit_cal_env),
                            ),
                            spec_callee_param_env(*callee, s2_m), s2_cal_ret,
                        ),
                        spec_instantiate_rel(
                            caller_nodes@, caller_regions@, res_core.regs@, res_core.flags, res_core.rip,
                            final(overrides)@.subrange(0, *final(ov_len) as int), env_ret,
                        )
                    ]
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_pp)
                        && spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_ret)
                        && spec_all_constraints_hold(caller_nodes@, mapped_post@, env_ret)
                        && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_pp)
                        && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_ret)
                        && env_ret.pub_mem == env_pp.pub_mem
                        && env_ret.rw_pub_mem == s1_cal_ret.mem
                        && (forall|a: u64|
                            #[trigger] spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, pub_ranges@.subrange(0, pr_len as int), env_ret, a)
                            ==> spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, pub_ranges@.subrange(0, pr_len as int), env_pp, a))
                        && (forall|i: int| 0 <= i < 128 ==>
                            #[trigger] spec_instantiate_byte(caller_nodes@, post_push_core.regs@[i], env_ret)
                                == spec_instantiate_byte(caller_nodes@, post_push_core.regs@[i], env_pp))
                        && (forall|k: int| 0 <= k < (*old(ov_len) as int) ==>
                            #[trigger] spec_instantiate_byte(caller_nodes@, old(overrides)@.subrange(0, *old(ov_len) as int)[k].val, env_ret)
                                == spec_instantiate_byte(caller_nodes@, old(overrides)@.subrange(0, *old(ov_len) as int)[k].val, env_pp))
                        && (forall|r: int| 0 <= r < caller_regions@.len() ==> (
                            spec_region_base(caller_nodes@, #[trigger] caller_regions@[r], env_ret)
                                == spec_region_base(caller_nodes@, caller_regions@[r], env_pp)
                            && spec_region_len(caller_nodes@, caller_regions@[r], env_ret)
                                == spec_region_len(caller_nodes@, caller_regions@[r], env_pp)
                            && match caller_regions@[r].kind {
                                RegionKind::StackRetAddr { ret_node } =>
                                    spec_eval_node(caller_nodes@, ret_node as nat, env_ret)
                                        == spec_eval_node(caller_nodes@, ret_node as nat, env_pp),
                                _ => true,
                            }
                        ))
                        && ({
                            let env_cal = spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env_ret);
                            let env_cal_exit_sub = spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_exit_vars as int), env_ret);
                            spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                                && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                                && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                                    #[trigger] exit_cal_env.vars[v] == env_cal_exit_sub.vars[v])
                                && exit_cal_env.pub_mem == env_ret.pub_mem
                        })
                        && s1_cal_ret.rip == fallthrough
                        && s2_cal_ret.rip == fallthrough
                        && s1_cal_ret.mem_dma == s1_m.mem_dma
                        && s2_cal_ret.mem_dma == s2_m.mem_dma
                        && rel_matches(
                            spec_with_pub_ranges(
                                caller_nodes@, caller_regions@, pub_ranges@.subrange(0, pr_len as int), env_pp,
                                spec_instantiate_rel(
                                    caller_nodes@, caller_regions@, post_push_core.regs@, post_push_core.flags,
                                    post_push_core.rip, old(overrides)@.subrange(0, *old(ov_len) as int), env_pp,
                                ),
                            ),
                            param_env1, s1_m,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                caller_nodes@, caller_regions@, pub_ranges@.subrange(0, pr_len as int), env_pp,
                                spec_instantiate_rel(
                                    caller_nodes@, caller_regions@, post_push_core.regs@, post_push_core.flags,
                                    post_push_core.rip, old(overrides)@.subrange(0, *old(ov_len) as int), env_pp,
                                ),
                            ),
                            param_env2, s2_m,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env,
                                spec_func_exit_rel(*callee, exit_cal_env),
                            ),
                            spec_callee_param_env(*callee, s1_m), s1_cal_ret,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env,
                                spec_func_exit_rel(*callee, exit_cal_env),
                            ),
                            spec_callee_param_env(*callee, s2_m), s2_cal_ret,
                        )
                        && (forall|a: u64|
                            !#[trigger] spec_func_entry_rel(*callee, spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env_ret)).mem_writable[a]
                                && !s1_m.mem_dma[a]
                            ==> s1_cal_ret.mem[a] == s1_m.mem[a])
                        && (forall|a: u64|
                            !#[trigger] spec_func_entry_rel(*callee, spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env_ret)).mem_writable[a]
                                && !s2_m.mem_dma[a]
                            ==> s2_cal_ret.mem[a] == s2_m.mem[a])
                        && (forall|a: u64|
                            !#[trigger] spec_func_entry_rel(*callee, spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env_ret)).mem_writable[a]
                                && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                                && s1_m.mem[a] == s2_m.mem[a]
                            ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
                        && (single_trace ==> s1_m == s2_m && param_env1 == param_env2 && s1_cal_ret == s2_cal_ret)
                        && spec_untouched_mem_holds(
                            callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s1_m, s1_cal_ret,
                        )
                        && spec_untouched_mem_holds(
                            callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s2_m, s2_cal_ret,
                        )
                    ==> ({
                        let s1_res = SpecConcreteState {
                            mem_readable: s1_m.mem_readable,
                            mem_writable: s1_m.mem_writable,
                            mem_sink: s1_m.mem_sink,
                            ..s1_cal_ret
                        };
                        let s2_res = SpecConcreteState {
                            mem_readable: s2_m.mem_readable,
                            mem_writable: s2_m.mem_writable,
                            mem_sink: s2_m.mem_sink,
                            ..s2_cal_ret
                        };
                        let rel_res_m1 = spec_instantiate_rel(
                            caller_nodes@, caller_regions@, res_core.regs@, res_core.flags,
                            res_core.rip, final(overrides)@.subrange(0, *final(ov_len) as int), env_ret,
                        );
                        let rel_res_w = spec_with_pub_ranges(
                            caller_nodes@, caller_regions@, res_prs@.subrange(0, res_pr_len as int), env_ret, rel_res_m1,
                        );
                        rel_matches(rel_res_w, param_env1, s1_res)
                            && rel_matches(rel_res_w, param_env2, s2_res)
                    }))
            ),
        },
{
    let ghost post_push_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
    let ghost post_push_prs = pub_ranges@.subrange(0, pr_len as int);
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

    let Some(res_regs) = map_callee_exit_regs_exec(
        caller_nodes, caller_num_vars, callee, rdata_base, rdata,
        full_cal_vs, full_cal_nm, post_push_core,
    ) else {
        return None;
    };

    let ef = callee.exit_core.flags;
    let res_flags = callee_ret_map_flags_exec(
        ef, full_cal_nm, Ghost(fn_len as int), Ghost(caller_nodes@.len() as int),
    );

    wipe_callee_writable_regions_m3_exec(
        caller_nodes, caller_num_vars, caller_regions, caller_steps,
        rdata_base, rdata, callee, full_cal_vs, full_cal_nm, binds, untouched_callee_regions, overrides, ov_len,
    );
    let ghost post_wipe_ovs = overrides@.subrange(0, *ov_len as int);

    if !apply_callee_mem_transfers_exec(
        caller_nodes, caller_num_vars, caller_regions, caller_steps,
        rdata_base, rdata, callee, full_cal_vs, full_cal_nm, binds, transfers, overrides, ov_len,
    ) {
        return None;
    }

    let (mut res_prs, mut res_pr_len) = wipe_callee_writable_pub_ranges_exec(
        caller_nodes, caller_num_vars, caller_regions, caller_steps,
        rdata_base, rdata, callee, m3_func_or_empty(m3_callee).exit_pub_ranges, full_cal_vs, full_cal_nm, binds, untouched_callee_regions, pub_ranges, pr_len,
    );
    let ghost post_wipe_prs = res_prs@.subrange(0, res_pr_len as int);

    if !apply_m3_exit_range_transfers_exec(
        caller_nodes, caller_num_vars, caller_regions, caller_steps, mapped_post,
        rdata_base, rdata, callee, m3_func_or_empty(m3_callee).exit_pub_ranges, full_cal_vs, full_cal_nm, binds,
        m3_transfers, &mut res_prs, &mut res_pr_len,
    ) {
        return None;
    }

    if !check_no_param_ov_on_pub_range_slice_exec(overrides, *ov_len, &res_prs[0..res_pr_len]) {
        return None;
    }

    let res_core = SymCoreState {
        regs: res_regs,
        flags: res_flags,
        rip: fallthrough,
    };

    proof {
        let final_ovs = overrides@.subrange(0, *ov_len as int);
        let final_prs = res_prs@.subrange(0, res_pr_len as int);
        assert(res_prs@[0..res_pr_len as int] =~= final_prs);
        assert forall|env_pp: PubEnv, env_ret: PubEnv, exit_cal_env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState,
                s1_cal_ret: SpecConcreteState, s2_cal_ret: SpecConcreteState|
            #![trigger
                rel_matches(
                    spec_with_pub_ranges(
                        caller_nodes@, caller_regions@, post_push_prs, env_pp,
                        spec_instantiate_rel(
                            caller_nodes@, caller_regions@, post_push_core.regs@, post_push_core.flags,
                            post_push_core.rip, post_push_ovs, env_pp,
                        ),
                    ),
                    param_env1, s1_m,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        caller_nodes@, caller_regions@, post_push_prs, env_pp,
                        spec_instantiate_rel(
                            caller_nodes@, caller_regions@, post_push_core.regs@, post_push_core.flags,
                            post_push_core.rip, post_push_ovs, env_pp,
                        ),
                    ),
                    param_env2, s2_m,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env,
                        spec_func_exit_rel(*callee, exit_cal_env),
                    ),
                    spec_callee_param_env(*callee, s1_m), s1_cal_ret,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env,
                        spec_func_exit_rel(*callee, exit_cal_env),
                    ),
                    spec_callee_param_env(*callee, s2_m), s2_cal_ret,
                ),
                spec_instantiate_rel(
                    caller_nodes@, caller_regions@, res_core.regs@, res_core.flags, res_core.rip, final_ovs, env_ret,
                )
            ]
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_pp)
                && spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_ret)
                && spec_all_constraints_hold(caller_nodes@, mapped_post@, env_ret)
                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_pp)
                && spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_ret)
                && env_ret.pub_mem == env_pp.pub_mem
                && env_ret.rw_pub_mem == s1_cal_ret.mem
                && (forall|a: u64|
                    #[trigger] spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, post_push_prs, env_ret, a)
                    ==> spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, post_push_prs, env_pp, a))
                && (forall|i: int| 0 <= i < 128 ==>
                    #[trigger] spec_instantiate_byte(caller_nodes@, post_push_core.regs@[i], env_ret)
                        == spec_instantiate_byte(caller_nodes@, post_push_core.regs@[i], env_pp))
                && (forall|k: int| 0 <= k < post_push_ovs.len() ==>
                    #[trigger] spec_instantiate_byte(caller_nodes@, post_push_ovs[k].val, env_ret)
                        == spec_instantiate_byte(caller_nodes@, post_push_ovs[k].val, env_pp))
                && (forall|r: int| 0 <= r < caller_regions@.len() ==> (
                    spec_region_base(caller_nodes@, #[trigger] caller_regions@[r], env_ret)
                        == spec_region_base(caller_nodes@, caller_regions@[r], env_pp)
                    && spec_region_len(caller_nodes@, caller_regions@[r], env_ret)
                        == spec_region_len(caller_nodes@, caller_regions@[r], env_pp)
                    && match caller_regions@[r].kind {
                        RegionKind::StackRetAddr { ret_node } =>
                            spec_eval_node(caller_nodes@, ret_node as nat, env_ret)
                                == spec_eval_node(caller_nodes@, ret_node as nat, env_pp),
                        _ => true,
                    }
                ))
                && ({
                    let env_cal = spec_subst_env(caller_nodes@, vs_entry, env_ret);
                    let env_cal_exit_sub = spec_subst_env(caller_nodes@, vs_exit, env_ret);
                    spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal)
                        && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                        && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                            #[trigger] exit_cal_env.vars[v] == env_cal_exit_sub.vars[v])
                        && exit_cal_env.pub_mem == env_ret.pub_mem
                })
                && s1_cal_ret.rip == fallthrough
                && s2_cal_ret.rip == fallthrough
                && s1_cal_ret.mem_dma == s1_m.mem_dma
                && s2_cal_ret.mem_dma == s2_m.mem_dma
                && rel_matches(
                    spec_with_pub_ranges(
                        caller_nodes@, caller_regions@, post_push_prs, env_pp,
                        spec_instantiate_rel(
                            caller_nodes@, caller_regions@, post_push_core.regs@, post_push_core.flags,
                            post_push_core.rip, post_push_ovs, env_pp,
                        ),
                    ),
                    param_env1, s1_m,
                )
                && rel_matches(
                    spec_with_pub_ranges(
                        caller_nodes@, caller_regions@, post_push_prs, env_pp,
                        spec_instantiate_rel(
                            caller_nodes@, caller_regions@, post_push_core.regs@, post_push_core.flags,
                            post_push_core.rip, post_push_ovs, env_pp,
                        ),
                    ),
                    param_env2, s2_m,
                )
                && rel_matches(
                    spec_with_pub_ranges(
                        callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env,
                        spec_func_exit_rel(*callee, exit_cal_env),
                    ),
                    spec_callee_param_env(*callee, s1_m), s1_cal_ret,
                )
                && rel_matches(
                    spec_with_pub_ranges(
                        callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env,
                        spec_func_exit_rel(*callee, exit_cal_env),
                    ),
                    spec_callee_param_env(*callee, s2_m), s2_cal_ret,
                )
                && (forall|a: u64|
                    !#[trigger] spec_func_entry_rel(*callee, spec_subst_env(caller_nodes@, vs_entry, env_ret)).mem_writable[a]
                        && !s1_m.mem_dma[a]
                    ==> s1_cal_ret.mem[a] == s1_m.mem[a])
                && (forall|a: u64|
                    !#[trigger] spec_func_entry_rel(*callee, spec_subst_env(caller_nodes@, vs_entry, env_ret)).mem_writable[a]
                        && !s2_m.mem_dma[a]
                    ==> s2_cal_ret.mem[a] == s2_m.mem[a])
                && (forall|a: u64|
                    !#[trigger] spec_func_entry_rel(*callee, spec_subst_env(caller_nodes@, vs_entry, env_ret)).mem_writable[a]
                        && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                        && s1_m.mem[a] == s2_m.mem[a]
                    ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
                && (single_trace ==> s1_m == s2_m && param_env1 == param_env2 && s1_cal_ret == s2_cal_ret)
                && spec_untouched_mem_holds(
                    callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s1_m, s1_cal_ret,
                )
                && spec_untouched_mem_holds(
                    callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s2_m, s2_cal_ret,
                )
            implies ({
                let s1_res = SpecConcreteState {
                    mem_readable: s1_m.mem_readable,
                    mem_writable: s1_m.mem_writable,
                    mem_sink: s1_m.mem_sink,
                    ..s1_cal_ret
                };
                let s2_res = SpecConcreteState {
                    mem_readable: s2_m.mem_readable,
                    mem_writable: s2_m.mem_writable,
                    mem_sink: s2_m.mem_sink,
                    ..s2_cal_ret
                };
                let rel_res_m1 = spec_instantiate_rel(
                    caller_nodes@, caller_regions@, res_core.regs@, res_core.flags,
                    res_core.rip, final_ovs, env_ret,
                );
                let rel_res_w = spec_with_pub_ranges(
                    caller_nodes@, caller_regions@, final_prs, env_ret, rel_res_m1,
                );
                rel_matches(rel_res_w, param_env1, s1_res)
                    && rel_matches(rel_res_w, param_env2, s2_res)
            })
        by {
            let env_cal = spec_subst_env(caller_nodes@, vs_entry, env_ret);
            let env_cal_exit_sub = spec_subst_env(caller_nodes@, vs_exit, env_ret);
            let csub = callee.func_nodes@.subrange(0, callee.entry_func_node_len as int);
            assert forall|v: int| 0 <= v < (callee.num_func_vars as int) implies #[trigger] exit_cal_env.vars[v] == env_cal.vars[v] by {
                assert(vs_exit[v] == vs_entry[v]);
                assert(env_cal_exit_sub.vars[v] == env_cal.vars[v]);
            };
            lemma_regions_prefix_env_invariant(
                csub, callee.num_func_vars as nat, callee.func_nodes@, callee.func_nodes@,
                callee.regions@, rdata_base, rdata@, exit_cal_env, env_cal,
            );
            let rel_pp = spec_instantiate_rel(
                caller_nodes@, caller_regions@, post_push_core.regs@, post_push_core.flags,
                post_push_core.rip, post_push_ovs, env_pp,
            );
            let rel_pp_w = spec_with_pub_ranges(caller_nodes@, caller_regions@, post_push_prs, env_pp, rel_pp);
            let rel_cal_in = spec_func_entry_rel(*callee, env_cal);
            let rel_cal_out = spec_func_exit_rel(*callee, exit_cal_env);
            let rel_cal_out_w = spec_with_pub_ranges(
                callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env, rel_cal_out,
            );
            let rel_res_m1 = spec_instantiate_rel(
                caller_nodes@, caller_regions@, res_core.regs@, res_core.flags,
                res_core.rip, final_ovs, env_ret,
            );
            let rel_res_w = spec_with_pub_ranges(
                caller_nodes@, caller_regions@, final_prs, env_ret, rel_res_m1,
            );
            assert(rel_pp.regs.len() == 128);
            assert(rel_cal_out.regs.len() == 128);
            assert(rel_res_m1.regs.len() == 128);
            lemma_with_pub_ranges_subsumes_base(caller_nodes@, caller_regions@, post_push_prs, env_pp, rel_pp);
            lemma_rel_subsumes_matches(rel_pp, rel_pp_w, param_env1, s1_m);
            lemma_rel_subsumes_matches(rel_pp, rel_pp_w, param_env2, s2_m);
            lemma_with_pub_ranges_subsumes_base(
                callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env, rel_cal_out,
            );
            lemma_rel_subsumes_matches(rel_cal_out, rel_cal_out_w, spec_callee_param_env(*callee, s1_m), s1_cal_ret);
            lemma_rel_subsumes_matches(rel_cal_out, rel_cal_out_w, spec_callee_param_env(*callee, s2_m), s2_cal_ret);

            let s1_res = SpecConcreteState {
                mem_readable: s1_m.mem_readable,
                mem_writable: s1_m.mem_writable,
                mem_sink: s1_m.mem_sink,
                ..s1_cal_ret
            };
            let s2_res = SpecConcreteState {
                mem_readable: s2_m.mem_readable,
                mem_writable: s2_m.mem_writable,
                mem_sink: s2_m.mem_sink,
                ..s2_cal_ret
            };

            assert forall|s: int| 0 <= s < 128 implies (
                sec_byte_matches(#[trigger] spec_instantiate_byte(caller_nodes@, post_push_core.regs@[s], env_ret), param_env1, s1_m.regs[s])
                && sec_byte_matches(spec_instantiate_byte(caller_nodes@, post_push_core.regs@[s], env_ret), param_env2, s2_m.regs[s])
            ) by {
                assert(spec_instantiate_byte(caller_nodes@, post_push_core.regs@[s], env_ret)
                    == spec_instantiate_byte(caller_nodes@, post_push_core.regs@[s], env_pp));
                assert(sec_byte_matches(rel_pp.regs[s], param_env1, s1_m.regs[s]));
                assert(sec_byte_matches(rel_pp.regs[s], param_env2, s2_m.regs[s]));
            };
            assert forall|i: int| 0 <= i < 128 implies (
                sec_byte_matches(#[trigger] rel_res_w.regs[i], param_env1, s1_res.regs[i])
                && sec_byte_matches(rel_res_w.regs[i], param_env2, s2_res.regs[i])
            ) by {
                assert(rel_res_w.regs[i] == rel_res_m1.regs[i]);
                assert(spec_abs_byte_wf(callee.exit_core.regs@[i], fn_len as int));
                assert(spec_mapped_exit_reg_byte(callee.exit_core.regs@[i], post_push_core.regs@, full_cal_nm@, res_regs@[i]));
                assert(sec_byte_matches(rel_cal_out.regs[i], spec_callee_param_env(*callee, s1_m), s1_cal_ret.regs[i]));
                assert(sec_byte_matches(rel_cal_out.regs[i], spec_callee_param_env(*callee, s2_m), s2_cal_ret.regs[i]));
                match callee.exit_core.regs@[i] {
                    AbsByte::Secret | AbsByte::Const(_) => {}
                    AbsByte::CallerXmm(_) => {
                        assert(false);
                    }
                    AbsByte::Param(slot) => {
                        assert(sec_byte_matches(
                            spec_instantiate_byte(caller_nodes@, post_push_core.regs@[slot as int], env_ret),
                            param_env1, s1_m.regs[slot as int],
                        ));
                        assert(sec_byte_matches(
                            spec_instantiate_byte(caller_nodes@, post_push_core.regs@[slot as int], env_ret),
                            param_env2, s2_m.regs[slot as int],
                        ));
                    }
                    AbsByte::PubExpr { node: cn, .. } => {
                        assert(nm_exit[cn as int] == full_cal_nm@[cn as int]);
                        lemma_node_embedding_sound(
                            callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat,
                            caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env_ret, cn as nat,
                        );
                        lemma_eval_node_env_prefix(
                            callee.func_nodes@, callee.num_exit_vars as nat, cn as nat,
                            exit_cal_env, env_cal_exit_sub,
                        );
                    }
                }
            };

            assert(spec_sym_flags_wf(ef, fn_len as int));
            lemma_callee_ret_flag_eq(callee.func_nodes@, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, full_cal_nm@, env_ret, exit_cal_env, ef.cf);
            lemma_callee_ret_flag_eq(callee.func_nodes@, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, full_cal_nm@, env_ret, exit_cal_env, ef.pf);
            lemma_callee_ret_flag_eq(callee.func_nodes@, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, full_cal_nm@, env_ret, exit_cal_env, ef.af);
            lemma_callee_ret_flag_eq(callee.func_nodes@, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, full_cal_nm@, env_ret, exit_cal_env, ef.zf);
            lemma_callee_ret_flag_eq(callee.func_nodes@, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, full_cal_nm@, env_ret, exit_cal_env, ef.sf);
            lemma_callee_ret_flag_eq(callee.func_nodes@, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, full_cal_nm@, env_ret, exit_cal_env, ef.of);
            lemma_callee_ret_flag_eq(callee.func_nodes@, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, full_cal_nm@, env_ret, exit_cal_env, ef.df);
            lemma_callee_ret_flag_eq(callee.func_nodes@, callee.num_exit_vars as nat, caller_nodes@, caller_num_vars as nat, vs_exit, full_cal_nm@, env_ret, exit_cal_env, ef.if_flag);
            assert(rel_res_w.flags == rel_cal_out.flags);
            assert(rel_res_w.if_flag == rel_cal_out.if_flag);

            lemma_callee_ret_mem_perms_eq(
                caller_nodes@, caller_regions@, res_core, final_ovs, env_ret,
                *post_push_core, post_push_ovs, env_pp,
            );
            assert(rel_res_w.mem_readable == rel_res_m1.mem_readable);
            assert(rel_res_w.mem_writable == rel_res_m1.mem_writable);
            assert(rel_res_w.mem_sink == rel_res_m1.mem_sink);
            assert(rel_res_w.mem_dma == rel_res_m1.mem_dma);

            let _ = exit_cal_env.pub_mem;
            assert forall|a: u64| #[trigger] rel_res_w.mem_readable[a] implies (
                s1_res.mem_dma[a] == rel_res_w.mem_dma[a]
                && s2_res.mem_dma[a] == rel_res_w.mem_dma[a]
                && sec_byte_matches(rel_res_w.mem[a], param_env1, s1_res.mem[a])
                && sec_byte_matches(rel_res_w.mem[a], param_env2, s2_res.mem[a])
            ) by {
                lemma_all_u64_contains(a);
                if spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, post_wipe_prs, env_ret, a) {
                    assert(spec_env_agrees_func_prefix(
                        callee.num_func_vars as nat,
                        exit_cal_env,
                        spec_subst_env(caller_nodes@, vs_entry, env_ret),
                    ));
                    assert(
                        !spec_func_entry_rel(*callee, env_cal).mem_writable[a]
                        || spec_addr_in_region_mask(callee.func_nodes@, callee.regions@, untouched_callee_regions, env_cal, a)
                        || spec_addr_in_pub_ranges(
                            callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env, a,
                        )
                        || spec_addr_in_pub_unknown_exit_region(
                            callee.func_nodes@, callee.regions@, callee.exit_overrides@, env_cal, a,
                        )
                    );
                    assert(spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, post_push_prs, env_ret, a));
                    assert(spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, post_push_prs, env_pp, a));
                }
                lemma_m3_callee_ret_single_addr_matches(
                    caller_nodes@, caller_regions@, rdata_base, rdata@,
                    *callee, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), untouched_callee_regions, vs_entry, binds@,
                    *post_push_core, post_push_ovs, post_wipe_ovs, res_core, final_ovs,
                    post_push_prs, post_wipe_prs, final_prs,
                    env_pp, env_ret, exit_cal_env, param_env1, param_env2,
                    s1_m, s2_m, s1_cal_ret, s2_cal_ret, a, single_trace,
                );
            };
        };
    }

    Some((res_core, res_prs, res_pr_len))
}

#[verifier::opaque]
spec fn trig_m3_call_ret(
    env: PubEnv,
    env_pp: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    s1_cal_ret: SpecConcreteState,
    s2_cal_ret: SpecConcreteState,
    exit_cal_env: PubEnv,
) -> bool {
    true
}

spec fn spec_m3_call_ret_env(
    block_num_vars: u16,
    callee: FuncCert<'_>,
    pre_call_cv: u16,
    env_pp: PubEnv,
    exit_cal_env: PubEnv,
    s1_cal_ret: SpecConcreteState,
) -> PubEnv {
    let extra_exit_vars = (callee.num_exit_vars - callee.num_func_vars) as usize;
    if extra_exit_vars == 0 {
        PubEnv { rw_pub_mem: s1_cal_ret.mem, ..env_pp }
    } else {
        PubEnv {
            vars: Seq::new(block_num_vars as nat, |v: int|
                if (pre_call_cv as int) <= v && v < (pre_call_cv as int) + (extra_exit_vars as int) {
                    exit_cal_env.vars[(callee.num_func_vars as int) + (v - (pre_call_cv as int))]
                } else {
                    env_pp.vars[v]
                }
            ),
            pub_mem: env_pp.pub_mem,
            rw_pub_mem: s1_cal_ret.mem,
        }
    }
}

/// Constructs `env_ret = spec_m3_call_ret_env(...)` and proves all caller/callee bridge invariants
/// needed by `apply_m3_callee_return_state_exec` and `check_m3_edge_cert`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_m3_call_ret_env_bridge(
    func: FuncCert<'_>,
    callee: FuncCert<'_>,
    m3_callee: Option<M3FuncCert<'_>>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    post_push_core: SymCoreState,
    post_push_ovs: Seq<TrackedMemByte>,
    post_push_prs: Seq<PubMemRange>,
    cc: CallCert<'_>,
    pre_call_cv: u16,
    full_cal_vs: Seq<u16>,
    full_cal_nm: Seq<u16>,
    mapped_post: Seq<Constraint>,
    env: PubEnv,
    env_pp: PubEnv,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    s1_cal_ret: SpecConcreteState,
    s2_cal_ret: SpecConcreteState,
    exit_cal_env: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_func_wf(callee, rdata_base, rdata),
        spec_m3_func_opt_wf(callee, m3_callee),
        spec_block_header_wf(func, block),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_abs_regs_wf(post_push_core.regs@, block.nodes@.len() as int),
        spec_overrides_wf(post_push_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_pub_ranges_wf(post_push_prs, func.regions@, block.nodes@.len() as int),
        callee.func_nodes@.len() <= MAX_BLOCK_NODES,
        callee.postconditions@.len() <= 64,
        cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
        cc.callee_node_map@.len() == (callee.entry_func_node_len as nat),
        cc.callee_exit_var_nodes@.len() == ((callee.num_exit_vars - callee.num_func_vars) as nat),
        cc.callee_exit_node_map@.len() == (callee.func_nodes@.len() - (callee.entry_func_node_len as int)),
        callee.func_nodes@.len() <= full_cal_nm.len(),
        (callee.num_exit_vars as nat) <= full_cal_vs.len(),
        forall|j: int| 0 <= j < callee.func_nodes@.len() ==>
            (#[trigger] full_cal_nm[j] as nat) < block.nodes@.len()
            && spec_node_embed_step_ok(
                callee.func_nodes@[j],
                j,
                block.nodes@,
                full_cal_vs.subrange(0, callee.num_exit_vars as int),
                full_cal_nm.subrange(0, callee.func_nodes@.len() as int),
            ),
        forall|k: int| 0 <= k < (callee.num_func_vars as int) ==> #[trigger] full_cal_vs[k] == cc.callee_var_subst@[k],
        forall|k: int| (callee.num_func_vars as int) <= k < (callee.num_exit_vars as int) ==>
            #[trigger] full_cal_vs[k] == cc.callee_exit_var_nodes@[k - (callee.num_func_vars as int)],
        forall|k: int| 0 <= k < callee.postconditions@.len() ==>
            #[trigger] mapped_post[k]
                == spec_map_constraint(callee.postconditions@[k], full_cal_nm.subrange(0, callee.func_nodes@.len() as int)),
        forall|k: int| callee.postconditions@.len() <= k < mapped_post.len() ==>
            #[trigger] mapped_post[k] == (Constraint::Eq { a: 0, b: 0 }),
        ((callee.num_exit_vars - callee.num_func_vars) as usize) > 0 ==> (
            pre_call_cv >= block.num_entry_vars
            && (pre_call_cv as int) + ((callee.num_exit_vars - callee.num_func_vars) as int) <= (block.num_vars as int)
            && spec_pub_ranges_var_bounds_ok(block.nodes@, post_push_prs, pre_call_cv)
            && (forall|i: int| 0 <= i < 128 ==>
                #[trigger] spec_abs_byte_var_bound_ok(block.nodes@, post_push_core.regs@[i], pre_call_cv))
            && (forall|k: int| 0 <= k < post_push_ovs.len() ==>
                #[trigger] spec_abs_byte_var_bound_ok(block.nodes@, post_push_ovs[k].val, pre_call_cv))
            && (forall|r: int| 0 <= r < func.regions@.len() ==> (
                spec_node_var_bound(block.nodes@, (#[trigger] func.regions@[r]).base_node as nat) <= pre_call_cv
                && spec_node_var_bound(block.nodes@, func.regions@[r].len_node as nat) <= pre_call_cv
                && match func.regions@[r].kind {
                    RegionKind::StackRetAddr { ret_node } =>
                        spec_node_var_bound(block.nodes@, ret_node as nat) <= pre_call_cv,
                    _ => true,
                }
            ))
            && (forall|k: int| 0 <= k < (callee.num_func_vars as int) ==>
                (#[trigger] cc.callee_var_subst@[k] as nat) < block.nodes@.len()
                && spec_node_var_bound(block.nodes@, cc.callee_var_subst@[k] as nat) <= pre_call_cv)
            && (forall|k: int| 0 <= k < ((callee.num_exit_vars - callee.num_func_vars) as int) ==> (
                match block.fresh_vars@[((pre_call_cv as int) + k) - (block.num_entry_vars as int)] {
                    FreshVarDecl::Unconstrained => true,
                    _ => false,
                }
                && (#[trigger] cc.callee_exit_var_nodes@[k] as nat) < block.nodes@.len()
                && block.nodes@[cc.callee_exit_var_nodes@[k] as int] == SymNode::Var(((pre_call_cv as int) + k) as u16)
            ))
        ),
        env.vars.len() == (block.num_vars as nat),
        env_pp.vars == env.vars,
        env_pp.pub_mem == env.pub_mem,
        spec_pub_mem_matches_rdata(rdata_base, rdata, env_pp.pub_mem),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_pp),
        spec_all_constraints_hold(block.nodes@, block.assumptions@, env_pp),
        spec_block_fresh_invs_ok(func, block, env),
        spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_pp),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_pp),
        ({
            let env_cal_base = spec_subst_env(block.nodes@, cc.callee_var_subst@, env_pp);
            let env_cal = PubEnv { rw_pub_mem: s1_m.mem, ..env_cal_base };
            let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee, 0, env_cal);
            spec_m3_term_call_entry_ok(
                callee, m3_callee, rdata_base, rdata, env_pp.pub_mem, s1_m, s2_m, env_cal_base, env_cal,
                spec_eval_node(callee.func_nodes@, callee.ret_addr_node as nat, env_cal),
            )
                && s1_cal_ret.mem_dma == s1_m.mem_dma
                && s2_cal_ret.mem_dma == s2_m.mem_dma
                && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                && spec_all_constraints_hold(callee.func_nodes@, callee.postconditions@, exit_cal_env)
                && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==>
                    s1_cal_ret.mem[a] == s1_m.mem[a])
                && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==>
                    s2_cal_ret.mem[a] == s2_m.mem[a])
                && (forall|a: u64|
                    !#[trigger] rel_cal_in.mem_writable[a]
                        && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                        && s1_m.mem[a] == s2_m.mem[a]
                    ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
        }),
    ensures
        ({
            let env_ret = spec_m3_call_ret_env(block.num_vars, callee, pre_call_cv, env_pp, exit_cal_env, s1_cal_ret);
            let vs_entry = full_cal_vs.subrange(0, callee.num_func_vars as int);
            let vs_exit = full_cal_vs.subrange(0, callee.num_exit_vars as int);
            let env_cal_ret = spec_subst_env(block.nodes@, vs_entry, env_ret);
            let env_cal_exit_sub = spec_subst_env(block.nodes@, vs_exit, env_ret);
            env_ret.vars.len() == (block.num_vars as nat)
                && env_ret.pub_mem == env_pp.pub_mem
                && env_ret.rw_pub_mem == s1_cal_ret.mem
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ret, env_pp)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ret, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_ret)
                && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_ret)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_ret)
                && spec_all_constraints_hold(block.nodes@, mapped_post, env_ret)
                && spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata, env_cal_ret)
                && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                    #[trigger] exit_cal_env.vars[v] == env_cal_exit_sub.vars[v])
                && exit_cal_env.pub_mem == env_ret.pub_mem
                && (forall|a: u64|
                    #[trigger] spec_addr_in_pub_ranges(block.nodes@, func.regions@, post_push_prs, env_ret, a)
                    ==> spec_addr_in_pub_ranges(block.nodes@, func.regions@, post_push_prs, env_pp, a))
                && (forall|i: int| 0 <= i < 128 ==>
                    #[trigger] spec_instantiate_byte(block.nodes@, post_push_core.regs@[i], env_ret)
                        == spec_instantiate_byte(block.nodes@, post_push_core.regs@[i], env_pp))
                && (forall|k: int| 0 <= k < post_push_ovs.len() ==>
                    #[trigger] spec_instantiate_byte(block.nodes@, post_push_ovs[k].val, env_ret)
                        == spec_instantiate_byte(block.nodes@, post_push_ovs[k].val, env_pp))
                && (forall|r: int| 0 <= r < func.regions@.len() ==> (
                    spec_region_base(block.nodes@, #[trigger] func.regions@[r], env_ret)
                        == spec_region_base(block.nodes@, func.regions@[r], env_pp)
                    && spec_region_len(block.nodes@, func.regions@[r], env_ret)
                        == spec_region_len(block.nodes@, func.regions@[r], env_pp)
                    && match func.regions@[r].kind {
                        RegionKind::StackRetAddr { ret_node } =>
                            spec_eval_node(block.nodes@, ret_node as nat, env_ret)
                                == spec_eval_node(block.nodes@, ret_node as nat, env_pp),
                        _ => true,
                    }
                ))
                && (forall|a: u64| !#[trigger] spec_func_entry_rel(callee, env_cal_ret).mem_writable[a] && !s1_m.mem_dma[a]
                    ==> s1_cal_ret.mem[a] == s1_m.mem[a])
                && (forall|a: u64| !#[trigger] spec_func_entry_rel(callee, env_cal_ret).mem_writable[a] && !s2_m.mem_dma[a]
                    ==> s2_cal_ret.mem[a] == s2_m.mem[a])
                && (forall|a: u64|
                    !#[trigger] spec_func_entry_rel(callee, env_cal_ret).mem_writable[a]
                        && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                        && s1_m.mem[a] == s2_m.mem[a]
                    ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
        }),
{
    let nodes = block.nodes@;
    let num_vars = block.num_vars;
    let steps = block.steps@;
    let cal_efn = callee.entry_func_node_len as usize;
    let cal_fn = callee.func_nodes@.len();
    let extra_exit_vars = (callee.num_exit_vars - callee.num_func_vars) as usize;
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    assert forall|i: int| 0 <= i < entry_fn.len() implies #[trigger] func.func_nodes@[i] == entry_fn[i] by {};
    assert forall|i: int| 0 <= i < entry_fn.len() implies #[trigger] nodes[i] == entry_fn[i] by {};
    let csub = callee.func_nodes@.subrange(0, cal_efn as int);
    assert forall|i: int| 0 <= i < csub.len() implies #[trigger] callee.func_nodes@[i] == csub[i] by {};
    let vs_entry = full_cal_vs.subrange(0, callee.num_func_vars as int);
    assert(vs_entry =~= cc.callee_var_subst@);
    let vs_exit = full_cal_vs.subrange(0, callee.num_exit_vars as int);
    let nm_exit = full_cal_nm.subrange(0, cal_fn as int);

    let env_cal_base = spec_subst_env(nodes, vs_entry, env_pp);
    let env_cal = PubEnv { rw_pub_mem: s1_m.mem, ..env_cal_base };
    let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee, 0, env_cal);
    let rel_cal_in_m1 = spec_func_entry_rel(callee, env_cal);
    assert(rel_cal_in.mem_writable == rel_cal_in_m1.mem_writable);

    lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes.len() as int);
    let env_ret = spec_m3_call_ret_env(block.num_vars, callee, pre_call_cv, env_pp, exit_cal_env, s1_cal_ret);
    assert(env_ret.vars.len() == (num_vars as nat));
    assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ret, env_pp));
    assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ret, env));

    lemma_constraints_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, func.func_nodes@, func.func_nodes@,
        func.preconditions@, env_ret, env_pp,
    );
    assert(spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_ret));
    assert(spec_steps_hold_prefix(func.func_nodes@, func.precond_steps@, func.precond_steps@.len() as int, env_ret));
    lemma_regions_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, nodes, nodes, func.regions@, rdata_base, rdata, env_ret, env_pp,
    );

    if extra_exit_vars == 0 {
        lemma_constraints_and_steps_same_sym(nodes, block.assumptions@, steps, env_ret, env_pp);
        assert forall|a: u64|
            #[trigger] spec_addr_in_pub_ranges(nodes, func.regions@, post_push_prs, env_ret, a)
            implies spec_addr_in_pub_ranges(nodes, func.regions@, post_push_prs, env_pp, a)
        by {
            lemma_addr_in_pub_ranges_same_sym(nodes, func.regions@, post_push_prs, env_ret, env_pp, a);
        };
        assert forall|i: int| 0 <= i < 128 implies
            #[trigger] spec_instantiate_byte(nodes, post_push_core.regs@[i], env_ret)
                == spec_instantiate_byte(nodes, post_push_core.regs@[i], env_pp)
        by {
            if let AbsByte::PubExpr { node, .. } = post_push_core.regs@[i] {
                lemma_eval_node_same_sym(nodes, node as nat, env_ret, env_pp);
            }
        };
        assert forall|k: int| 0 <= k < post_push_ovs.len() implies
            #[trigger] spec_instantiate_byte(nodes, post_push_ovs[k].val, env_ret)
                == spec_instantiate_byte(nodes, post_push_ovs[k].val, env_pp)
        by {
            if let AbsByte::PubExpr { node, .. } = post_push_ovs[k].val {
                lemma_eval_node_same_sym(nodes, node as nat, env_ret, env_pp);
            }
        };
        assert forall|r: int| 0 <= r < func.regions@.len() implies (
            spec_region_base(nodes, #[trigger] func.regions@[r], env_ret) == spec_region_base(nodes, func.regions@[r], env_pp)
            && spec_region_len(nodes, func.regions@[r], env_ret) == spec_region_len(nodes, func.regions@[r], env_pp)
            && match func.regions@[r].kind {
                RegionKind::StackRetAddr { ret_node } =>
                    spec_eval_node(nodes, ret_node as nat, env_ret) == spec_eval_node(nodes, ret_node as nat, env_pp),
                _ => true,
            }
        ) by {
            lemma_eval_node_same_sym(nodes, func.regions@[r].base_node as nat, env_ret, env_pp);
            lemma_eval_node_same_sym(nodes, func.regions@[r].len_node as nat, env_ret, env_pp);
            if let RegionKind::StackRetAddr { ret_node } = func.regions@[r].kind {
                lemma_eval_node_same_sym(nodes, ret_node as nat, env_ret, env_pp);
            }
        };
        assert forall|v: int| 0 <= v < (callee.num_func_vars as int) implies
            spec_eval_node(nodes, #[trigger] vs_entry[v] as nat, env_ret)
                == spec_eval_node(nodes, vs_entry[v] as nat, env_pp)
        by {
            lemma_eval_node_same_sym(nodes, vs_entry[v] as nat, env_ret, env_pp);
        };
    } else {
        assert forall|v: int| 0 <= v < (pre_call_cv as int) implies #[trigger] env_ret.vars[v] == env_pp.vars[v] by {};
        let b_ent_nodes = nodes.subrange(0, block.entry_node_len as int);
        assert forall|i: int| 0 <= i < b_ent_nodes.len() implies #[trigger] nodes[i] == b_ent_nodes[i] by {};
        lemma_constraints_prefix_env_invariant(
            b_ent_nodes, block.num_entry_vars as nat, nodes, nodes,
            block.assumptions@.subrange(0, block.num_entry_assumptions as int), env_ret, env_pp,
        );
        assert forall|j: int| 0 <= j < block.fresh_vars@.len() implies ({
            let fv = (block.num_entry_vars as int) + j;
            match #[trigger] block.fresh_vars@[j] {
                FreshVarDecl::Unconstrained => true,
                FreshVarDecl::RegionInv { inv_idx, .. } =>
                    spec_inv_value_ok(
                        nodes, func.regions@, func.region_invs@[inv_idx as int], env_ret, env_ret.vars[fv],
                    ),
            }
        }) by {
            let fv = (block.num_entry_vars as int) + j;
            if let FreshVarDecl::RegionInv { inv_idx, .. } = block.fresh_vars@[j] {
                if (pre_call_cv as int) <= fv && fv < (pre_call_cv as int) + (extra_exit_vars as int) {
                    let k_bad = fv - (pre_call_cv as int);
                    let _ = cc.callee_exit_var_nodes@[k_bad];
                    assert(((pre_call_cv as int) + k_bad) - (block.num_entry_vars as int) == j);
                    assert(false);
                }
                assert(env_ret.vars[fv] == env_pp.vars[fv]);
                assert(env_pp.vars[fv] == env.vars[fv]);
                lemma_fresh_var_decl_has_valid_inv(func, block, j as nat, 0, block.num_entry_assumptions as nat);
                let inv = func.region_invs@[inv_idx as int];
                assert(spec_region_inv_wf(inv, func.regions@, entry_fn, func.precond_steps@));
                if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                    let treg = func.regions@[target_region as int];
                    assert(spec_region_wf(treg, entry_fn.len() as int));
                    lemma_eval_node_prefix(entry_fn, nodes, treg.base_node as nat, env_ret);
                    lemma_eval_node_prefix(entry_fn, nodes, treg.base_node as nat, env);
                    lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, treg.base_node as nat, env_ret, env);
                    lemma_eval_node_prefix(entry_fn, nodes, treg.len_node as nat, env_ret);
                    lemma_eval_node_prefix(entry_fn, nodes, treg.len_node as nat, env);
                    lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, treg.len_node as nat, env_ret, env);
                }
                assert(spec_inv_value_ok(nodes, func.regions@, inv, env, env.vars[fv]));
            }
        };
        lemma_fresh_vars_assumptions_hold_rec(func, block, 0, block.num_entry_assumptions as nat, env_ret);
        assert forall|k: int| 0 <= k < block.assumptions@.len() implies
            #[trigger] spec_eval_constraint(nodes, block.assumptions@[k], env_ret)
        by {
            if k < (block.num_entry_assumptions as int) {
                assert(block.assumptions@.subrange(0, block.num_entry_assumptions as int)[k] == block.assumptions@[k]);
                assert(spec_eval_constraint(nodes, block.assumptions@.subrange(0, block.num_entry_assumptions as int)[k], env_ret));
            }
        };
        assert(spec_steps_hold_prefix(nodes, steps, steps.len() as int, env_ret));
        assert forall|a: u64|
            #[trigger] spec_addr_in_pub_ranges(nodes, func.regions@, post_push_prs, env_ret, a)
            implies spec_addr_in_pub_ranges(nodes, func.regions@, post_push_prs, env_pp, a)
        by {
            lemma_addr_in_pub_ranges_var_bound(
                nodes, num_vars as int, func.regions@, post_push_prs, pre_call_cv, env_ret, env_pp, a,
            );
        };
        assert forall|i: int| 0 <= i < 128 implies
            #[trigger] spec_instantiate_byte(nodes, post_push_core.regs@[i], env_ret)
                == spec_instantiate_byte(nodes, post_push_core.regs@[i], env_pp)
        by {
            assert(spec_abs_byte_wf(post_push_core.regs@[i], nodes.len() as int));
            assert(spec_abs_byte_var_bound_ok(nodes, post_push_core.regs@[i], pre_call_cv));
            if let AbsByte::PubExpr { node, .. } = post_push_core.regs@[i] {
                lemma_eval_node_var_bound(nodes, num_vars as int, node as nat, pre_call_cv as nat, env_ret, env_pp);
            }
        };
        assert forall|k: int| 0 <= k < post_push_ovs.len() implies
            #[trigger] spec_instantiate_byte(nodes, post_push_ovs[k].val, env_ret)
                == spec_instantiate_byte(nodes, post_push_ovs[k].val, env_pp)
        by {
            assert(spec_override_wf(post_push_ovs[k], func.regions@.len() as int, nodes.len() as int));
            assert(spec_abs_byte_var_bound_ok(nodes, post_push_ovs[k].val, pre_call_cv));
            if let AbsByte::PubExpr { node, .. } = post_push_ovs[k].val {
                lemma_eval_node_var_bound(nodes, num_vars as int, node as nat, pre_call_cv as nat, env_ret, env_pp);
            }
        };
        assert forall|r: int| 0 <= r < func.regions@.len() implies (
            spec_region_base(nodes, #[trigger] func.regions@[r], env_ret) == spec_region_base(nodes, func.regions@[r], env_pp)
            && spec_region_len(nodes, func.regions@[r], env_ret) == spec_region_len(nodes, func.regions@[r], env_pp)
            && match func.regions@[r].kind {
                RegionKind::StackRetAddr { ret_node } =>
                    spec_eval_node(nodes, ret_node as nat, env_ret) == spec_eval_node(nodes, ret_node as nat, env_pp),
                _ => true,
            }
        ) by {
            assert(spec_region_wf(func.regions@[r], nodes.len() as int));
            lemma_eval_node_var_bound(nodes, num_vars as int, func.regions@[r].base_node as nat, pre_call_cv as nat, env_ret, env_pp);
            lemma_eval_node_var_bound(nodes, num_vars as int, func.regions@[r].len_node as nat, pre_call_cv as nat, env_ret, env_pp);
            if let RegionKind::StackRetAddr { ret_node } = func.regions@[r].kind {
                lemma_eval_node_var_bound(nodes, num_vars as int, ret_node as nat, pre_call_cv as nat, env_ret, env_pp);
            }
        };
        assert forall|v: int| 0 <= v < (callee.num_func_vars as int) implies
            spec_eval_node(nodes, #[trigger] vs_entry[v] as nat, env_ret)
                == spec_eval_node(nodes, vs_entry[v] as nat, env_pp)
        by {
            assert(vs_entry[v] == cc.callee_var_subst@[v]);
            lemma_eval_node_var_bound(nodes, num_vars as int, cc.callee_var_subst@[v] as nat, pre_call_cv as nat, env_ret, env_pp);
        };
    }

    let env_cal_ret = spec_subst_env(nodes, vs_entry, env_ret);
    let env_cal_exit_sub = spec_subst_env(nodes, vs_exit, env_ret);
    assert(env_cal_ret.vars =~= env_cal.vars);
    assert(env_cal_ret.pub_mem == env_cal.pub_mem);
    lemma_regions_prefix_env_invariant(
        csub, callee.num_func_vars as nat, callee.func_nodes@, callee.func_nodes@,
        callee.regions@, rdata_base, rdata, env_cal, env_cal_ret,
    );
    assert forall|v: int| 0 <= v < (callee.num_exit_vars as int) implies
        #[trigger] exit_cal_env.vars[v] == env_cal_exit_sub.vars[v]
    by {
        if v < (callee.num_func_vars as int) {
            assert(vs_exit[v] == vs_entry[v]);
            assert(env_cal_exit_sub.vars[v] == env_cal_ret.vars[v]);
            assert(exit_cal_env.vars[v] == env_cal.vars[v]);
        } else {
            let ek = v - (callee.num_func_vars as int);
            let vn = cc.callee_exit_var_nodes@[ek];
            assert(vs_exit[v] == vn);
            reveal(spec_eval_node);
            assert(nodes[vn as int] == SymNode::Var(((pre_call_cv as int) + ek) as u16));
            assert(spec_eval_node(nodes, vn as nat, env_ret) == env_ret.vars[(pre_call_cv as int) + ek]);
        }
    };
    assert forall|r: int| 0 <= r < callee.regions@.len() implies (
        spec_region_base(callee.func_nodes@, #[trigger] callee.regions@[r], env_cal_ret)
            == spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal)
        && spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal_ret)
            == spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal)
    ) by {
        lemma_eval_node_same_sym(callee.func_nodes@, callee.regions@[r].base_node as nat, env_cal_ret, env_cal);
        lemma_eval_node_same_sym(callee.func_nodes@, callee.regions@[r].len_node as nat, env_cal_ret, env_cal);
    };
    assert forall|a: u64|
        spec_region_addr_writable(callee.func_nodes@, callee.regions@, env_cal_ret, a)
            == spec_region_addr_writable(callee.func_nodes@, callee.regions@, env_cal, a)
    by {
        if spec_region_addr_writable(callee.func_nodes@, callee.regions@, env_cal_ret, a) {
            let r = choose|r: int| 0 <= r < callee.regions@.len() && spec_region_is_writable((#[trigger] callee.regions@[r]).kind) && spec_region_contains(spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal_ret), spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal_ret), a);
            assert(spec_region_contains(spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal), spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal), a));
        }
        if spec_region_addr_writable(callee.func_nodes@, callee.regions@, env_cal, a) {
            let r = choose|r: int| 0 <= r < callee.regions@.len() && spec_region_is_writable((#[trigger] callee.regions@[r]).kind) && spec_region_contains(spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal), spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal), a);
            assert(spec_region_contains(spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal_ret), spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal_ret), a));
        }
    };
    assert forall|a: u64| !#[trigger] spec_func_entry_rel(callee, env_cal_ret).mem_writable[a] && !s1_m.mem_dma[a]
        implies s1_cal_ret.mem[a] == s1_m.mem[a]
    by {
        lemma_all_u64_contains(a);
        assert(!rel_cal_in.mem_writable[a]);
    };
    assert forall|a: u64| !#[trigger] spec_func_entry_rel(callee, env_cal_ret).mem_writable[a] && !s2_m.mem_dma[a]
        implies s2_cal_ret.mem[a] == s2_m.mem[a]
    by {
        lemma_all_u64_contains(a);
        assert(!rel_cal_in.mem_writable[a]);
    };
    assert forall|a: u64|
        !#[trigger] spec_func_entry_rel(callee, env_cal_ret).mem_writable[a]
            && s1_m.mem_dma[a] == s2_m.mem_dma[a]
            && s1_m.mem[a] == s2_m.mem[a]
        implies s1_cal_ret.mem[a] == s2_cal_ret.mem[a]
    by {
        lemma_all_u64_contains(a);
        assert(!rel_cal_in.mem_writable[a]);
    };

    assert(callee.func_nodes@.subrange(0, cal_fn as int) =~= callee.func_nodes@);
    assert forall|j: int| 0 <= j < (cal_fn as int) implies
        (#[trigger] nm_exit[j] as nat) < nodes.len()
        && spec_node_embed_step_ok(callee.func_nodes@[j], j, nodes, vs_exit, nm_exit)
    by {
        assert(nm_exit[j] == full_cal_nm[j]);
    };
    assert forall|i: int| 0 <= i < callee.func_nodes@.len() implies #[trigger] callee.func_nodes@[i] == callee.func_nodes@[i] by {};
    lemma_constraints_prefix_env_invariant(
        callee.func_nodes@, callee.num_exit_vars as nat, callee.func_nodes@, callee.func_nodes@,
        callee.postconditions@, exit_cal_env, env_cal_exit_sub,
    );
    assert forall|mi: int| 0 <= mi < mapped_post.len() implies
        #[trigger] spec_eval_constraint(nodes, mapped_post[mi], env_ret)
    by {
        if mi < callee.postconditions@.len() {
            assert(spec_eval_constraint(callee.func_nodes@, callee.postconditions@[mi], env_cal_exit_sub));
            lemma_mapped_constraint_sound(
                callee.func_nodes@, cal_fn as nat, callee.num_exit_vars as nat,
                nodes, num_vars as nat, vs_exit, nm_exit, env_ret, callee.postconditions@[mi],
            );
        } else {
            assert(mapped_post[mi] == (Constraint::Eq { a: 0, b: 0 }));
        }
    };
}

/// Transfers caller region invariants and return-edge postconditions across call return.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
proof fn lemma_m3_call_ret_invs_continue(
    func: FuncCert<'_>,
    m3_func: Option<M3FuncCert<'_>>,
    callee: FuncCert<'_>,
    m3_callee: Option<M3FuncCert<'_>>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    post_push_core: SymCoreState,
    post_push_prs: Seq<PubMemRange>,
    cc: CallCert<'_>,
    next_b: int,
    env: PubEnv,
    env_pp: PubEnv,
    env_ret: PubEnv,
    next_env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    caller_untouched: u64,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    s1_cal_ret: SpecConcreteState,
    s2_cal_ret: SpecConcreteState,
    exit_cal_env: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_m3_func_opt_wf(func, m3_func),
        spec_func_wf(callee, rdata_base, rdata),
        spec_m3_func_opt_wf(callee, m3_callee),
        spec_block_header_wf(func, block),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        0 <= next_b < func.blocks@.len(),
        spec_m3_func_opt_block_lt(m3_func, next_b),
        cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
        spec_caller_invs_preserved_across_callee(
            func, callee, block.nodes@, block.steps@, rdata_base, rdata, cc.callee_var_subst@,
        ),
        spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_pp),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_pp),
        env.vars.len() == (block.num_vars as nat),
        env_pp.vars == env.vars,
        env_pp.pub_mem == env.pub_mem,
        env_ret.pub_mem == env_pp.pub_mem,
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ret, env_pp),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env_ret, env),
        next_env.vars.len() == (func.blocks@[next_b].num_vars as nat),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env_ret),
        next_env.pub_mem == env_ret.pub_mem,
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env),
        spec_all_constraints_hold(func.blocks@[next_b].nodes@, func.blocks@[next_b].assumptions@, next_env),
        spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env),
        spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_pp, s1_m),
        spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_pp, s2_m),
        rel_matches(
            spec_with_pub_ranges(
                block.nodes@, func.regions@, post_push_prs, env_pp,
                spec_instantiate_rel(
                    block.nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                    post_push_core.rip, Seq::empty(), env_pp,
                ),
            ),
            param_env1, s1_m,
        ) || true,
        ({
            let rel_pp_m1 = spec_instantiate_rel(
                block.nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                post_push_core.rip, Seq::empty(), env_pp,
            );
            true
        }),
        rel_matches(
            spec_instantiate_rel(
                block.nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                post_push_core.rip, Seq::empty(), env_pp,
            ),
            param_env1, s1_m,
        ) || (forall|a: u64|
            #[trigger] spec_instantiate_rel(
                block.nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                func.entry_core.rip, Seq::empty(), env_pp,
            ).mem_readable[a] ==> (
                s1_m.mem_dma[a] == spec_instantiate_rel(
                    block.nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                    func.entry_core.rip, Seq::empty(), env_pp,
                ).mem_dma[a]
                && s2_m.mem_dma[a] == spec_instantiate_rel(
                    block.nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                    func.entry_core.rip, Seq::empty(), env_pp,
                ).mem_dma[a]
            )
        ),
        forall|a: u64|
            #[trigger] spec_instantiate_rel(
                block.nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                func.entry_core.rip, Seq::empty(), env_pp,
            ).mem_readable[a] ==> (
                s1_m.mem_dma[a] == spec_instantiate_rel(
                    block.nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                    func.entry_core.rip, Seq::empty(), env_pp,
                ).mem_dma[a]
                && s2_m.mem_dma[a] == spec_instantiate_rel(
                    block.nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                    func.entry_core.rip, Seq::empty(), env_pp,
                ).mem_dma[a]
            ),
        ({
            let env_cal_base = spec_subst_env(block.nodes@, cc.callee_var_subst@, env_pp);
            let env_cal = PubEnv { rw_pub_mem: s1_m.mem, ..env_cal_base };
            let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee, 0, env_cal);
            let s1_res = SpecConcreteState {
                mem_readable: s1_m.mem_readable,
                mem_writable: s1_m.mem_writable,
                mem_sink: s1_m.mem_sink,
                ..s1_cal_ret
            };
            let s2_res = SpecConcreteState {
                mem_readable: s2_m.mem_readable,
                mem_writable: s2_m.mem_writable,
                mem_sink: s2_m.mem_sink,
                ..s2_cal_ret
            };
            spec_m3_term_call_entry_ok(
                callee, m3_callee, rdata_base, rdata, env_pp.pub_mem, s1_m, s2_m, env_cal_base, env_cal,
                spec_eval_node(callee.func_nodes@, callee.ret_addr_node as nat, env_cal),
            )
                && s1_cal_ret.mem_dma == s1_m.mem_dma
                && s2_cal_ret.mem_dma == s2_m.mem_dma
                && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                && spec_func_region_invs_hold(callee, exit_cal_env, s1_cal_ret)
                && spec_func_region_invs_hold(callee, exit_cal_env, s2_cal_ret)
                && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==>
                    s1_cal_ret.mem[a] == s1_m.mem[a])
                && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==>
                    s2_cal_ret.mem[a] == s2_m.mem[a])
                && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func, next_b, next_env), param_env1, s1_res)
                && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func, next_b, next_env), param_env2, s2_res)
                && spec_mask_subset(spec_eff_m3_untouched(m3_func, next_b), caller_untouched)
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(m3_func, next_b), next_env, s1_m, s1_res,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(m3_func, next_b), next_env, s2_m, s2_res,
                )
        }),
    ensures
        spec_m3_call_return_continues(
            func, m3_func, rdata_base, rdata, env, param_env1, param_env2, caller_untouched, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
        ),
{
    let nodes = block.nodes@;
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    assert forall|i: int| 0 <= i < entry_fn.len() implies #[trigger] func.func_nodes@[i] == entry_fn[i] by {};
    assert forall|i: int| 0 <= i < entry_fn.len() implies #[trigger] nodes[i] == entry_fn[i] by {};

    let env_cal_base = spec_subst_env(nodes, cc.callee_var_subst@, env_pp);
    let env_cal = PubEnv { rw_pub_mem: s1_m.mem, ..env_cal_base };
    let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee, 0, env_cal);
    let rel_cal_in_m1 = spec_func_entry_rel(callee, env_cal);
    assert(rel_cal_in.mem_writable == rel_cal_in_m1.mem_writable);

    let s1_res = SpecConcreteState {
        mem_readable: s1_m.mem_readable,
        mem_writable: s1_m.mem_writable,
        mem_sink: s1_m.mem_sink,
        ..s1_cal_ret
    };
    let s2_res = SpecConcreteState {
        mem_readable: s2_m.mem_readable,
        mem_writable: s2_m.mem_writable,
        mem_sink: s2_m.mem_sink,
        ..s2_cal_ret
    };

    assert forall|a: u64|
        !#[trigger] spec_func_entry_rel(callee, env_cal_base).mem_writable[a] && !s1_m.mem_dma[a]
        implies s1_cal_ret.mem[a] == s1_m.mem[a]
    by {
        lemma_all_u64_contains(a);
        assert(!rel_cal_in.mem_writable[a]);
    };
    assert forall|a: u64|
        !#[trigger] spec_func_entry_rel(callee, env_cal_base).mem_writable[a] && !s2_m.mem_dma[a]
        implies s2_cal_ret.mem[a] == s2_m.mem[a]
    by {
        lemma_all_u64_contains(a);
        assert(!rel_cal_in.mem_writable[a]);
    };
    assert(spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal_base));
    assert(spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env_pp, s1_cal_ret));
    assert(spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env_pp, s2_cal_ret));
    assert forall|hi_k: int| 0 <= hi_k < func.region_invs@.len() implies
        #[trigger] spec_single_region_inv_holds(nodes, func.regions@, func.region_invs@[hi_k], env_pp, s1_res)
    by {
        assert(spec_single_region_inv_holds(nodes, func.regions@, func.region_invs@[hi_k], env_pp, s1_cal_ret));
    };
    assert forall|hi_k: int| 0 <= hi_k < func.region_invs@.len() implies
        #[trigger] spec_single_region_inv_holds(nodes, func.regions@, func.region_invs@[hi_k], env_pp, s2_res)
    by {
        assert(spec_single_region_inv_holds(nodes, func.regions@, func.region_invs@[hi_k], env_pp, s2_cal_ret));
    };
    assert(spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env_pp, s1_res));
    assert(spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env_pp, s2_res));
    assert(spec_block_header_wf(func, func.blocks@[next_b]));
    assert forall|i: int| 0 <= i < entry_fn.len() implies #[trigger] func.blocks@[next_b].nodes@[i] == entry_fn[i] by {};
    assert forall|v: int| 0 <= v < (func.num_func_vars as int) implies #[trigger] env_pp.vars[v] == next_env.vars[v] by {
        assert(next_env.vars[v] == env_ret.vars[v]);
    };
    lemma_region_invs_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, nodes, func.blocks@[next_b].nodes@,
        func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_pp, next_env, s1_res,
    );
    lemma_region_invs_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, nodes, func.blocks@[next_b].nodes@,
        func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_pp, next_env, s2_res,
    );
    assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env));
    assert(rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func, next_b, next_env), param_env1, s1_res));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m3_call_return_untouched_preserved(
    func: FuncCert<'_>,
    m3_func: Option<M3FuncCert<'_>>,
    callee: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    cc: CallCert<'_>,
    post_push_untouched: u64,
    untouched_callee_regions: u64,
    ret_untouched: u64,
    next_b: int,
    env: PubEnv,
    env_pp: PubEnv,
    env_cal: PubEnv,
    exit_cal_env: PubEnv,
    next_env: PubEnv,
    rel_dummy_pp: SpecRelState,
    rel_cal_in: SpecRelState,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    s1_res: SpecConcreteState,
    s2_res: SpecConcreteState,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_m3_func_opt_wf(func, m3_func),
        spec_func_wf(callee, rdata_base, rdata),
        spec_block_header_wf(func, block),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_untouched_mask_wf(post_push_untouched, func.regions@),
        spec_untouched_mask_wf(untouched_callee_regions, callee.regions@),
        spec_untouched_mask_wf(ret_untouched, func.regions@),
        spec_mask_subset(ret_untouched, post_push_untouched),
        0 <= next_b,
        spec_m3_func_opt_block_lt(m3_func, next_b),
        next_b < func.blocks@.len(),
        spec_mask_subset(spec_eff_m3_untouched(m3_func, next_b), ret_untouched),
        env_pp.pub_mem == env.pub_mem,
        spec_pub_mem_matches_rdata(rdata_base, rdata, env_pp.pub_mem),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_pp),
        spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_pp),
        spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata, env_cal),
        env_cal == (PubEnv { rw_pub_mem: s1_m.mem, ..spec_subst_env(block.nodes@, cc.callee_var_subst@, env_pp) }),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env_pp),
        spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal),
        next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat),
        exit_cal_env.vars.len() >= (callee.num_exit_vars as nat),
        cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
        cc.region_binds@.len() == callee.regions@.len(),
        forall|cr: int| 0 <= cr < cc.region_binds@.len() ==> (
            ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len()
            && spec_callee_bind_geom_ok(
                block.nodes@, func.regions@, callee.func_nodes@, cc.callee_var_subst@,
                callee.regions@[cr], cc.region_binds@[cr], env_pp,
            )
            && ((spec_region_is_writable(callee.regions@[cr].kind)
                && spec_mask_has_region(ret_untouched, cc.region_binds@[cr].caller_region_idx as int))
                ==> spec_mask_has_region(untouched_callee_regions, cr))
        ),
        rel_dummy_pp == spec_instantiate_rel(
            block.nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
            func.entry_core.rip, Seq::empty(), env_pp,
        ),
        rel_cal_in == spec_instantiate_rel(
            callee.func_nodes@, callee.regions@, callee.entry_core.regs@, callee.entry_core.flags,
            callee.entry_core.rip, Seq::empty(), env_cal,
        ),
        forall|a: u64| #[trigger] rel_dummy_pp.mem_readable[a] ==> (
            s1_m.mem_dma[a] == rel_dummy_pp.mem_dma[a]
            && s2_m.mem_dma[a] == rel_dummy_pp.mem_dma[a]
        ),
        forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==> s1_res.mem[a] == s1_m.mem[a],
        forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==> s2_res.mem[a] == s2_m.mem[a],
        spec_untouched_mem_holds(
            callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s1_m, s1_res,
        ),
        spec_untouched_mem_holds(
            callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s2_m, s2_res,
        ),
    ensures
        spec_mask_subset(spec_eff_m3_untouched(m3_func, next_b), post_push_untouched),
        spec_untouched_mem_holds(
            func.blocks@[next_b].nodes@, func.regions@,
            spec_eff_m3_untouched(m3_func, next_b), next_env, s1_m, s1_res,
        ),
        spec_untouched_mem_holds(
            func.blocks@[next_b].nodes@, func.regions@,
            spec_eff_m3_untouched(m3_func, next_b), next_env, s2_m, s2_res,
        ),
{
    let req_mask = spec_eff_m3_untouched(m3_func, next_b);
    lemma_mask_subset_trans(req_mask, ret_untouched, post_push_untouched);
    let func_efn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let next_block = func.blocks@[next_b];
    let cal_efn_sub = callee.func_nodes@.subrange(0, callee.entry_func_node_len as int);
    lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
    assert(spec_block_header_wf(func, next_block));
    if m3_func.is_none() {
        lemma_untouched_mem_holds_zero(next_block.nodes@, func.regions@, next_env, s1_m, s1_res);
        lemma_untouched_mem_holds_zero(next_block.nodes@, func.regions@, next_env, s2_m, s2_res);
        return;
    }
    assert forall|a: u64|
        #[trigger] spec_addr_in_region_mask(next_block.nodes@, func.regions@, req_mask, next_env, a)
    implies s1_res.mem[a] == s1_m.mem[a] && s2_res.mem[a] == s2_m.mem[a] by {
        let r = choose|r: int|
            0 <= r < func.regions@.len()
            && spec_mask_has_region(req_mask, r)
            && spec_region_contains(
                spec_region_base(next_block.nodes@, func.regions@[r], next_env),
                spec_region_len(next_block.nodes@, func.regions@[r], next_env),
                a,
            );
        assert(spec_untouched_mask_wf(req_mask, func.regions@));
        assert(spec_region_wf(func.regions@[r], func.entry_func_node_len as int));
        assert(func.regions@[r].kind == RegionKind::BufferRw && !func.regions@[r].is_dma);
        assert(next_block.nodes@.subrange(0, func.entry_func_node_len as int) =~= func_efn);
        assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= func_efn);
        lemma_eval_node_prefix(func_efn, next_block.nodes@, func.regions@[r].base_node as nat, next_env);
        lemma_eval_node_prefix(func_efn, block.nodes@, func.regions@[r].base_node as nat, env_pp);
        lemma_eval_node_env_prefix(func_efn, func.num_func_vars as nat, func.regions@[r].base_node as nat, next_env, env_pp);
        lemma_eval_node_prefix(func_efn, next_block.nodes@, func.regions@[r].len_node as nat, next_env);
        lemma_eval_node_prefix(func_efn, block.nodes@, func.regions@[r].len_node as nat, env_pp);
        lemma_eval_node_env_prefix(func_efn, func.num_func_vars as nat, func.regions@[r].len_node as nat, next_env, env_pp);
        assert(spec_region_contains(
            spec_region_base(block.nodes@, func.regions@[r], env_pp),
            spec_region_len(block.nodes@, func.regions@[r], env_pp),
            a,
        ));
        assert(spec_addr_in_region_mask(block.nodes@, func.regions@, req_mask, env_pp, a));
        lemma_all_u64_contains(a);
        lemma_scan_region_byte_exact(block.nodes@, func.regions@, rdata_base, rdata, Seq::empty(), env_pp, r, a, 0);
        assert(rel_dummy_pp.mem_readable[a]);
        lemma_in_region_mask_implies_not_dma(block.nodes@, func.regions@, rdata_base, rdata, req_mask, env_pp, a);
        assert(!rel_dummy_pp.mem_dma[a]);
        assert(!s1_m.mem_dma[a] && !s2_m.mem_dma[a]);
        if rel_cal_in.mem_writable[a] {
            let cw = choose|cw: int|
                0 <= cw < callee.regions@.len()
                && spec_region_is_writable((#[trigger] callee.regions@[cw]).kind)
                && spec_region_contains(
                    spec_region_base(callee.func_nodes@, callee.regions@[cw], env_cal),
                    spec_region_len(callee.func_nodes@, callee.regions@[cw], env_cal),
                    a,
                );
            let hw = cc.region_binds@[cw].caller_region_idx as int;
            let env_cal_base = spec_subst_env(block.nodes@, cc.callee_var_subst@, env_pp);
            assert(env_cal.vars == env_cal_base.vars && env_cal.pub_mem == env_cal_base.pub_mem);
            lemma_regions_wf_monotone(callee.regions@, callee.entry_func_node_len as int, callee.func_nodes@.len() as int);
            assert(spec_region_wf(callee.regions@[cw], callee.func_nodes@.len() as int));
            lemma_eval_node_same_sym(callee.func_nodes@, callee.regions@[cw].base_node as nat, env_cal, env_cal_base);
            lemma_eval_node_same_sym(callee.func_nodes@, callee.regions@[cw].len_node as nat, env_cal, env_cal_base);
            assert(spec_region_contains(
                spec_region_base(callee.func_nodes@, callee.regions@[cw], env_cal_base),
                spec_region_len(callee.func_nodes@, callee.regions@[cw], env_cal_base),
                a,
            ));
            assert(spec_callee_bind_geom_ok(
                block.nodes@, func.regions@, callee.func_nodes@, cc.callee_var_subst@,
                callee.regions@[cw], cc.region_binds@[cw], env_pp,
            ));
            assert(spec_region_contains(
                spec_region_base(block.nodes@, func.regions@[hw], env_pp),
                spec_region_len(block.nodes@, func.regions@[hw], env_pp),
                a,
            ));
            if hw != r {
                assert(!spec_regions_may_overlap(func.regions@[r].kind, func.regions@[hw].kind));
                assert(spec_ranges_disjoint(
                    spec_region_base(block.nodes@, func.regions@[r], env_pp),
                    spec_region_len(block.nodes@, func.regions@[r], env_pp) as nat,
                    spec_region_base(block.nodes@, func.regions@[hw], env_pp),
                    spec_region_len(block.nodes@, func.regions@[hw], env_pp) as nat,
                ));
                assert(false);
            }
            assert(spec_mask_has_region(ret_untouched, r));
            assert(spec_mask_has_region(untouched_callee_regions, cw));
            assert(spec_region_wf(callee.regions@[cw], callee.entry_func_node_len as int));
            lemma_eval_node_prefix(cal_efn_sub, callee.func_nodes@, callee.regions@[cw].base_node as nat, env_cal);
            lemma_eval_node_prefix(cal_efn_sub, callee.func_nodes@, callee.regions@[cw].base_node as nat, exit_cal_env);
            lemma_eval_node_env_prefix(cal_efn_sub, callee.num_func_vars as nat, callee.regions@[cw].base_node as nat, exit_cal_env, env_cal);
            lemma_eval_node_prefix(cal_efn_sub, callee.func_nodes@, callee.regions@[cw].len_node as nat, env_cal);
            lemma_eval_node_prefix(cal_efn_sub, callee.func_nodes@, callee.regions@[cw].len_node as nat, exit_cal_env);
            lemma_eval_node_env_prefix(cal_efn_sub, callee.num_func_vars as nat, callee.regions@[cw].len_node as nat, exit_cal_env, env_cal);
            assert(spec_addr_in_region_mask(callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, a));
        }
    };
}

/// Checks one return variant (`use_alt = false` on passed `callee`/`m3_callee`) of `Call`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
fn check_m3_term_call_return_exec(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    callee: &FuncCert<'_>,
    m3_callee: Option<&M3FuncCert<'_>>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    fallthrough: u64,
    post_push_untouched: u64,
    untouched_callee_regions: u64,
    cc: &CallCert<'_>,
    m3_cc: &M3CallCert<'_>,
    single_trace: bool,
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_untouched_mask_wf(post_push_untouched, func.regions@),
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_m3_func_opt_wf(*callee, spec_m3_func_opt_of_ref(m3_callee)),
        spec_untouched_mask_wf(untouched_callee_regions, callee.regions@),
        spec_block_header_wf(*func, *block),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, block.nodes@.len() as int),
        spec_no_param_ov_on_pub_ranges(
            old(overrides)@.subrange(0, *old(ov_len) as int),
            pub_ranges@.subrange(0, pr_len as int),
        ),
        callee.func_nodes@.len() <= MAX_BLOCK_NODES,
        callee.postconditions@.len() <= 64,
        cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
        cc.callee_node_map@.len() == (callee.entry_func_node_len as nat),
        cc.callee_exit_var_nodes@.len() == ((callee.num_exit_vars - callee.num_func_vars) as nat),
        cc.callee_exit_node_map@.len() == (callee.func_nodes@.len() - (callee.entry_func_node_len as int)),
        cc.region_binds@.len() == callee.regions@.len(),
        forall|cr: int| 0 <= cr < cc.region_binds@.len() ==> (
            ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len()
            && (spec_region_is_writable(callee.regions@[cr].kind)
                ==> spec_region_is_writable(func.regions@[cc.region_binds@[cr].caller_region_idx as int].kind))
        ),
        forall|env: PubEnv, cr: int|
            spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                && 0 <= cr < callee.regions@.len()
            ==> (
                spec_callee_bind_geom_ok(
                    block.nodes@, func.regions@, callee.func_nodes@, cc.callee_var_subst@,
                    #[trigger] callee.regions@[cr], cc.region_binds@[cr], env,
                )
                && spec_m3_callee_bind_default_ok(
                    block.nodes@, func.regions@,
                    old(overrides)@.subrange(0, *old(ov_len) as int),
                    pub_ranges@.subrange(0, pr_len as int),
                    callee.func_nodes@, cc.callee_var_subst@,
                    callee.regions@[cr], cc.region_binds@[cr], env, single_trace,
                )
            ),
        spec_caller_invs_preserved_across_callee(
            *func, *callee, block.nodes@, block.steps@, rdata_base, rdata@, cc.callee_var_subst@,
        ),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (forall|env: PubEnv, env_pp: PubEnv,
                param_env1: Seq<u8>, param_env2: Seq<u8>,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState,
                s1_cal_ret: SpecConcreteState, s2_cal_ret: SpecConcreteState, exit_cal_env: PubEnv|
            #[trigger] trig_m3_call_ret(env, env_pp, param_env1, param_env2, s1_m, s2_m, s1_cal_ret, s2_cal_ret, exit_cal_env)
                && env.vars.len() == (block.num_vars as nat)
                && env_pp.vars == env.vars
                && env_pp.pub_mem == env.pub_mem
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env_pp.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_pp)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env_pp)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_pp)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env_pp)
                && rel_matches(
                    spec_with_pub_ranges(
                        block.nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env_pp,
                        spec_instantiate_rel(
                            block.nodes@, func.regions@, old(core).regs@, old(core).flags,
                            old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env_pp,
                        ),
                    ),
                    param_env1, s1_m,
                )
                && rel_matches(
                    spec_with_pub_ranges(
                        block.nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env_pp,
                        spec_instantiate_rel(
                            block.nodes@, func.regions@, old(core).regs@, old(core).flags,
                            old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env_pp,
                        ),
                    ),
                    param_env2, s2_m,
                )
                && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_pp, s1_m)
                && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_pp, s2_m)
                && ({
                    let env_cal_base = spec_subst_env(block.nodes@, cc.callee_var_subst@, env_pp);
                    let env_cal = PubEnv { rw_pub_mem: s1_m.mem, ..env_cal_base };
                    let rel_cal_in = spec_eff_m3_block_entry_rel(*callee, callee.blocks@[0], spec_m3_func_opt_of_ref(m3_callee), 0, env_cal);
                    spec_m3_term_call_entry_ok(
                        *callee, spec_m3_func_opt_of_ref(m3_callee), rdata_base, rdata@, env_pp.pub_mem, s1_m, s2_m, env_cal_base, env_cal, fallthrough,
                    )
                        && s1_cal_ret.rip == fallthrough
                        && s2_cal_ret.rip == fallthrough
                        && s1_cal_ret.mem_dma == s1_m.mem_dma
                        && s2_cal_ret.mem_dma == s2_m.mem_dma
                        && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                        && spec_all_constraints_hold(callee.func_nodes@, callee.postconditions@, exit_cal_env)
                        && rel_matches(spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), false, exit_cal_env), spec_callee_param_env(*callee, s1_m), s1_cal_ret)
                        && rel_matches(spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), false, exit_cal_env), spec_callee_param_env(*callee, s2_m), s2_cal_ret)
                        && spec_func_region_invs_hold(*callee, exit_cal_env, s1_cal_ret)
                        && spec_func_region_invs_hold(*callee, exit_cal_env, s2_cal_ret)
                        && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==>
                            s1_cal_ret.mem[a] == s1_m.mem[a])
                        && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==>
                            s2_cal_ret.mem[a] == s2_m.mem[a])
                        && (forall|a: u64|
                            !#[trigger] rel_cal_in.mem_writable[a]
                                && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                                && s1_m.mem[a] == s2_m.mem[a]
                            ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
                        && (single_trace ==> s1_m == s2_m && param_env1 == param_env2 && s1_cal_ret == s2_cal_ret)
                        && spec_untouched_mem_holds(
                            callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s1_m, s1_cal_ret,
                        )
                        && spec_untouched_mem_holds(
                            callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s2_m, s2_cal_ret,
                        )
                })
            ==> spec_m3_call_return_continues(
                *func, spec_m3_func_opt_of_ref(m3_func), rdata_base, rdata@, env, param_env1, param_env2, post_push_untouched, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
            )),
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let cal_efn = callee.entry_func_node_len as usize;
    let cal_fn = callee.func_nodes.len();
    let extra_exit_vars = (callee.num_exit_vars - callee.num_func_vars) as usize;
    let post_push_core = *core;
    let post_push_ov_len = *ov_len;
    let ghost post_push_ovs = overrides@.subrange(0, post_push_ov_len as int);
    let ghost post_push_prs = pub_ranges@.subrange(0, pr_len as int);
    let pre_call_cv = *cur_var;

    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
    }

    let Some((new_cv, full_cal_vs, full_cal_nm, mapped_post)) = prepare_call_arrays_exec(
        func, callee, block, rdata_base, rdata, var_bounds,
        &post_push_core, overrides, post_push_ov_len, pre_call_cv, cc,
    ) else {
        return false;
    };
    *cur_var = new_cv;

    if extra_exit_vars > 0 {
        proof {
            let prs_sub = pub_ranges@.subrange(0, pr_len as int);
            assert forall|k: int| 0 <= k < (pr_len as int) implies (
                ((#[trigger] pub_ranges@[k]).off_node as int) < nodes@.len()
                && (pub_ranges@[k].len_node as int) < nodes@.len()
            ) by {
                assert(prs_sub[k] == pub_ranges@[k]);
                assert(spec_pub_range_wf(prs_sub[k], func.regions@, nodes@.len() as int));
            };
        }
        if !check_pub_ranges_var_bounds_exec(pub_ranges, pr_len, var_bounds, pre_call_cv, Ghost(nodes@)) {
            return false;
        }
    }

    proof {
        assert(callee.func_nodes@.subrange(0, cal_fn as int) =~= callee.func_nodes@);
        assert(full_cal_vs@.subrange(0, callee.num_func_vars as int) =~= cc.callee_var_subst@);
        assert forall|env: PubEnv, cr_b: int|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && 0 <= cr_b < callee.regions@.len()
            implies (
                spec_callee_bind_geom_ok(
                    nodes@, func.regions@, callee.func_nodes@,
                    full_cal_vs@.subrange(0, callee.num_func_vars as int),
                    #[trigger] callee.regions@[cr_b], cc.region_binds@[cr_b], env,
                )
                && spec_m3_callee_bind_default_ok(
                    nodes@, func.regions@, post_push_ovs, post_push_prs,
                    callee.func_nodes@,
                    full_cal_vs@.subrange(0, callee.num_func_vars as int),
                    callee.regions@[cr_b], cc.region_binds@[cr_b], env, single_trace,
                )
            )
        by {
            let _ = callee.regions@[cr_b];
        };
    }
    if !check_node_prefix_embedding(
        callee.func_nodes, cal_fn, callee.num_exit_vars, nodes, num_vars, &full_cal_vs, &full_cal_nm,
    ) {
        return false;
    }

    let Some((res_core, res_prs, res_pr_len)) = apply_m3_callee_return_state_exec(
        nodes, num_vars, func.regions, steps, &mapped_post, rdata_base, rdata,
        callee, m3_callee, untouched_callee_regions, &full_cal_vs, &full_cal_nm,
        cc.region_binds, cc.exit_mem_transfers, m3_cc.exit_range_transfers,
        fallthrough, &post_push_core, overrides, ov_len, pub_ranges, pr_len, single_trace,
    ) else {
        return false;
    };
    *core = res_core;

    if !check_m3_edge_cert(
        func, m3_func, rdata_base, rdata, nodes, num_vars, steps, None, &mapped_post,
        core, overrides, *ov_len, &res_prs, res_pr_len, &cc.ret_edge, m3_cc.ret_edge_ranges,
        m3_cc.post_call_pub_range_ops,
    ) {
        return false;
    }

    let mut ret_untouched: u64 = post_push_untouched;
    let mut cr_i: usize = 0;
    while cr_i < callee.regions.len()
        invariant
            0 <= cr_i <= callee.regions@.len(),
            callee.regions@.len() == cc.region_binds@.len(),
            forall|cr: int| 0 <= cr < cc.region_binds@.len() ==> (
                ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len()
            ),
            spec_untouched_mask_wf(post_push_untouched, func.regions@),
            spec_untouched_mask_wf(ret_untouched, func.regions@),
            spec_mask_subset(ret_untouched, post_push_untouched),
            forall|cr: int| 0 <= cr < cr_i
                && spec_region_is_writable((#[trigger] callee.regions@[cr]).kind)
                && !spec_mask_has_region(untouched_callee_regions, cr)
                ==> !spec_mask_has_region(ret_untouched, cc.region_binds@[cr].caller_region_idx as int),
        decreases callee.regions@.len() - cr_i,
    {
        let c_reg = callee.regions[cr_i];
        if region_is_writable_exec(c_reg.kind) && !mask_has_region_exec(untouched_callee_regions, cr_i) {
            let hr = cc.region_binds[cr_i].caller_region_idx as usize;
            let ghost old_ret_u = ret_untouched;
            ret_untouched = clear_region_bit_exec(ret_untouched, hr);
            proof {
                lemma_untouched_mask_wf_clear(old_ret_u, func.regions@, hr as int);
                lemma_mask_subset_clear(old_ret_u, hr as int);
                lemma_mask_subset_trans(ret_untouched, old_ret_u, post_push_untouched);
                assert forall|r: int| 0 <= r < func.regions@.len() implies
                    (spec_mask_has_region(ret_untouched, r)
                        <==> (spec_mask_has_region(old_ret_u, r) && r != (hr as int)))
                by {
                    lemma_clear_region_bit_spec(old_ret_u, hr as int, r);
                };
                assert(!spec_mask_has_region(ret_untouched, hr as int));
            }
        }
        cr_i += 1;
    }
    let next_b = cc.ret_edge.target_block as usize;
    if !check_mask_subset_exec(m3_block_or_empty(m3_func, next_b).entry_untouched_regions, ret_untouched) {
        return false;
    }

    proof {
        let res_ovs = overrides@.subrange(0, *ov_len as int);
        let res_prs_sub = res_prs@.subrange(0, res_pr_len as int);
        let vs_entry = full_cal_vs@.subrange(0, callee.num_func_vars as int);
        assert(vs_entry == cc.callee_var_subst@);

        assert forall|env: PubEnv, env_pp: PubEnv,
                param_env1: Seq<u8>, param_env2: Seq<u8>,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState,
                s1_cal_ret: SpecConcreteState, s2_cal_ret: SpecConcreteState, exit_cal_env: PubEnv|
            #[trigger] trig_m3_call_ret(env, env_pp, param_env1, param_env2, s1_m, s2_m, s1_cal_ret, s2_cal_ret, exit_cal_env)
                && env.vars.len() == (block.num_vars as nat)
                && env_pp.vars == env.vars
                && env_pp.pub_mem == env.pub_mem
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env_pp.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_pp)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env_pp)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_pp)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env_pp)
                && rel_matches(
                    spec_with_pub_ranges(
                        nodes@, func.regions@, post_push_prs, env_pp,
                        spec_instantiate_rel(
                            nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                            post_push_core.rip, post_push_ovs, env_pp,
                        ),
                    ),
                    param_env1, s1_m,
                )
                && rel_matches(
                    spec_with_pub_ranges(
                        nodes@, func.regions@, post_push_prs, env_pp,
                        spec_instantiate_rel(
                            nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                            post_push_core.rip, post_push_ovs, env_pp,
                        ),
                    ),
                    param_env2, s2_m,
                )
                && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env_pp, s1_m)
                && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env_pp, s2_m)
                && ({
                    let env_cal_base = spec_subst_env(nodes@, cc.callee_var_subst@, env_pp);
                    let env_cal = PubEnv { rw_pub_mem: s1_m.mem, ..env_cal_base };
                    let rel_cal_in = spec_eff_m3_block_entry_rel(*callee, callee.blocks@[0], spec_m3_func_opt_of_ref(m3_callee), 0, env_cal);
                    spec_m3_term_call_entry_ok(
                        *callee, spec_m3_func_opt_of_ref(m3_callee), rdata_base, rdata@, env_pp.pub_mem, s1_m, s2_m, env_cal_base, env_cal, fallthrough,
                    )
                        && s1_cal_ret.rip == fallthrough
                        && s2_cal_ret.rip == fallthrough
                        && s1_cal_ret.mem_dma == s1_m.mem_dma
                        && s2_cal_ret.mem_dma == s2_m.mem_dma
                        && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                        && spec_all_constraints_hold(callee.func_nodes@, callee.postconditions@, exit_cal_env)
                        && rel_matches(spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), false, exit_cal_env), spec_callee_param_env(*callee, s1_m), s1_cal_ret)
                        && rel_matches(spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), false, exit_cal_env), spec_callee_param_env(*callee, s2_m), s2_cal_ret)
                        && spec_func_region_invs_hold(*callee, exit_cal_env, s1_cal_ret)
                        && spec_func_region_invs_hold(*callee, exit_cal_env, s2_cal_ret)
                        && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==>
                            s1_cal_ret.mem[a] == s1_m.mem[a])
                        && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==>
                            s2_cal_ret.mem[a] == s2_m.mem[a])
                        && (forall|a: u64|
                            !#[trigger] rel_cal_in.mem_writable[a]
                                && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                                && s1_m.mem[a] == s2_m.mem[a]
                            ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
                        && (single_trace ==> s1_m == s2_m && param_env1 == param_env2 && s1_cal_ret == s2_cal_ret)
                        && spec_untouched_mem_holds(
                            callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s1_m, s1_cal_ret,
                        )
                        && spec_untouched_mem_holds(
                            callee.func_nodes@, callee.regions@, untouched_callee_regions, exit_cal_env, s2_m, s2_cal_ret,
                        )
                })
            implies spec_m3_call_return_continues(
                *func, spec_m3_func_opt_of_ref(m3_func), rdata_base, rdata@, env, param_env1, param_env2, post_push_untouched, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
            )
        by {
            lemma_m3_call_ret_env_bridge(
                *func, *callee, spec_m3_func_opt_of_ref(m3_callee), *block, rdata_base, rdata@,
                post_push_core, post_push_ovs, post_push_prs, *cc, pre_call_cv,
                full_cal_vs@, full_cal_nm@, mapped_post@, env, env_pp, s1_m, s2_m, s1_cal_ret, s2_cal_ret, exit_cal_env,
            );
            let env_ret = spec_m3_call_ret_env(num_vars, *callee, pre_call_cv, env_pp, exit_cal_env, s1_cal_ret);
            let rel_pp_m1 = spec_instantiate_rel(
                nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                post_push_core.rip, post_push_ovs, env_pp,
            );
            let rel_pp_w = spec_with_pub_ranges(nodes@, func.regions@, post_push_prs, env_pp, rel_pp_m1);
            let rel_res_m1 = spec_instantiate_rel(
                nodes@, func.regions@, res_core.regs@, res_core.flags, res_core.rip, res_ovs, env_ret,
            );
            let rel_res_w = spec_with_pub_ranges(
                nodes@, func.regions@, res_prs_sub, env_ret, rel_res_m1,
            );
            assert(spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), false, exit_cal_env)
                == spec_with_pub_ranges(
                    callee.func_nodes@, callee.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env,
                    spec_func_exit_rel(*callee, exit_cal_env),
                ));
            let s1_res = SpecConcreteState {
                mem_readable: s1_m.mem_readable,
                mem_writable: s1_m.mem_writable,
                mem_sink: s1_m.mem_sink,
                ..s1_cal_ret
            };
            let s2_res = SpecConcreteState {
                mem_readable: s2_m.mem_readable,
                mem_writable: s2_m.mem_writable,
                mem_sink: s2_m.mem_sink,
                ..s2_cal_ret
            };
            assert(rel_matches(rel_res_w, param_env1, s1_res));
            assert(rel_matches(rel_res_w, param_env2, s2_res));

            let env_ret_s = spec_sync_rw_pub_mem(env_ret, rel_res_m1.mem);
            let next_b = cc.ret_edge.target_block as int;
            let next_env = spec_canonical_block_env(*func, func.blocks@[next_b], spec_subst_env(nodes@, cc.ret_edge.var_subst@, env_ret_s));
            assert(rel_subsumes(spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env), rel_res_w));
            lemma_rel_subsumes_matches(spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env), rel_res_w, param_env1, s1_res);
            lemma_rel_subsumes_matches(spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env), rel_res_w, param_env2, s2_res);

            let rel_dummy_pp = spec_instantiate_rel(
                nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                func.entry_core.rip, Seq::empty(), env_pp,
            );
            assert(rel_pp_w.mem_readable == rel_pp_m1.mem_readable);
            assert(rel_pp_w.mem_dma == rel_pp_m1.mem_dma);
            assert forall|a: u64| #[trigger] rel_dummy_pp.mem_readable[a] implies (
                s1_m.mem_dma[a] == rel_dummy_pp.mem_dma[a]
                && s2_m.mem_dma[a] == rel_dummy_pp.mem_dma[a]
            ) by {
                lemma_all_u64_contains(a);
                assert(rel_pp_w.mem_readable[a]);
                assert(rel_dummy_pp.mem_dma[a] == rel_pp_m1.mem_dma[a]);
            };
            let env_cal_base = spec_subst_env(nodes@, cc.callee_var_subst@, env_pp);
            let env_cal = PubEnv { rw_pub_mem: s1_m.mem, ..env_cal_base };
            let rel_cal_in = spec_eff_m3_block_entry_rel(*callee, callee.blocks@[0], spec_m3_func_opt_of_ref(m3_callee), 0, env_cal);
            let rel_cal_base = spec_instantiate_rel(
                callee.func_nodes@, callee.regions@, callee.entry_core.regs@, callee.entry_core.flags,
                callee.entry_core.rip, Seq::empty(), env_cal,
            );
            assert(rel_cal_in.mem_writable == rel_cal_base.mem_writable);
            lemma_m3_call_return_untouched_preserved(
                *func, spec_m3_func_opt_of_ref(m3_func), *callee, *block, rdata_base, rdata@, *cc,
                post_push_untouched, untouched_callee_regions, ret_untouched, next_b,
                env, env_pp, env_cal, exit_cal_env, next_env,
                rel_dummy_pp, rel_cal_base, s1_m, s2_m, s1_res, s2_res,
            );
            lemma_m3_call_ret_invs_continue(
                *func, spec_m3_func_opt_of_ref(m3_func), *callee, spec_m3_func_opt_of_ref(m3_callee), *block, rdata_base, rdata@,
                post_push_core, post_push_prs, *cc, next_b, env, env_pp, env_ret, next_env,
                param_env1, param_env2, post_push_untouched, s1_m, s2_m, s1_cal_ret, s2_cal_ret, exit_cal_env,
            );
        };
    }
    true
}

// ============================================================================
// 5. Public M3 `Call` Terminator Entry Point (`check_m3_term_call`)
// ============================================================================

/// Checks an interprocedural M3 `Call` terminator (`CallCert` + `M3CallCert`).
#[verifier::spinoff_prover]
#[verifier::rlimit(140)]
pub(crate) fn check_m3_term_call(
    funcs: &[FuncCert<'_>],
    m3_funcs: Option<&[M3FuncCert<'_>]>,
    fn_idx: usize,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    cc: &CallCert<'_>,
    m3_cc_opt: Option<&M3CallCert<'_>>,
    single_trace: bool,
) -> (ok: bool)
    requires
        fn_idx < funcs@.len(),
        !funcs@[fn_idx as int].uses_simd,
        spec_m3_funcs_opt_len_eq(funcs@, spec_m3_funcs_opt_of_ref(m3_funcs)),
        forall|fi: int| 0 <= fi < funcs@.len() ==> (
            spec_func_wf(#[trigger] funcs@[fi], rdata_base, rdata@)
            && spec_m3_func_opt_wf(funcs@[fi], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fi))
        ),
        spec_untouched_mask_wf(cur_untouched, funcs@[fn_idx as int].regions@),
        spec_block_header_wf(funcs@[fn_idx as int], *block),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), funcs@[fn_idx as int].regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(funcs@[fn_idx as int].regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), funcs@[fn_idx as int].regions@, block.nodes@.len() as int),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            funcs@[fn_idx as int].isr_frame_region.is_none()
            && fn_idx < (cc.callee_idx as usize)
            && (cc.callee_idx as usize) < funcs@.len()
            && (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    block.nodes@,
                    funcs@[fn_idx as int].regions@,
                    pub_ranges@.subrange(0, pr_len as int),
                    env,
                    spec_instantiate_rel(
                        block.nodes@,
                        funcs@[fn_idx as int].regions@,
                        old(core).regs@,
                        old(core).flags,
                        old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        env,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(funcs@[fn_idx as int], *block, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                ==> spec_step_inst_ct(
                    inst,
                    inst_len,
                    spec_with_pub_ranges(
                        block.nodes@,
                        funcs@[fn_idx as int].regions@,
                        pub_ranges@.subrange(0, pr_len as int),
                        env,
                        spec_instantiate_rel(
                            block.nodes@,
                            funcs@[fn_idx as int].regions@,
                            old(core).regs@,
                            old(core).flags,
                            old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int),
                            env,
                        ),
                    ),
                ).is_some())
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_m: SpecConcreteState, s2_m: SpecConcreteState|
                #![trigger
                    rel_matches(
                        spec_with_pub_ranges(
                            block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env,
                            spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env),
                        ),
                        param_env1, s1_pre,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env,
                            spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env),
                        ),
                        param_env2, s2_pre,
                    ),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(
                        spec_step_inst_ct(
                            inst, inst_len,
                            spec_with_pub_ranges(
                                block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env,
                                spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env),
                            ),
                        ).unwrap(),
                        param_env1, s1_m,
                    ),
                    rel_matches(
                        spec_step_inst_ct(
                            inst, inst_len,
                            spec_with_pub_ranges(
                                block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env,
                                spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env),
                            ),
                        ).unwrap(),
                        param_env2, s2_m,
                    )
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(funcs@[fn_idx as int], *block, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_pre_b = spec_instantiate_rel(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_pre_w = spec_with_pub_ranges(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            pub_ranges@.subrange(0, pr_len as int), env, rel_pre_b,
                        );
                        let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
                        rel_matches(rel_pre_w, param_env1, s1_pre)
                            && rel_matches(rel_pre_w, param_env2, s2_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s2_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s1_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                            && rel_matches(rel_step_w, param_env1, s1_m)
                            && rel_matches(rel_step_w, param_env2, s2_m)
                            && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                    })
                ==> exists|pre_call_untouched: u64, env_cal: PubEnv|
                    spec_mask_subset(pre_call_untouched, cur_untouched)
                    && spec_untouched_mem_holds(
                        block.nodes@, funcs@[fn_idx as int].regions@, pre_call_untouched, env, s1_pre, s1_m,
                    )
                    && spec_untouched_mem_holds(
                        block.nodes@, funcs@[fn_idx as int].regions@, pre_call_untouched, env, s2_pre, s2_m,
                    )
                    && #[trigger] spec_m3_call_witness_valid(
                        funcs@[fn_idx as int],
                        spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int),
                        funcs@[cc.callee_idx as int],
                        spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), cc.callee_idx as int),
                        rdata_base,
                        rdata@,
                        env,
                        param_env1,
                        param_env2,
                        pre_call_untouched,
                        s1_m,
                        s2_m,
                        env_cal,
                    ))
        ),
{
    let X86Inst::Call { target } = inst else { return false; };
    let cidx = cc.callee_idx as usize;
    if cidx <= fn_idx || cidx >= funcs.len() {
        return false;
    }
    let func = &funcs[fn_idx];
    let m3_func = m3_func_opt_at(m3_funcs, fn_idx);
    let callee = &funcs[cidx];
    let m3_callee = m3_func_opt_at(m3_funcs, cidx);
    let m3_cc = &m3_call_or_empty(m3_cc_opt);
    proof {
        assert(spec_func_wf(*func, rdata_base, rdata@));
        assert(spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)));
        assert(spec_func_wf(*callee, rdata_base, rdata@));
        assert(spec_m3_func_opt_wf(*callee, spec_m3_func_opt_of_ref(m3_callee)));
    }
    if callee.entry_rip != target
        || func.isr_frame_region.is_some()
        || callee.isr_frame_region.is_some()
        || (callee.uses_simd && (callee.alt_exit.is_some()
            || match m3_callee {
                Some(mc) => mc.entry_pub_ranges.len() > 0 || (mc.blocks.len() > 0 && mc.blocks[0].entry_pub_ranges.len() > 0),
                None => false,
            }))
    {
        return false;
    }
    if let Some(cal_irq) = callee.expected_irq_rip {
        match func.expected_irq_rip {
            Some(fn_irq) => {
                if cal_irq != fn_irq {
                    return false;
                }
            }
            None => return false,
        }
    }
    let cal_efn = callee.entry_func_node_len as usize;
    let cal_fn = callee.func_nodes.len();
    let extra_exit_vars = (callee.num_exit_vars - callee.num_func_vars) as usize;
    let extra_exit_nodes = cal_fn - cal_efn;
    if cal_fn > MAX_BLOCK_NODES
        || callee.postconditions.len() > 64
        || cc.callee_var_subst.len() != (callee.num_func_vars as usize)
        || cc.callee_node_map.len() != cal_efn
        || cc.callee_exit_var_nodes.len() != extra_exit_vars
        || cc.callee_exit_node_map.len() != extra_exit_nodes
    {
        return false;
    }
    let fallthrough = core.rip.wrapping_add(inst_len);
    let ghost orig_core = *core;
    let ghost pre_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
    let ghost prs = pub_ranges@.subrange(0, pr_len as int);

    if !step_m3_term_call_push_exec(
        func, block, rdata_base, rdata, core, overrides, ov_len,
        pub_ranges, pr_len, inst, inst_len, target, fallthrough, cc,
    ) {
        return false;
    }
    let post_push_core = *core;
    let post_push_ov_len = *ov_len;
    let post_push_cur_var = *cur_var;
    let post_push_untouched = clear_region_bit_exec(cur_untouched, cc.push_mem.region_idx as usize);
    proof {
        lemma_untouched_mask_wf_clear(cur_untouched, func.regions@, cc.push_mem.region_idx as int);
        lemma_mask_subset_clear(cur_untouched, cc.push_mem.region_idx as int);
    }
    let ghost post_push_ovs = overrides@.subrange(0, post_push_ov_len as int);

    if !check_m3_term_call_callee_entry_exec(
        func, callee, m3_callee, block, rdata_base, rdata,
        &post_push_core, overrides, post_push_ov_len, pub_ranges, pr_len,
        fallthrough, cc, m3_cc, single_trace,
    ) {
        return false;
    }

    let mut alt_ovs = [TrackedMemByte { region_idx: 0, off: 0, val: AbsByte::Secret }; MAX_OVERRIDES];
    if callee.alt_exit.is_some() {
        if post_push_ov_len > MAX_OVERRIDES {
            return false;
        }
        let mut oi: usize = 0;
        while oi < post_push_ov_len
            invariant
                0 <= oi <= post_push_ov_len,
                post_push_ov_len <= MAX_OVERRIDES,
                post_push_ov_len <= overrides@.len(),
                alt_ovs@.len() == MAX_OVERRIDES,
                forall|k: int| 0 <= k < oi ==> #[trigger] alt_ovs@[k] == overrides@[k],
            decreases post_push_ov_len - oi,
        {
            alt_ovs[oi] = overrides[oi];
            oi += 1;
        }
        proof {
            assert(alt_ovs@.subrange(0, post_push_ov_len as int) =~= post_push_ovs);
        }
    }

    proof {
        lemma_untouched_mask_wf_zero(callee.regions@);
    }
    if !check_m3_term_call_return_exec(
        func, m3_func, callee, m3_callee, block, rdata_base, rdata, var_bounds,
        cur_var, core, overrides, ov_len, pub_ranges, pr_len, fallthrough, post_push_untouched, 0u64, cc, m3_cc, single_trace,
    ) {
        return false;
    }

    if let Some(alt_exit) = callee.alt_exit {
        let Some(alt_ret) = cc.alt_ret else {
            return false;
        };
        if alt_exit.postconditions.len() > 64
            || alt_ret.callee_exit_var_nodes.len() != extra_exit_vars
            || alt_ret.callee_exit_node_map.len() != extra_exit_nodes
        {
            return false;
        }
        let alt_callee = FuncCert {
            postconditions: alt_exit.postconditions,
            exit_core: alt_exit.exit_core,
            exit_overrides: alt_exit.exit_overrides,
            alt_exit: None,
            ..*callee
        };
        let alt_m3_callee_val;
        let alt_m3_callee: Option<&M3FuncCert<'_>> = match m3_callee {
            Some(mc) => {
                alt_m3_callee_val = M3FuncCert {
                    exit_pub_ranges: mc.alt_exit_pub_ranges,
                    alt_exit_pub_ranges: &[],
                    alt_exit_untouched_regions: 0u64,
                    ..*mc
                };
                Some(&alt_m3_callee_val)
            }
            None => None,
        };
        let alt_cc = CallCert {
            exit_mem_transfers: alt_ret.exit_mem_transfers,
            callee_exit_var_nodes: alt_ret.callee_exit_var_nodes,
            callee_exit_node_map: alt_ret.callee_exit_node_map,
            ret_edge: alt_ret.ret_edge,
            alt_ret: None,
            ..*cc
        };
        let alt_m3_cc = M3CallCert {
            exit_range_transfers: m3_cc.alt_exit_range_transfers,
            ret_edge_ranges: m3_cc.alt_ret_edge_ranges,
            post_call_pub_range_ops: m3_cc.alt_post_call_pub_range_ops,
            alt_exit_range_transfers: &[],
            alt_ret_edge_ranges: &[],
            alt_post_call_pub_range_ops: &[],
            ..*m3_cc
        };
        let mut alt_cur_var = post_push_cur_var;
        let mut alt_core = post_push_core;
        let mut alt_ov_len = post_push_ov_len;
        proof {
            lemma_alt_func_wf(*callee, alt_exit, rdata_base, rdata@);
            assert(spec_m3_func_opt_wf(alt_callee, spec_m3_func_opt_of_ref(alt_m3_callee)));
            assert(spec_caller_invs_preserved_across_callee(
                *func, alt_callee, block.nodes@, block.steps@, rdata_base, rdata@, alt_cc.callee_var_subst@,
            )) by {
                assert forall|env: PubEnv, exit_cal_env: PubEnv, s_m: SpecConcreteState, s_cal_ret: SpecConcreteState|
                    spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                        && ({
                            let env_cal = spec_subst_env(block.nodes@, alt_cc.callee_var_subst@, env);
                            spec_regions_env_valid(alt_callee.func_nodes@, alt_callee.regions@, rdata_base, rdata@, env_cal)
                                && spec_env_agrees_func_prefix(alt_callee.num_func_vars as nat, exit_cal_env, env_cal)
                                && (forall|a: u64|
                                    !#[trigger] spec_func_entry_rel(alt_callee, env_cal).mem_writable[a] && !s_m.mem_dma[a]
                                    ==> s_cal_ret.mem[a] == s_m.mem[a])
                        })
                        && (forall|a: u64|
                            #[trigger] spec_instantiate_rel(
                                block.nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                                func.entry_core.rip, Seq::empty(), env,
                            ).mem_readable[a]
                            ==> (s_m.mem_dma[a]
                                == spec_instantiate_rel(
                                    block.nodes@, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                                    func.entry_core.rip, Seq::empty(), env,
                                ).mem_dma[a]))
                        && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s_m)
                        && spec_func_region_invs_hold(alt_callee, exit_cal_env, s_cal_ret)
                    implies spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s_cal_ret)
                by {
                    let env_cal = spec_subst_env(block.nodes@, cc.callee_var_subst@, env);
                    assert(spec_func_entry_rel(alt_callee, env_cal) == spec_func_entry_rel(*callee, env_cal));
                    assert(spec_func_region_invs_hold(*callee, exit_cal_env, s_cal_ret));
                    assert(spec_caller_invs_preserved_across_callee(
                        *func, *callee, block.nodes@, block.steps@, rdata_base, rdata@, cc.callee_var_subst@,
                    ));
                };
            };
        }
        if !check_m3_term_call_return_exec(
            func, m3_func, &alt_callee, alt_m3_callee, block, rdata_base, rdata, var_bounds,
            &mut alt_cur_var, &mut alt_core, &mut alt_ovs, &mut alt_ov_len,
            pub_ranges, pr_len, fallthrough, post_push_untouched, m3_func_or_empty(m3_callee).alt_exit_untouched_regions, &alt_cc, &alt_m3_cc, single_trace,
        ) {
            return false;
        }
    }

    proof {
        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState|
            #![trigger
                rel_matches(
                    spec_with_pub_ranges(
                        block.nodes@, func.regions@, prs, env,
                        spec_instantiate_rel(block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env),
                    ),
                    param_env1, s1_pre,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        block.nodes@, func.regions@, prs, env,
                        spec_instantiate_rel(block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env),
                    ),
                    param_env2, s2_pre,
                ),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(
                    spec_step_inst_ct(
                        inst, inst_len,
                        spec_with_pub_ranges(
                            block.nodes@, func.regions@, prs, env,
                            spec_instantiate_rel(block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env),
                        ),
                    ).unwrap(),
                    param_env1, s1_m,
                ),
                rel_matches(
                    spec_step_inst_ct(
                        inst, inst_len,
                        spec_with_pub_ranges(
                            block.nodes@, func.regions@, prs, env,
                            spec_instantiate_rel(block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env),
                        ),
                    ).unwrap(),
                    param_env2, s2_m,
                )
            ]
            env.vars.len() == (block.num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_pre_b = spec_instantiate_rel(
                        block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env,
                    );
                    let rel_pre_w = spec_with_pub_ranges(block.nodes@, func.regions@, prs, env, rel_pre_b);
                    let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
                    rel_matches(rel_pre_w, param_env1, s1_pre)
                        && rel_matches(rel_pre_w, param_env2, s2_pre)
                        && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                        && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                        && spec_expected_irq_matches(*func, s1_pre)
                        && spec_expected_irq_matches(*func, s2_pre)
                        && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                            == Some((s1_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                        && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                            == Some((s2_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                        && rel_matches(rel_step_w, param_env1, s1_m)
                        && rel_matches(rel_step_w, param_env2, s2_m)
                        && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                })
            implies exists|pre_call_untouched: u64, ec: PubEnv|
                spec_mask_subset(pre_call_untouched, cur_untouched)
                && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s1_pre, s1_m)
                && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s2_pre, s2_m)
                && #[trigger] spec_m3_call_witness_valid(
                    *func, spec_m3_func_opt_of_ref(m3_func), *callee, spec_m3_func_opt_of_ref(m3_callee), rdata_base, rdata@, env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, ec,
                )
        by {
            reveal(trig_m3_call_push);
            reveal(trig_m3_call_entry);
            reveal(trig_m3_call_ret);
            lemma_eval_inst_preserves_mem_dma(inst, inst_len, ext, s1_pre);
            lemma_eval_inst_preserves_mem_dma(inst, inst_len, ext, s2_pre);
            assert(trig_m3_call_push(env, param_env1, param_env2, ext, s1_pre, s2_pre, s1_m, s2_m));
            let rel_pre_b = spec_instantiate_rel(
                block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env,
            );
            let rel_pre_w = spec_with_pub_ranges(block.nodes@, func.regions@, prs, env, rel_pre_b);
            let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
            let env_pp = spec_sync_rw_pub_mem(env, rel_step_w.mem);
            assert(trig_m3_call_entry(env_pp, param_env1, param_env2, s1_m, s2_m));
            let env_cal_base = spec_subst_env(block.nodes@, cc.callee_var_subst@, env_pp);
            let env_cal = PubEnv { rw_pub_mem: s1_m.mem, ..env_cal_base };
            assert(env_cal.pub_mem == env.pub_mem);
            let rel_cal_in = spec_eff_m3_block_entry_rel(*callee, callee.blocks@[0], spec_m3_func_opt_of_ref(m3_callee), 0, env_cal);
            let s1_cal_in = SpecConcreteState {
                mem_readable: rel_cal_in.mem_readable,
                mem_writable: rel_cal_in.mem_writable,
                mem_sink: rel_cal_in.mem_sink,
                ..s1_m
            };
            let s2_cal_in = SpecConcreteState {
                mem_readable: rel_cal_in.mem_readable,
                mem_writable: rel_cal_in.mem_writable,
                mem_sink: rel_cal_in.mem_sink,
                ..s2_m
            };
            assert(spec_expected_irq_matches(*callee, s1_cal_in));
            assert(spec_expected_irq_matches(*callee, s2_cal_in));
            assert(spec_isr_frame_inv_holds(*callee, env_cal, s1_cal_in));
            assert(spec_isr_frame_inv_holds(*callee, env_cal, s2_cal_in));
            assert forall|use_alt: bool, s1_cal_ret: SpecConcreteState, s2_cal_ret: SpecConcreteState, exit_cal_env: PubEnv|
                #![trigger
                    rel_matches(spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), use_alt, exit_cal_env), spec_callee_param_env(*callee, s1_m), s1_cal_ret),
                    rel_matches(spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), use_alt, exit_cal_env), spec_callee_param_env(*callee, s2_m), s2_cal_ret)
                ]
                spec_func_exit_ok(*callee, use_alt)
                    && s1_cal_ret.rip == fallthrough
                    && s2_cal_ret.rip == fallthrough
                    && s1_cal_ret.mem_dma == s1_m.mem_dma
                    && s2_cal_ret.mem_dma == s2_m.mem_dma
                    && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                    && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                    && spec_all_constraints_hold(callee.func_nodes@, spec_func_exit_postconditions(*callee, use_alt), exit_cal_env)
                    && rel_matches(spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), use_alt, exit_cal_env), spec_callee_param_env(*callee, s1_m), s1_cal_ret)
                    && rel_matches(spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), use_alt, exit_cal_env), spec_callee_param_env(*callee, s2_m), s2_cal_ret)
                    && spec_func_region_invs_hold(*callee, exit_cal_env, s1_cal_ret)
                    && spec_func_region_invs_hold(*callee, exit_cal_env, s2_cal_ret)
                    && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==>
                        s1_cal_ret.mem[a] == s1_m.mem[a])
                    && (forall|a: u64| !#[trigger] rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==>
                        s2_cal_ret.mem[a] == s2_m.mem[a])
                    && (forall|a: u64|
                        !#[trigger] rel_cal_in.mem_writable[a]
                            && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                            && s1_m.mem[a] == s2_m.mem[a]
                        ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
                    && (s1_m == s2_m ==> s1_cal_ret == s2_cal_ret)
                    && (use_alt ==> (
                        spec_untouched_mem_holds(
                            callee.func_nodes@, callee.regions@, spec_eff_m3_func_alt_exit_untouched(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env, s1_cal_in, s1_cal_ret,
                        )
                        && spec_untouched_mem_holds(
                            callee.func_nodes@, callee.regions@, spec_eff_m3_func_alt_exit_untouched(spec_m3_func_opt_of_ref(m3_callee)), exit_cal_env, s2_cal_in, s2_cal_ret,
                        )
                    ))
                implies spec_m3_call_return_continues(
                    *func, spec_m3_func_opt_of_ref(m3_func), rdata_base, rdata@, env, param_env1, param_env2, post_push_untouched, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
                )
            by {
                assert(trig_m3_call_ret(env, env_pp, param_env1, param_env2, s1_m, s2_m, s1_cal_ret, s2_cal_ret, exit_cal_env));
                if !use_alt {
                    lemma_untouched_mem_holds_zero(
                        callee.func_nodes@, callee.regions@, exit_cal_env, s1_m, s1_cal_ret,
                    );
                    lemma_untouched_mem_holds_zero(
                        callee.func_nodes@, callee.regions@, exit_cal_env, s2_m, s2_cal_ret,
                    );
                } else {
                    if let Some(alt_exit) = callee.alt_exit {
                        let alt_callee = FuncCert {
                            postconditions: alt_exit.postconditions,
                            exit_core: alt_exit.exit_core,
                            exit_overrides: alt_exit.exit_overrides,
                            alt_exit: None,
                            ..*callee
                        };
                        let alt_m3_callee_opt: Option<M3FuncCert<'_>> = match m3_callee {
                            Some(mc) => Some(M3FuncCert {
                                exit_pub_ranges: mc.alt_exit_pub_ranges,
                                alt_exit_pub_ranges: &[],
                                alt_exit_untouched_regions: 0u64,
                                ..*mc
                            }),
                            None => None,
                        };
                        assert(alt_callee.func_nodes@ == callee.func_nodes@);
                        assert(alt_callee.regions@ == callee.regions@);
                        assert(s1_cal_in.mem == s1_m.mem && s2_cal_in.mem == s2_m.mem);
                        assert(spec_untouched_mem_holds(
                            alt_callee.func_nodes@, alt_callee.regions@, spec_eff_m3_func_alt_exit_untouched(spec_m3_func_opt_of_ref(m3_callee)),
                            exit_cal_env, s1_m, s1_cal_ret,
                        ));
                        assert(spec_untouched_mem_holds(
                            alt_callee.func_nodes@, alt_callee.regions@, spec_eff_m3_func_alt_exit_untouched(spec_m3_func_opt_of_ref(m3_callee)),
                            exit_cal_env, s2_m, s2_cal_ret,
                        ));
                        assert(spec_eff_m3_func_exit_rel_k(alt_callee, alt_m3_callee_opt, false, exit_cal_env)
                            == spec_eff_m3_func_exit_rel_k(*callee, spec_m3_func_opt_of_ref(m3_callee), true, exit_cal_env));
                        assert(spec_m3_term_call_entry_ok(
                            alt_callee, alt_m3_callee_opt, rdata_base, rdata@, env_pp.pub_mem,
                            s1_m, s2_m, env_cal_base, env_cal, fallthrough,
                        ));
                        assert(spec_func_region_invs_hold(alt_callee, exit_cal_env, s1_cal_ret));
                        assert(spec_func_region_invs_hold(alt_callee, exit_cal_env, s2_cal_ret));
                    }
                }
            };
            let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
            assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
            lemma_regions_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, rdata_base, rdata@, env_pp, env,
            );
            assert forall|a: u64|
                #[trigger] spec_addr_in_region_mask(block.nodes@, func.regions@, post_push_untouched, env, a)
            implies s1_m.mem[a] == s1_pre.mem[a] && s2_m.mem[a] == s2_pre.mem[a] by {
                let r = choose|r: int|
                    0 <= r < func.regions@.len()
                    && spec_mask_has_region(post_push_untouched, r)
                    && spec_region_contains(
                        spec_region_base(block.nodes@, func.regions@[r], env),
                        spec_region_len(block.nodes@, func.regions@[r], env),
                        a,
                    );
                lemma_clear_region_bit_spec(cur_untouched, cc.push_mem.region_idx as int, r);
                assert(r != (cc.push_mem.region_idx as int));
                assert(func.regions@[r].kind == RegionKind::BufferRw);
                assert(spec_region_contains(
                    spec_region_base(block.nodes@, func.regions@[r], env_pp),
                    spec_region_len(block.nodes@, func.regions@[r], env_pp),
                    a,
                ));
                let _ = s1_pre.mem[a];
                let _ = func.regions@[r];
            };
            assert(spec_untouched_mem_holds(block.nodes@, func.regions@, post_push_untouched, env, s1_pre, s1_m));
            assert(spec_untouched_mem_holds(block.nodes@, func.regions@, post_push_untouched, env, s2_pre, s2_m));
            assert(spec_m3_call_witness_valid(
                *func, spec_m3_func_opt_of_ref(m3_func), *callee, spec_m3_func_opt_of_ref(m3_callee), rdata_base, rdata@, env, param_env1, param_env2, post_push_untouched, s1_m, s2_m, env_cal,
            ));
        };
    }
    true
}

} // verus!
