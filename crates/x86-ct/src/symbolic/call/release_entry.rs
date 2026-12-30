//! M3 `Call` stack push and callee-entry region/range binding checks.

use super::bind::*;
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
// 1. M3 Call Push (`lemma_m3_call_push_step_ok` & `step_m3_term_call_push_exec`)
// ============================================================================

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn lemma_region_invs_hold_same_sym_call(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env1: PubEnv,
    env2: PubEnv,
    s: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_region_invs_basic_wf(region_invs, regions, nodes),
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
        spec_region_invs_hold(nodes, regions, region_invs, env1, s),
    ensures
        spec_region_invs_hold(nodes, regions, region_invs, env2, s),
{
    assert forall|i: int| 0 <= i < region_invs.len() implies
        #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env2, s)
    by {
        let inv = region_invs[i];
        assert(spec_region_inv_basic_wf(region_invs[i], regions, nodes));
        let reg = regions[inv.region_idx as int];
        assert(spec_region_wf(reg, nodes.len() as int));
        lemma_eval_node_same_sym(nodes, reg.base_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, reg.len_node as nat, env1, env2);
        if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
            let treg = regions[target_region as int];
            assert(spec_region_wf(treg, nodes.len() as int));
            lemma_eval_node_same_sym(nodes, treg.base_node as nat, env1, env2);
            lemma_eval_node_same_sym(nodes, treg.len_node as nat, env1, env2);
        }
        assert(spec_single_region_inv_holds(nodes, regions, inv, env1, s));
        let rbase = spec_region_base(nodes, reg, env2);
        let rlen = spec_region_len(nodes, reg, env2);
        assert forall|off: int| #[trigger] spec_inv_slot_active(inv, rlen, off) implies
            spec_inv_value_ok(
                nodes, regions, inv, env2,
                spec_post_mem_word_concrete(s.mem, (rbase + off) as u64, inv.spec_width()),
            )
        by {
            assert(spec_inv_slot_active(inv, spec_region_len(nodes, reg, env1), off));
        };
    };
}

/// Shows that `spec_step_inst_ct` for `X86Inst::Call` succeeds on `rel_w_pre` whenever it
/// succeeds on `rel_base`, and exposes the exact post-step state and written stack range.
#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
proof fn lemma_m3_call_push_step_ok(
    inst: X86Inst,
    inst_len: u64,
    target: u64,
    fallthrough: u64,
    new_rsp: u64,
    rel_base: SpecRelState,
    rel_w_pre: SpecRelState,
)
    requires
        inst == (X86Inst::Call { target }),
        fallthrough == rel_base.rip.wrapping_add(inst_len),
        spec_word_to_public(spec_read_reg_rel(rel_base.regs, 4u8, Width::W64, true), Width::W64)
            == Some(new_rsp.wrapping_add(8u64)),
        spec_write_mem_rel(rel_base, new_rsp, Width::W64, spec_word_from_public(fallthrough)).is_some(),
        rel_w_pre.regs == rel_base.regs,
        rel_w_pre.flags == rel_base.flags,
        rel_w_pre.if_flag == rel_base.if_flag,
        rel_w_pre.rip == rel_base.rip,
        rel_w_pre.mem_readable == rel_base.mem_readable,
        rel_w_pre.mem_writable == rel_base.mem_writable,
        rel_w_pre.mem_sink == rel_base.mem_sink,
        rel_w_pre.mem_dma == rel_base.mem_dma,
        rel_w_pre.irq_handler_rip == rel_base.irq_handler_rip,
    ensures
        spec_step_inst_ct(inst, inst_len, rel_base).is_some(),
        spec_step_inst_ct(inst, inst_len, rel_w_pre).is_some(),
        spec_step_obs_raw_ct(inst, inst_len, rel_base).mem_write == Some((new_rsp, spec_width_u8(Width::W64))),
        spec_step_obs_ct(inst, inst_len, rel_w_pre).mem_write == Some((new_rsp, spec_width_u8(Width::W64))),
        ({
            let sb = spec_step_inst_ct(inst, inst_len, rel_base).unwrap();
            let sw = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
            sb.regs == spec_write_reg_rel(rel_base.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp))
                && sb.mem == spec_write_mem_rel(rel_base, new_rsp, Width::W64, spec_word_from_public(fallthrough)).unwrap()
                && sb.flags == rel_base.flags
                && sb.if_flag == rel_base.if_flag
                && sb.rip == target
                && sb.mem_readable == rel_base.mem_readable
                && sb.mem_writable == rel_base.mem_writable
                && sb.mem_sink == rel_base.mem_sink
                && sb.mem_dma == rel_base.mem_dma
                && sb.irq_handler_rip == rel_base.irq_handler_rip
                && (new_rsp as int) + 8 <= (u64::MAX as int) + 1
                && (forall|a: u64| #![trigger sb.mem[a]] #![trigger sw.mem[a]]
                    if (new_rsp as int) <= (a as int) && (a as int) < (new_rsp as int) + 8 {
                        sb.mem[a] == SecByte::Public(spec_extract_byte(fallthrough, (a as int) - (new_rsp as int)))
                            && sw.mem[a] == sb.mem[a]
                    } else {
                        sb.mem[a] == rel_base.mem[a]
                            && sw.mem[a] == rel_w_pre.mem[a]
                    })
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_stack_branch_ct);
    reveal(spec_step_obs_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_stack_branch_obs_ct);
    reveal(spec_write_mem_rel);
    let rsp = new_rsp.wrapping_add(8u64);
    assert(rsp.wrapping_sub(8u64) == new_rsp) by (bit_vector)
        requires rsp == new_rsp.wrapping_add(8u64);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
proof fn lemma_m3_call_push_rel_pp_w_matches(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    orig_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    post_push_core: SymCoreState,
    post_push_ovs: Seq<TrackedMemByte>,
    env: PubEnv,
    env_pp: PubEnv,
    rel_pre_b: SpecRelState,
    rel_pre_w: SpecRelState,
    rel_step_b: SpecRelState,
    rel_step_w: SpecRelState,
    new_rsp: u64,
    inst: X86Inst,
    inst_len: u64,
    target: u64,
    fallthrough: u64,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
)
    requires
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_regions_wf(regions, nodes.len() as int),
        spec_overrides_wf(pre_ovs, regions.len() as int, nodes.len() as int),
        spec_pub_ranges_wf(prs, regions, nodes.len() as int),
        spec_no_param_ov_on_pub_ranges(pre_ovs, prs),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        env_pp.vars == env.vars,
        env_pp.pub_mem == env.pub_mem,
        env_pp == spec_sync_rw_pub_mem(env, rel_step_b.mem),
        inst == (X86Inst::Call { target }),
        fallthrough == rel_pre_b.rip.wrapping_add(inst_len),
        rel_pre_b == spec_instantiate_rel(
            nodes, regions, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env,
        ),
        rel_pre_w == spec_with_pub_ranges(nodes, regions, prs, env, rel_pre_b),
        spec_word_to_public(spec_read_reg_rel(rel_pre_b.regs, 4u8, Width::W64, true), Width::W64)
            == Some(new_rsp.wrapping_add(8u64)),
        spec_write_mem_rel(rel_pre_b, new_rsp, Width::W64, spec_word_from_public(fallthrough)).is_some(),
        rel_step_b == spec_step_inst_ct(inst, inst_len, rel_pre_b).unwrap(),
        rel_step_w == spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap(),
        rel_matches(rel_step_w, param_env1, s1_m),
        rel_matches(rel_step_w, param_env2, s2_m),
        rel_matches(rel_step_b, param_env1, s1_m),
        rel_matches(rel_step_b, param_env2, s2_m),
        ({
            let rel_pp_b = spec_instantiate_rel(
                nodes, regions, post_push_core.regs@, post_push_core.flags, post_push_core.rip, post_push_ovs, env_pp,
            );
            rel_subsumes(rel_pp_b, rel_step_b)
                && rel_matches(rel_pp_b, param_env1, s1_m)
                && rel_matches(rel_pp_b, param_env2, s2_m)
        }),
    ensures
        rel_matches(
            spec_with_pub_ranges(
                nodes, regions, prs, env_pp,
                spec_instantiate_rel(
                    nodes, regions, post_push_core.regs@, post_push_core.flags, post_push_core.rip, post_push_ovs, env_pp,
                ),
            ),
            param_env1,
            s1_m,
        ),
        rel_matches(
            spec_with_pub_ranges(
                nodes, regions, prs, env_pp,
                spec_instantiate_rel(
                    nodes, regions, post_push_core.regs@, post_push_core.flags, post_push_core.rip, post_push_ovs, env_pp,
                ),
            ),
            param_env2,
            s2_m,
        ),
{
    lemma_m3_call_push_step_ok(inst, inst_len, target, fallthrough, new_rsp, rel_pre_b, rel_pre_w);
    let rel_pp_b = spec_instantiate_rel(
        nodes, regions, post_push_core.regs@, post_push_core.flags, post_push_core.rip, post_push_ovs, env_pp,
    );
    let rel_pp_w = spec_with_pub_ranges(nodes, regions, prs, env_pp, rel_pp_b);
    assert forall|a: u64| #[trigger] rel_pp_w.mem_readable[a] implies (
        sec_byte_matches(rel_pp_w.mem[a], param_env1, s1_m.mem[a])
        && sec_byte_matches(rel_pp_w.mem[a], param_env2, s2_m.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        assert(rel_pp_b.mem_readable[a]);
        assert(rel_step_b.mem_readable[a]);
        assert(rel_pre_b.mem_readable[a]);
        assert(rel_pre_w.mem_readable[a]);
        assert(rel_step_w.mem_readable[a]);
        if prs.len() > 0
            && rel_pp_b.mem[a] == SecByte::Secret
            && spec_addr_in_pub_ranges(nodes, regions, prs, env_pp, a)
        {
            lemma_addr_in_pub_ranges_same_sym(nodes, regions, prs, env_pp, env, a);
            reveal(spec_addr_in_pub_ranges);
            let pj = choose|pj: int|
                0 <= pj < prs.len()
                && spec_addr_in_pub_range(nodes, regions, #[trigger] prs[pj], env, a);
            assert(spec_pub_range_wf(prs[pj], regions, nodes.len() as int));
            let pr_reg = prs[pj].region_idx as int;
            lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, pre_ovs, env, pr_reg, a, 0);
            let pb = spec_region_base(nodes, regions[pr_reg], env);
            let off = (a as int) - (pb as int);
            if let Some(ab) = spec_lookup_override_opt(pre_ovs, pr_reg as u8, off) {
                lemma_lookup_override_some_in_seq(pre_ovs, pr_reg as u8, off, ab);
                let oi = choose|oi: int|
                    0 <= oi < pre_ovs.len()
                    && (#[trigger] pre_ovs[oi]).region_idx == (pr_reg as u8)
                    && (pre_ovs[oi].off as int) == off
                    && pre_ovs[oi].val == ab;
                assert(pre_ovs[oi].region_idx == prs[pj].region_idx);
                assert(match ab { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true });
            }
            match rel_step_b.mem[a] {
                SecByte::Public(v) => {
                    assert(rel_step_w.mem[a] == SecByte::Public(v));
                    assert(env_pp.rw_pub_mem[a] == v);
                    assert(rel_pp_w.mem[a] == SecByte::Public(v));
                }
                SecByte::Secret => {
                    assert(!((new_rsp as int) <= (a as int) && (a as int) < (new_rsp as int) + 8));
                    assert(rel_pre_b.mem[a] == SecByte::Secret);
                    assert(rel_pre_w.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
                    assert(rel_step_w.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
                    assert(env_pp.rw_pub_mem[a] == env.rw_pub_mem[a]);
                    assert(rel_pp_w.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
                }
                SecByte::Param(_) | SecByte::CallerXmm(_) => {
                    assert(!((new_rsp as int) <= (a as int) && (a as int) < (new_rsp as int) + 8));
                    assert(rel_pre_b.mem[a] == rel_step_b.mem[a]);
                    assert(false);
                }
            }
        } else {
            assert(rel_pp_w.mem[a] == rel_pp_b.mem[a]);
            assert(sec_byte_matches(rel_pp_b.mem[a], param_env1, s1_m.mem[a]));
            assert(sec_byte_matches(rel_pp_b.mem[a], param_env2, s2_m.mem[a]));
        }
    };
    assert(rel_matches(rel_pp_w, param_env1, s1_m));
    assert(rel_matches(rel_pp_w, param_env2, s2_m));
}

#[verifier::opaque]
pub(crate) open spec fn trig_m3_call_push(
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext: ExtStepInput,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
) -> bool {
    true
}

/// Verifies the stack-push transition of `X86Inst::Call` under active M3 `PubMemRange`s,
/// preserving non-`Secret` bytes in `env_pp = spec_sync_rw_pub_mem(env, rel_step_base.mem)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(130)]
pub(crate) fn step_m3_term_call_push_exec(
    func: &FuncCert<'_>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    inst: X86Inst,
    inst_len: u64,
    target: u64,
    fallthrough: u64,
    cc: &CallCert<'_>,
) -> (ok: bool)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        spec_block_header_wf(*func, *block),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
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
        inst == (X86Inst::Call { target }),
        fallthrough == old(core).rip.wrapping_add(inst_len),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && final(core).rip == target
            && spec_abs_regs_wf(final(core).regs@, block.nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, block.nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int)
            && spec_overrides_default_compat(func.regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_no_param_ov_on_pub_ranges(old(overrides)@.subrange(0, *old(ov_len) as int), pub_ranges@.subrange(0, pr_len as int))
            && spec_no_param_ov_on_pub_ranges(final(overrides)@.subrange(0, *final(ov_len) as int), pub_ranges@.subrange(0, pr_len as int))
            && (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    block.nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                    spec_instantiate_rel(
                        block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(*func, *block, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_pre_b = spec_instantiate_rel(
                        block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    let rel_pre_w = spec_with_pub_ranges(
                        block.nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_pre_b,
                    );
                    spec_step_inst_ct(inst, inst_len, rel_pre_b).is_some()
                        && spec_step_inst_ct(inst, inst_len, rel_pre_w).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_m: SpecConcreteState, s2_m: SpecConcreteState|
                #[trigger] trig_m3_call_push(env, param_env1, param_env2, ext, s1_pre, s2_pre, s1_m, s2_m)
                    && env.vars.len() == (block.num_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(*func, *block, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_pre_b = spec_instantiate_rel(
                            block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_pre_w = spec_with_pub_ranges(
                            block.nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_pre_b,
                        );
                        let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
                        rel_matches(rel_pre_w, param_env1, s1_pre)
                            && rel_matches(rel_pre_w, param_env2, s2_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                            && rel_matches(rel_step_w, param_env1, s1_m)
                            && rel_matches(rel_step_w, param_env2, s2_m)
                    })
                ==> ({
                    let prs = pub_ranges@.subrange(0, pr_len as int);
                    let rel_pre_b = spec_instantiate_rel(
                        block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    let rel_pre_w = spec_with_pub_ranges(
                        block.nodes@, func.regions@, prs, env, rel_pre_b,
                    );
                    let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
                    let env_pp = spec_sync_rw_pub_mem(env, rel_step_w.mem);
                    let rel_pp_b = spec_instantiate_rel(
                        block.nodes@, func.regions@, final(core).regs@, final(core).flags, final(core).rip,
                        final(overrides)@.subrange(0, *final(ov_len) as int), env_pp,
                    );
                    let rel_pp_w = spec_with_pub_ranges(
                        block.nodes@, func.regions@, prs, env_pp, rel_pp_b,
                    );
                    env_pp.vars == env.vars
                        && env_pp.pub_mem == env.pub_mem
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_pp)
                        && spec_all_constraints_hold(block.nodes@, block.assumptions@, env_pp)
                        && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_pp)
                        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env_pp)
                        && rel_matches(rel_pp_b, param_env1, s1_m)
                        && rel_matches(rel_pp_b, param_env2, s2_m)
                        && rel_matches(rel_pp_w, param_env1, s1_m)
                        && rel_matches(rel_pp_w, param_env2, s2_m)
                        && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_pp, s1_m)
                        && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_pp, s2_m)
                        && (forall|r: int, a: u64|
                            #![trigger func.regions@[r], s1_pre.mem[a]]
                            0 <= r < func.regions@.len()
                                && func.regions@[r].kind == RegionKind::BufferRw
                                && r != (cc.push_mem.region_idx as int)
                                && spec_region_contains(
                                    spec_region_base(block.nodes@, func.regions@[r], env_pp),
                                    spec_region_len(block.nodes@, func.regions@[r], env_pp),
                                    a,
                                )
                            ==> s1_m.mem[a] == s1_pre.mem[a] && s2_m.mem[a] == s2_pre.mem[a])
                }))
        ),
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let ghost orig_core = *core;

    if !check_no_param_ov_on_pub_range_slice_exec(overrides, *ov_len, &pub_ranges[0..pr_len]) {
        return false;
    }
    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@,
            func.regions@,
            func.func_nodes@.subrange(0, func.entry_func_node_len as int),
            func.precond_steps@,
            nodes@,
        );
    }

    let aw_rsp = read_reg_abs_exec(&core.regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, cc.rsp_hint) {
        return false;
    }
    if !check_node_is_offset64(
        nodes,
        num_vars,
        steps,
        cc.rsp_hint.node,
        0u64.wrapping_sub(8u64),
        cc.new_rsp_raw_node,
        cc.new_rsp_node,
        cc.new_rsp_eq_step,
    ) {
        return false;
    }
    if (cc.push_mem.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(steps, cc.push_mem.addr_eq_step, cc.new_rsp_node, cc.push_mem.addr_node)
        || cc.push_mem.const_off.is_none()
    {
        return false;
    }
    if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, steps, Width::W64, &cc.push_mem) {
        return false;
    }
    let aw_ret = word_from_const_u64(fallthrough);
    if !write_mem_abs_exec(nodes, num_vars, func.regions, func.region_invs, steps, rdata_base, rdata, overrides, ov_len, Width::W64, aw_ret, &cc.push_mem) {
        return false;
    }
    if !check_no_param_ov_on_pub_range_slice_exec(overrides, *ov_len, &pub_ranges[0..pr_len]) {
        return false;
    }
    let aw_new_rsp = word_from_node_abs(cc.new_rsp_node, nodes.len());
    write_reg_abs_exec(&mut core.regs, 4, Width::W64, true, aw_new_rsp, Ghost(nodes@.len() as int));
    core.rip = target;

    let post_push_core = *core;
    let ghost pre_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
    let ghost post_push_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost prs = pub_ranges@.subrange(0, pr_len as int);
    let ghost entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);

    proof {
        let slice_ghost = Ghost(pub_ranges@);
        assert(prs =~= slice_ghost@.subrange(0, pr_len as int));
        assert forall|i: int| 0 <= i < entry_fn.len() implies #[trigger] func.func_nodes@[i] == entry_fn[i] by {};
        assert forall|i: int| 0 <= i < entry_fn.len() implies #[trigger] nodes@[i] == entry_fn[i] by {};

        assert forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, prs, env,
                spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env),
            )]
            env.vars.len() == (block.num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies ({
                let rel_pre_b = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
                let rel_pre_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_pre_b);
                spec_step_inst_ct(inst, inst_len, rel_pre_b).is_some()
                    && spec_step_inst_ct(inst, inst_len, rel_pre_w).is_some()
            })
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            let rel_pre_b = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
            let rel_pre_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_pre_b);
            let _ = spec_instantiate_word(nodes@, aw_rsp, env);
            let vrsp = spec_eval_node(nodes@, cc.rsp_hint.node as nat, env);
            let new_rsp = spec_eval_node(nodes@, cc.new_rsp_node as nat, env);
            assert(new_rsp == vrsp.wrapping_add(0u64.wrapping_sub(8u64)));
            assert(vrsp.wrapping_add(0u64.wrapping_sub(8u64)) == vrsp.wrapping_sub(8u64)) by (bit_vector);
            assert(new_rsp.wrapping_add(8u64) == vrsp) by (bit_vector)
                requires new_rsp == vrsp.wrapping_sub(8u64);
            if cc.new_rsp_node != cc.push_mem.addr_node {
                assert(spec_eval_constraint(nodes@, steps@[cc.push_mem.addr_eq_step.unwrap() as int].out, env));
            }
            let sw_ft = spec_word_from_public(fallthrough);
            assert(spec_instantiate_word(nodes@, aw_ret, env) == sw_ft);
            assert forall|k: int| 0 <= k < 8 implies #[trigger] sec_byte_subsumes(sw_ft.bytes[k], sw_ft.bytes[k]) by {};
            assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_ret, env), sw_ft, Width::W64));
            assert(spec_write_mem_rel(rel_pre_b, new_rsp, Width::W64, sw_ft).is_some());
            lemma_m3_call_push_step_ok(inst, inst_len, target, fallthrough, new_rsp, rel_pre_b, rel_pre_w);
        };

        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState|
            #[trigger] trig_m3_call_push(env, param_env1, param_env2, ext, s1_pre, s2_pre, s1_m, s2_m)
                && env.vars.len() == (block.num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_pre_b = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
                    let rel_pre_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_pre_b);
                    let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
                    rel_matches(rel_pre_w, param_env1, s1_pre)
                        && rel_matches(rel_pre_w, param_env2, s2_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                        && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                            == Some((s1_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                        && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                            == Some((s2_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                        && rel_matches(rel_step_w, param_env1, s1_m)
                        && rel_matches(rel_step_w, param_env2, s2_m)
                })
            implies ({
                let rel_pre_b = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
                let rel_pre_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_pre_b);
                let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
                let env_pp = spec_sync_rw_pub_mem(env, rel_step_w.mem);
                let rel_pp_b = spec_instantiate_rel(nodes@, func.regions@, post_push_core.regs@, post_push_core.flags, post_push_core.rip, post_push_ovs, env_pp);
                let rel_pp_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env_pp, rel_pp_b);
                env_pp.vars == env.vars
                    && env_pp.pub_mem == env.pub_mem
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_pp)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env_pp)
                    && spec_steps_hold_prefix(nodes@, block.steps@, block.steps@.len() as int, env_pp)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env_pp)
                    && rel_matches(rel_pp_b, param_env1, s1_m)
                    && rel_matches(rel_pp_b, param_env2, s2_m)
                    && rel_matches(rel_pp_w, param_env1, s1_m)
                    && rel_matches(rel_pp_w, param_env2, s2_m)
                    && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env_pp, s1_m)
                    && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env_pp, s2_m)
            })
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            let rel_pre_b = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
            let rel_pre_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_pre_b);
            let _ = spec_instantiate_word(nodes@, aw_rsp, env);
            let vrsp = spec_eval_node(nodes@, cc.rsp_hint.node as nat, env);
            let new_rsp = spec_eval_node(nodes@, cc.new_rsp_node as nat, env);
            assert(new_rsp == vrsp.wrapping_add(0u64.wrapping_sub(8u64)));
            assert(vrsp.wrapping_add(0u64.wrapping_sub(8u64)) == vrsp.wrapping_sub(8u64)) by (bit_vector);
            assert(new_rsp.wrapping_add(8u64) == vrsp) by (bit_vector)
                requires new_rsp == vrsp.wrapping_sub(8u64);
            if cc.new_rsp_node != cc.push_mem.addr_node {
                assert(spec_eval_constraint(nodes@, steps@[cc.push_mem.addr_eq_step.unwrap() as int].out, env));
            }
            let ea = spec_eval_node(nodes@, cc.push_mem.addr_node as nat, env);
            assert(ea == new_rsp);
            assert(spec_mem_access_valid(nodes@, func.regions@, Width::W64, cc.push_mem, env));
            let sw_ft = spec_word_from_public(fallthrough);
            assert(spec_instantiate_word(nodes@, aw_ret, env) == sw_ft);
            assert forall|k: int| 0 <= k < 8 implies #[trigger] sec_byte_subsumes(sw_ft.bytes[k], sw_ft.bytes[k]) by {};
            assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_ret, env), sw_ft, Width::W64));
            assert(spec_write_mem_rel(rel_pre_b, new_rsp, Width::W64, sw_ft).is_some());
            lemma_m3_call_push_step_ok(inst, inst_len, target, fallthrough, new_rsp, rel_pre_b, rel_pre_w);

            let rel_step_b = spec_step_inst_ct(inst, inst_len, rel_pre_b).unwrap();
            let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
            lemma_with_pub_ranges_subsumes_base(nodes@, func.regions@, prs, env, rel_pre_b);
            lemma_rel_subsumes_matches(rel_pre_b, rel_pre_w, param_env1, s1_pre);
            lemma_rel_subsumes_matches(rel_pre_b, rel_pre_w, param_env2, s2_pre);
            lemma_step_ext_single_refinement(inst, inst_len, ext, rel_pre_b, rel_step_b, param_env1, s1_pre);
            lemma_step_ext_single_refinement(inst, inst_len, ext, rel_pre_b, rel_step_b, param_env2, s2_pre);
            assert(rel_matches(rel_step_b, param_env1, s1_m));
            assert(rel_matches(rel_step_b, param_env2, s2_m));

            let env_post_m1 = spec_sync_rw_pub_mem(env, rel_step_b.mem);
            let env_pp_b = spec_sync_rw_pub_mem(env, rel_step_b.mem);
            let env_pp = spec_sync_rw_pub_mem(env, rel_step_w.mem);
            assert forall|a: u64| spec_all_u64_set().contains(a) implies
                #[trigger] env_pp.rw_pub_mem[a] == env_pp_b.rw_pub_mem[a]
            by {
                lemma_all_u64_contains(a);
                if !((new_rsp as int) <= (a as int) && (a as int) < (new_rsp as int) + 8) {
                    if let SecByte::Public(v) = rel_pre_w.mem[a] {
                        if let SecByte::Public(v2) = rel_pre_b.mem[a] {
                            assert(v == v2);
                        } else {
                            assert(rel_pre_b.mem[a] == SecByte::Secret);
                            assert(v == env.rw_pub_mem[a]);
                        }
                    }
                }
            };
            assert(env_pp.rw_pub_mem =~= env_pp_b.rw_pub_mem);
            assert(env_pp == env_pp_b);

            let _ = spec_instantiate_word(nodes@, aw_new_rsp, env);
            let inst_regs_pp = spec_instantiate_regs(nodes@, post_push_core.regs@, env);
            assert(inst_regs_pp =~= spec_write_reg_rel(rel_pre_b.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp)));
            lemma_write_reg_rel_subsumes(
                rel_pre_b.regs, rel_pre_b.regs, 4u8, Width::W64, true,
                spec_word_from_public(new_rsp), spec_word_from_public(new_rsp),
            );
            lemma_instantiate_rel_sync_core_and_perms(
                nodes@, func.regions@,
                post_push_core.regs@, post_push_core.flags, post_push_core.rip,
                orig_core.regs@, orig_core.flags, orig_core.rip,
                pre_ovs, post_push_ovs, env, rel_step_b.mem,
            );
            let rel_pp_m1 = spec_instantiate_rel(
                nodes@, func.regions@, post_push_core.regs@, post_push_core.flags, post_push_core.rip, post_push_ovs, env_post_m1,
            );
            assert(rel_pp_m1.regs =~= rel_step_b.regs);
            assert(rel_subsumes(rel_pp_m1, rel_step_b));
            let rel_pp_b = spec_instantiate_rel(
                nodes@, func.regions@, post_push_core.regs@, post_push_core.flags, post_push_core.rip, post_push_ovs, env_pp,
            );
            assert(env_pp == env_post_m1);
            assert(rel_pp_b == rel_pp_m1);
            lemma_rel_subsumes_matches(rel_pp_b, rel_step_b, param_env1, s1_m);
            lemma_rel_subsumes_matches(rel_pp_b, rel_step_b, param_env2, s2_m);

            lemma_m3_call_push_rel_pp_w_matches(
                nodes@, func.regions@, rdata_base, rdata@, orig_core, pre_ovs, prs,
                post_push_core, post_push_ovs, env, env_pp,
                rel_pre_b, rel_pre_w, rel_step_b, rel_step_w,
                new_rsp, inst, inst_len, target, fallthrough, param_env1, param_env2, s1_m, s2_m,
            );

            lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), env_pp, env);
            lemma_constraints_and_steps_same_sym(nodes@, block.assumptions@, steps@, env_pp, env);
            lemma_regions_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, nodes@, func.regions@, rdata_base, rdata@, env_pp, env,
            );
            assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env_post_m1, s1_m)) by {
                lemma_mem_write_preserves_invs(
                    nodes@, func.regions@, func.region_invs@, env, env_post_m1,
                    rel_pre_b, rel_step_b, inst, inst_len, new_rsp, Width::W64,
                );
            };
            assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env_post_m1, s2_m)) by {
                lemma_mem_write_preserves_invs(
                    nodes@, func.regions@, func.region_invs@, env, env_post_m1,
                    rel_pre_b, rel_step_b, inst, inst_len, new_rsp, Width::W64,
                );
            };
            lemma_region_invs_hold_same_sym_call(nodes@, func.regions@, func.region_invs@, env_post_m1, env_pp, s1_m);
            lemma_region_invs_hold_same_sym_call(nodes@, func.regions@, func.region_invs@, env_post_m1, env_pp, s2_m);
        };

        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState,
                r: int, a: u64|
            #![trigger trig_m3_call_push(env, param_env1, param_env2, ext, s1_pre, s2_pre, s1_m, s2_m), func.regions@[r], s1_pre.mem[a]]
            trig_m3_call_push(env, param_env1, param_env2, ext, s1_pre, s2_pre, s1_m, s2_m)
                && env.vars.len() == (block.num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_pre_b = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
                    let rel_pre_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_pre_b);
                    let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
                    let env_pp = spec_sync_rw_pub_mem(env, rel_step_w.mem);
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                        == Some((s1_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                        && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                            == Some((s2_m, spec_step_obs_ct(inst, inst_len, rel_pre_w)))
                        && 0 <= r < func.regions@.len()
                        && func.regions@[r].kind == RegionKind::BufferRw
                        && r != (cc.push_mem.region_idx as int)
                        && spec_region_contains(
                            spec_region_base(nodes@, func.regions@[r], env_pp),
                            spec_region_len(nodes@, func.regions@[r], env_pp),
                            a,
                        )
                })
            implies s1_m.mem[a] == s1_pre.mem[a] && s2_m.mem[a] == s2_pre.mem[a]
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            let rel_pre_b = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
            let rel_pre_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_pre_b);
            let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre_w).unwrap();
            let env_pp = spec_sync_rw_pub_mem(env, rel_step_w.mem);
            let _ = spec_instantiate_word(nodes@, aw_rsp, env);
            let vrsp = spec_eval_node(nodes@, cc.rsp_hint.node as nat, env);
            let new_rsp = spec_eval_node(nodes@, cc.new_rsp_node as nat, env);
            assert(new_rsp == vrsp.wrapping_add(0u64.wrapping_sub(8u64)));
            assert(vrsp.wrapping_add(0u64.wrapping_sub(8u64)) == vrsp.wrapping_sub(8u64)) by (bit_vector);
            assert(new_rsp.wrapping_add(8u64) == vrsp) by (bit_vector)
                requires new_rsp == vrsp.wrapping_sub(8u64);
            if cc.new_rsp_node != cc.push_mem.addr_node {
                assert(spec_eval_constraint(nodes@, steps@[cc.push_mem.addr_eq_step.unwrap() as int].out, env));
            }
            let ea = spec_eval_node(nodes@, cc.push_mem.addr_node as nat, env);
            assert(ea == new_rsp);
            assert(spec_mem_access_valid(nodes@, func.regions@, Width::W64, cc.push_mem, env));
            let sw_ft = spec_word_from_public(fallthrough);
            assert(spec_instantiate_word(nodes@, aw_ret, env) == sw_ft);
            assert forall|k: int| 0 <= k < 8 implies #[trigger] sec_byte_subsumes(sw_ft.bytes[k], sw_ft.bytes[k]) by {};
            assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_ret, env), sw_ft, Width::W64));
            assert(spec_write_mem_rel(rel_pre_b, new_rsp, Width::W64, sw_ft).is_some());
            lemma_m3_call_push_step_ok(inst, inst_len, target, fallthrough, new_rsp, rel_pre_b, rel_pre_w);
            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1_pre);
            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2_pre);
            let push_r = cc.push_mem.region_idx as int;
            assert(spec_region_wf(func.regions@[r], nodes@.len() as int));
            assert(spec_region_wf(func.regions@[push_r], nodes@.len() as int));
            lemma_eval_node_same_sym(nodes@, func.regions@[r].base_node as nat, env_pp, env);
            lemma_eval_node_same_sym(nodes@, func.regions@[r].len_node as nat, env_pp, env);
            assert(!spec_regions_may_overlap(func.regions@[r].kind, func.regions@[push_r].kind));
            assert(spec_ranges_disjoint(
                spec_region_base(nodes@, func.regions@[r], env),
                spec_region_len(nodes@, func.regions@[r], env) as nat,
                spec_region_base(nodes@, func.regions@[push_r], env),
                spec_region_len(nodes@, func.regions@[push_r], env) as nat,
            ));
            assert(spec_width_u8(Width::W64) == 8u8);
            let (sn1, o1) = eval_inst_ext_spec(inst, inst_len, ext, s1_pre).unwrap();
            let (sn2, o2) = eval_inst_ext_spec(inst, inst_len, ext, s2_pre).unwrap();
            assert(sn1 == s1_m);
            assert(sn2 == s2_m);
            assert(o1.mem_write == Some((new_rsp, 8u8)));
            assert(o2.mem_write == Some((new_rsp, 8u8)));
            if (new_rsp as int) <= (a as int) && (a as int) < (new_rsp as int) + 8 {
                let k = (a as int) - (new_rsp as int);
                let ak_chk = ((spec_eval_node(nodes@, cc.push_mem.addr_node as nat, env) + k) as u64);
                assert(ak_chk == a);
                assert(spec_region_contains(
                    spec_region_base(nodes@, func.regions@[push_r], env),
                    spec_region_len(nodes@, func.regions@[push_r], env),
                    ak_chk,
                ));
                assert(false);
            }
            assert(!((new_rsp as int) <= (a as int) && (a as int) < (new_rsp as int) + 8));
            assert(sn1.mem[a] == s1_pre.mem[a]);
            assert(sn2.mem[a] == s2_pre.mem[a]);
            assert(s1_m.mem[a] == s1_pre.mem[a] && s2_m.mem[a] == s2_pre.mem[a]);
        };
    }
    true
}

// ============================================================================
// 2. M3 Callee Entry (`spec_m3_callee_bind_default_ok`, Region & Range Binds)
// ============================================================================

/// M3 interprocedural `RegionDefault` compatibility, extending M1 with active caller `PubMemRange`s.
pub open spec fn spec_m3_callee_bind_default_ok(
    caller_nodes: Seq<SymNode>,
    caller_regions: Seq<MemRegionSpec>,
    caller_ovs: Seq<TrackedMemByte>,
    caller_prs: Seq<PubMemRange>,
    callee_nodes: Seq<SymNode>,
    callee_var_subst: Seq<u16>,
    c_reg: MemRegionSpec,
    bind: CalleeRegionBind,
    env: PubEnv,
    single_trace: bool,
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
                    || spec_addr_in_pub_ranges(
                        caller_nodes,
                        caller_regions,
                        caller_prs,
                        env,
                        ((hb as int) + h_off) as u64,
                    )
                    || match spec_lookup_override_opt(caller_ovs, bind.caller_region_idx, h_off) {
                        Some(ab) => spec_abs_byte_is_pub(ab),
                        None => false,
                    }))
        ))
        && (!single_trace && spec_region_is_writable(c_reg.kind) && spec_region_default_is_pub(h_reg.default_class, h_off)
            ==> spec_region_default_is_pub(c_reg.default_class, c_off))
    })
}

/// Checks that `overrides[0..ov_len]` contains no `Secret` or `Param` override on region `hr`.
fn check_region_overrides_all_pub_exec(
    overrides: &[TrackedMemByte],
    ov_len: usize,
    hr: u8,
) -> (ok: bool)
    requires
        ov_len <= overrides@.len(),
    ensures
        ok ==> forall|k: int|
            0 <= k < ov_len
                && (#[trigger] overrides@.subrange(0, ov_len as int)[k]).region_idx == hr
            ==> spec_abs_byte_is_pub(overrides@.subrange(0, ov_len as int)[k].val),
{
    let ghost ov_sub = overrides@.subrange(0, ov_len as int);
    let mut oi: usize = 0;
    while oi < ov_len
        invariant
            0 <= oi <= ov_len,
            ov_len <= overrides@.len(),
            ov_sub == overrides@.subrange(0, ov_len as int),
            forall|k: int|
                0 <= k < oi
                    && (#[trigger] ov_sub[k]).region_idx == hr
                ==> spec_abs_byte_is_pub(ov_sub[k].val),
        decreases ov_len - oi,
    {
        let ov = overrides[oi];
        if ov.region_idx == hr && !check_abs_byte_is_pub(ov.val) {
            return false;
        }
        oi += 1;
    }
    true
}

/// Checks `[eff_off, eff_off + len) ⊆ [spr.off, spr.off + spr.len)` where `eff_off = delta + eval(m_off)`
/// and `delta` is the bind sub-offset (`bind.const_sub_off` or `bind.sub_off_node`).
#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
fn check_m3_shifted_range_in_pub_range_exec(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_steps: &[VerifiedStep],
    bind: CalleeRegionBind,
    delta_only: bool,
    m_off: u16,
    m_len: u16,
    spr: PubMemRange,
    rb: M3CallRangeBind,
) -> (ok: bool)
    requires
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        (m_off as usize) < caller_nodes.len(),
        (m_len as usize) < caller_nodes.len(),
        (spr.off_node as usize) < caller_nodes.len(),
        (spr.len_node as usize) < caller_nodes.len(),
        delta_only ==> caller_nodes@[m_off as int] == SymNode::Const(0),
    ensures
        ok ==> forall|env: PubEnv|
            #![trigger spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)]
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
            ==> (match bind.const_sub_off {
                Some(c_off) => {
                    let eff_lo = (c_off as int) + (spec_eval_node(caller_nodes@, m_off as nat, env) as int);
                    let len_v = spec_eval_node(caller_nodes@, m_len as nat, env) as int;
                    (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int) <= eff_lo
                        && eff_lo + len_v <= (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int)
                            + (spec_eval_node(caller_nodes@, spr.len_node as nat, env) as int)
                }
                None => bind.sub_off_node.is_some()
                    && (bind.sub_off_node.unwrap() as usize) < caller_nodes.len()
                    && ({
                        let dn = bind.sub_off_node.unwrap();
                        let eff_lo = (spec_eval_node(caller_nodes@, dn as nat, env) as int)
                            + (spec_eval_node(caller_nodes@, m_off as nat, env) as int);
                        let len_v = spec_eval_node(caller_nodes@, m_len as nat, env) as int;
                        (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int) <= eff_lo
                            && eff_lo + len_v <= (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int)
                                + (spec_eval_node(caller_nodes@, spr.len_node as nat, env) as int)
                    }),
            }),
{
    match bind.const_sub_off {
        Some(c_off) => {
            if c_off == 0 && sym_node_eq(caller_nodes[spr.off_node as usize], SymNode::Const(0))
                && (delta_only || sym_node_eq(caller_nodes[m_off as usize], SymNode::Const(0)))
            {
                if check_nodes_ule_exec(caller_nodes, caller_steps, rb.hi_ule_step, m_len, spr.len_node) {
                    proof {
                        assert forall|env: PubEnv|
                            #![trigger spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)]
                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                            implies ({
                                let eff_lo = (c_off as int) + (spec_eval_node(caller_nodes@, m_off as nat, env) as int);
                                let len_v = spec_eval_node(caller_nodes@, m_len as nat, env) as int;
                                (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int) <= eff_lo
                                    && eff_lo + len_v <= (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int)
                                        + (spec_eval_node(caller_nodes@, spr.len_node as nat, env) as int)
                            })
                        by {
                            lemma_eval_const_node(caller_nodes@, spr.off_node as nat, 0u64, env);
                            lemma_eval_const_node(caller_nodes@, m_off as nat, 0u64, env);
                        };
                    }
                    return true;
                }
            }
            if let (SymNode::Const(mv), SymNode::Const(len_v), SymNode::Const(spo), SymNode::Const(spl)) = (
                caller_nodes[m_off as usize],
                caller_nodes[m_len as usize],
                caller_nodes[spr.off_node as usize],
                caller_nodes[spr.len_node as usize],
            ) {
                let c_u64 = c_off as u64;
                if c_u64 <= u64::MAX - mv {
                    let eff_c = c_u64 + mv;
                    if eff_c >= spo && eff_c <= u64::MAX - len_v && (eff_c - spo) + len_v <= spl {
                        proof {
                            assert forall|env: PubEnv|
                                #![trigger spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)]
                                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                                implies ({
                                    let eff_lo = (c_off as int) + (spec_eval_node(caller_nodes@, m_off as nat, env) as int);
                                    let lv = spec_eval_node(caller_nodes@, m_len as nat, env) as int;
                                    (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int) <= eff_lo
                                        && eff_lo + lv <= (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int)
                                            + (spec_eval_node(caller_nodes@, spr.len_node as nat, env) as int)
                                })
                            by {
                                lemma_eval_const_node(caller_nodes@, m_off as nat, mv, env);
                                lemma_eval_const_node(caller_nodes@, m_len as nat, len_v, env);
                                lemma_eval_const_node(caller_nodes@, spr.off_node as nat, spo, env);
                                lemma_eval_const_node(caller_nodes@, spr.len_node as nat, spl, env);
                            };
                        }
                        return true;
                    }
                }
            }

            let eff_off: u16 = if c_off == 0 {
                m_off
            } else {
                let Some(sn) = rb.shifted_off_node else { return false; };
                if (sn as usize) >= caller_nodes.len() {
                    return false;
                }
                if sym_node_eq(caller_nodes[m_off as usize], SymNode::Const(0)) {
                    if !sym_node_eq(caller_nodes[sn as usize], SymNode::Const(c_off as u64)) {
                        return false;
                    }
                    proof {
                        assert forall|env: PubEnv|
                            #![trigger spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)]
                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                            implies (spec_eval_node(caller_nodes@, sn as nat, env) as int)
                                == (c_off as int) + (spec_eval_node(caller_nodes@, m_off as nat, env) as int)
                        by {
                            lemma_eval_const_node(caller_nodes@, m_off as nat, 0u64, env);
                            lemma_eval_const_node(caller_nodes@, sn as nat, c_off as u64, env);
                        };
                    }
                } else {
                    let Some(nos) = rb.shifted_off_no_ovf_step else { return false; };
                    if (nos as usize) >= caller_steps.len() {
                        return false;
                    }
                    let (a, b) = match caller_nodes[sn as usize] {
                        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => (a, b),
                        _ => return false,
                    };
                    let cn = if a == m_off { b } else if b == m_off { a } else { return false; };
                    if (cn as usize) >= caller_nodes.len()
                        || !sym_node_eq(caller_nodes[cn as usize], SymNode::Const(c_off as u64))
                    {
                        return false;
                    }
                    let novf_ok = match caller_steps[nos as usize].out {
                        Constraint::NoOverflowAdd { a: na, b: nb } => (na == a && nb == b) || (na == b && nb == a),
                        _ => false,
                    };
                    if !novf_ok {
                        return false;
                    }
                    proof {
                        assert forall|env: PubEnv|
                            #![trigger spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)]
                            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                            implies (spec_eval_node(caller_nodes@, sn as nat, env) as int)
                                == (c_off as int) + (spec_eval_node(caller_nodes@, m_off as nat, env) as int)
                        by {
                            assert(spec_eval_constraint(caller_nodes@, caller_steps@[nos as int].out, env));
                            lemma_eval_const_node(caller_nodes@, cn as nat, c_off as u64, env);
                            lemma_eval_alu_val_node(
                                caller_nodes@, caller_num_vars as int, sn as nat,
                                AluOp::Add, Width::W64, a, b, false, env,
                            );
                            let va = spec_eval_node(caller_nodes@, a as nat, env);
                            let vb = spec_eval_node(caller_nodes@, b as nat, env);
                            lemma_alu_w64_val_props(va, vb);
                        };
                    }
                }
                sn
            };

            if !check_subrange_contained_exec(
                caller_nodes, caller_num_vars, caller_steps,
                eff_off, m_len, spr.off_node, spr.len_node,
                rb.lo_ule_step,
                rb.callee_end_node, rb.callee_end_no_ovf_step,
                rb.caller_end_node, rb.caller_end_no_ovf_step,
                rb.hi_ule_step,
            ) {
                return false;
            }
            proof {
                assert forall|env: PubEnv|
                    #![trigger spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)]
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    implies ({
                        let eff_lo = (c_off as int) + (spec_eval_node(caller_nodes@, m_off as nat, env) as int);
                        let len_v = spec_eval_node(caller_nodes@, m_len as nat, env) as int;
                        (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int) <= eff_lo
                            && eff_lo + len_v <= (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int)
                                + (spec_eval_node(caller_nodes@, spr.len_node as nat, env) as int)
                    })
                by {
                    if c_off == 0 {
                        assert(eff_off == m_off);
                    } else {
                        let _ = spec_eval_node(caller_nodes@, eff_off as nat, env);
                    }
                    let _ = spec_eval_node(caller_nodes@, spr.len_node as nat, env);
                };
            }
            true
        }
        None => {
            let Some(dn) = bind.sub_off_node else { return false; };
            if (dn as usize) >= caller_nodes.len() {
                return false;
            }
            let eff_off: u16 = if sym_node_eq(caller_nodes[m_off as usize], SymNode::Const(0)) {
                proof {
                    assert forall|env: PubEnv|
                        #![trigger spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)]
                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        implies (spec_eval_node(caller_nodes@, dn as nat, env) as int)
                            == (spec_eval_node(caller_nodes@, dn as nat, env) as int)
                                + (spec_eval_node(caller_nodes@, m_off as nat, env) as int)
                    by {
                        lemma_eval_const_node(caller_nodes@, m_off as nat, 0u64, env);
                    };
                }
                dn
            } else {
                let (Some(sn), Some(nos)) = (rb.shifted_off_node, rb.shifted_off_no_ovf_step) else {
                    return false;
                };
                if (sn as usize) >= caller_nodes.len() || (nos as usize) >= caller_steps.len() {
                    return false;
                }
                let add_ok = match caller_nodes[sn as usize] {
                    SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
                        (a == dn && b == m_off) || (a == m_off && b == dn),
                    _ => false,
                };
                let novf_ok = match caller_steps[nos as usize].out {
                    Constraint::NoOverflowAdd { a, b } =>
                        (a == dn && b == m_off) || (a == m_off && b == dn),
                    _ => false,
                };
                if !add_ok || !novf_ok {
                    return false;
                }
                proof {
                    assert forall|env: PubEnv|
                        #![trigger spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)]
                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        implies (spec_eval_node(caller_nodes@, sn as nat, env) as int)
                            == (spec_eval_node(caller_nodes@, dn as nat, env) as int)
                                + (spec_eval_node(caller_nodes@, m_off as nat, env) as int)
                    by {
                        assert(spec_eval_constraint(caller_nodes@, caller_steps@[nos as int].out, env));
                        match caller_nodes@[sn as int] {
                            SymNode::AluVal { a, b, .. } => {
                                lemma_eval_alu_val_node(
                                    caller_nodes@, caller_num_vars as int, sn as nat,
                                    AluOp::Add, Width::W64, a, b, false, env,
                                );
                                let va = spec_eval_node(caller_nodes@, a as nat, env);
                                let vb = spec_eval_node(caller_nodes@, b as nat, env);
                                lemma_alu_w64_val_props(va, vb);
                            }
                            _ => {}
                        }
                    };
                }
                sn
            };
            if !check_subrange_contained_exec(
                caller_nodes, caller_num_vars, caller_steps,
                eff_off, m_len, spr.off_node, spr.len_node,
                rb.lo_ule_step,
                rb.callee_end_node, rb.callee_end_no_ovf_step,
                rb.caller_end_node, rb.caller_end_no_ovf_step,
                rb.hi_ule_step,
            ) {
                return false;
            }
            proof {
                assert forall|env: PubEnv|
                    #![trigger spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)]
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    implies ({
                        let eff_lo = (spec_eval_node(caller_nodes@, dn as nat, env) as int)
                            + (spec_eval_node(caller_nodes@, m_off as nat, env) as int);
                        let len_v = spec_eval_node(caller_nodes@, m_len as nat, env) as int;
                        (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int) <= eff_lo
                            && eff_lo + len_v <= (spec_eval_node(caller_nodes@, spr.off_node as nat, env) as int)
                                + (spec_eval_node(caller_nodes@, spr.len_node as nat, env) as int)
                    })
                by {
                    let _ = spec_eval_node(caller_nodes@, eff_off as nat, env);
                    let _ = spec_eval_node(caller_nodes@, spr.len_node as nat, env);
                };
            }
            true
        }
    }
}

/// Checks one `CalleeRegionBind` paired with optional `M3CallRangeBind` for M3 dynamic `PubMemRange` promotion.
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
fn check_m3_single_callee_region_bind_exec(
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
    rb_opt: Option<M3CallRangeBind>,
    fallthrough: u64,
    caller_ovs: &[TrackedMemByte],
    caller_ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    single_trace: bool,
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
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), caller_regions@, caller_nodes@.len() as int),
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
                    && spec_m3_callee_bind_default_ok(
                        caller_nodes@,
                        caller_regions@,
                        caller_ovs@.subrange(0, caller_ov_len as int),
                        pub_ranges@.subrange(0, pr_len as int),
                        callee_nodes@,
                        callee_var_subst@.subrange(0, callee_num_vars as int),
                        c_reg,
                        bind,
                        env,
                        single_trace,
                    )
                ))
        ),
{
    match rb_opt {
        None => {
            if single_trace
                && region_uses_overrides_exec(c_reg.kind)
                && region_is_writable_exec(c_reg.kind)
                && matches!(c_reg.default_class, RegionDefault::Secret)
            {
                let hr = bind.caller_region_idx as usize;
                if hr >= caller_regions.len() {
                    return false;
                }
                let h_reg = caller_regions[hr];
                if !region_uses_overrides_exec(h_reg.kind) || c_reg.is_dma || h_reg.is_dma {
                    return false;
                }
                let h_reg_sec = MemRegionSpec { default_class: RegionDefault::Secret, ..h_reg };
                let single_h: [MemRegionSpec; 1] = [h_reg_sec];
                let bind_0 = CalleeRegionBind { caller_region_idx: 0, ..bind };
                let empty_ovs: &[TrackedMemByte] = &[];
                proof {
                    assert(spec_region_wf(caller_regions@[hr as int], caller_nodes@.len() as int));
                    assert(spec_regions_wf(single_h@, caller_nodes@.len() as int));
                    assert(spec_overrides_wf(empty_ovs@, 1, caller_nodes@.len() as int));
                }
                if !check_single_callee_region_bind(
                    caller_nodes, caller_num_vars, &single_h, caller_steps, rdata_base, rdata,
                    callee_nodes, callee_len, callee_num_vars, callee_var_subst, callee_node_map,
                    c_reg, bind_0, fallthrough, empty_ovs, 0,
                ) {
                    return false;
                }
                proof {
                    let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                    let ov_sub = caller_ovs@.subrange(0, caller_ov_len as int);
                    let prs = pub_ranges@.subrange(0, pr_len as int);
                    assert(spec_callee_region_kind_ok(c_reg, h_reg, bind, fallthrough, ov_sub));
                    assert forall|env: PubEnv|
                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                            && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                        implies (
                            spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env)
                            && spec_m3_callee_bind_default_ok(
                                caller_nodes@, caller_regions@, ov_sub, prs, callee_nodes@, vs, c_reg, bind, env, single_trace,
                            )
                        )
                    by {
                        assert(single_h@[0] == h_reg_sec);
                        assert(spec_regions_env_valid(caller_nodes@, single_h@, rdata_base, rdata@, env));
                        assert(spec_callee_bind_geom_ok(caller_nodes@, single_h@, callee_nodes@, vs, c_reg, bind_0, env));
                    };
                }
                return true;
            }
            if !check_single_callee_region_bind(
                caller_nodes, caller_num_vars, caller_regions, caller_steps, rdata_base, rdata,
                callee_nodes, callee_len, callee_num_vars, callee_var_subst, callee_node_map,
                c_reg, bind, fallthrough, caller_ovs, caller_ov_len,
            ) {
                return false;
            }
            proof {
                let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                let ov_sub = caller_ovs@.subrange(0, caller_ov_len as int);
                let prs = pub_ranges@.subrange(0, pr_len as int);
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                        && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    implies spec_m3_callee_bind_default_ok(
                        caller_nodes@, caller_regions@, ov_sub, prs, callee_nodes@, vs, c_reg, bind, env, single_trace,
                    )
                by {
                    assert(spec_callee_bind_default_ok(caller_nodes@, caller_regions@, ov_sub, callee_nodes@, vs, c_reg, bind, env));
                };
            }
            true
        }
        Some(rb) => {
            let hr = bind.caller_region_idx as usize;
            if hr >= caller_regions.len() {
                return false;
            }
            let h_reg = caller_regions[hr];
            if !region_uses_overrides_exec(c_reg.kind)
                || !region_uses_overrides_exec(h_reg.kind)
                || c_reg.is_dma
                || h_reg.is_dma
                || (region_is_writable_exec(c_reg.kind)
                    && !matches!(h_reg.default_class, RegionDefault::Secret)
                    && !matches!(c_reg.default_class, RegionDefault::PubUnknown))
            {
                return false;
            }

            let h_reg_sec = MemRegionSpec { default_class: RegionDefault::Secret, ..h_reg };
            let single_h: [MemRegionSpec; 1] = [h_reg_sec];
            let c_reg_sec = MemRegionSpec { default_class: RegionDefault::Secret, ..c_reg };
            let bind_0 = CalleeRegionBind { caller_region_idx: 0, ..bind };
            let empty_ovs: &[TrackedMemByte] = &[];
            proof {
                assert(spec_region_wf(caller_regions@[hr as int], caller_nodes@.len() as int));
                assert(spec_region_wf(c_reg, callee_len as int));
                assert(spec_regions_wf(single_h@, caller_nodes@.len() as int));
                assert(spec_region_wf(c_reg_sec, callee_len as int));
                assert(spec_overrides_wf(empty_ovs@, 1, caller_nodes@.len() as int));
            }
            if !check_single_callee_region_bind(
                caller_nodes, caller_num_vars, &single_h, caller_steps, rdata_base, rdata,
                callee_nodes, callee_len, callee_num_vars, callee_var_subst, callee_node_map,
                c_reg_sec, bind_0, fallthrough, empty_ovs, 0,
            ) {
                return false;
            }

            let ghost csub = callee_nodes@.subrange(0, callee_len as int);
            let cl_m = callee_node_map[c_reg.len_node as usize];
            if sym_node_eq(caller_nodes[cl_m as usize], SymNode::Const(0)) {
                proof {
                    let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                    let nm = callee_node_map@.subrange(0, callee_len as int);
                    let ov_sub = caller_ovs@.subrange(0, caller_ov_len as int);
                    let prs = pub_ranges@.subrange(0, pr_len as int);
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
                            && spec_m3_callee_bind_default_ok(
                                caller_nodes@, caller_regions@, ov_sub, prs, callee_nodes@, vs, c_reg, bind, env, single_trace,
                            )
                        )
                    by {
                        assert(single_h@[0] == h_reg_sec);
                        assert(spec_regions_env_valid(caller_nodes@, single_h@, rdata_base, rdata@, env));
                        assert(spec_callee_bind_geom_ok(caller_nodes@, single_h@, callee_nodes@, vs, c_reg_sec, bind_0, env));
                        assert(spec_callee_region_kind_ok(c_reg, caller_regions@[hr as int], bind, fallthrough, ov_sub));
                        assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env));
                        lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                        lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, spec_subst_env(caller_nodes@, vs, env));
                        assert(nm[c_reg.len_node as int] == cl_m);
                        lemma_eval_const_node(caller_nodes@, cl_m as nat, 0u64, env);
                    };
                }
                return true;
            }

            if (rb.caller_pr_idx as usize) >= pr_len {
                return false;
            }
            let spr = pub_ranges[rb.caller_pr_idx as usize];
            if spr.region_idx != (hr as u8) {
                return false;
            }
            proof {
                assert(spec_pub_range_wf(pub_ranges@.subrange(0, pr_len as int)[rb.caller_pr_idx as int], caller_regions@, caller_nodes@.len() as int));
                assert((spr.off_node as usize) < caller_nodes@.len());
                assert((spr.len_node as usize) < caller_nodes@.len());
                assert((callee_node_map@[c_reg.len_node as int] as nat) < caller_nodes@.len());
            }
            let zero_cand = if sym_node_eq(caller_nodes[spr.off_node as usize], SymNode::Const(0)) {
                spr.off_node
            } else if let Some(sn) = rb.shifted_off_node {
                if (sn as usize) < caller_nodes.len() && sym_node_eq(caller_nodes[sn as usize], SymNode::Const(0)) {
                    sn
                } else {
                    spr.off_node
                }
            } else {
                spr.off_node
            };
            let fast_c0_zero = match bind.const_sub_off {
                Some(0u32) => sym_node_eq(caller_nodes[zero_cand as usize], SymNode::Const(0)),
                _ => false,
            };
            let range_ok = if fast_c0_zero {
                check_m3_shifted_range_in_pub_range_exec(
                    caller_nodes, caller_num_vars, caller_steps, bind, true, zero_cand, cl_m, spr, rb,
                )
            } else if let (Some(c_off), SymNode::Const(cl_v), SymNode::Const(spo), SymNode::Const(spl)) = (
                bind.const_sub_off,
                caller_nodes[cl_m as usize],
                caller_nodes[spr.off_node as usize],
                caller_nodes[spr.len_node as usize],
            ) {
                if (c_off as u64) >= spo && (c_off as u64) <= u64::MAX - cl_v && ((c_off as u64) - spo) + cl_v <= spl {
                    true
                } else {
                    false
                }
            } else if bind.const_sub_off.is_none() {
                if let Some(dn) = bind.sub_off_node {
                    if (dn as usize) < caller_nodes.len() {
                        check_subrange_contained_exec(
                            caller_nodes, caller_num_vars, caller_steps,
                            dn, cl_m, spr.off_node, spr.len_node,
                            rb.lo_ule_step,
                            rb.callee_end_node, rb.callee_end_no_ovf_step,
                            rb.caller_end_node, rb.caller_end_no_ovf_step,
                            rb.hi_ule_step,
                        )
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else {
                if let (Some(c_off), Some(sn)) = (bind.const_sub_off, rb.shifted_off_node) {
                    if (sn as usize) < caller_nodes.len() && sym_node_eq(caller_nodes[sn as usize], SymNode::Const(c_off as u64)) {
                        check_subrange_contained_exec(
                            caller_nodes, caller_num_vars, caller_steps,
                            sn, cl_m, spr.off_node, spr.len_node,
                            rb.lo_ule_step,
                            rb.callee_end_node, rb.callee_end_no_ovf_step,
                            rb.caller_end_node, rb.caller_end_no_ovf_step,
                            rb.hi_ule_step,
                        )
                    } else {
                        false
                    }
                } else {
                    false
                }
            };
            if !range_ok {
                return false;
            }
            proof {
                let vs = callee_var_subst@.subrange(0, callee_num_vars as int);
                let nm = callee_node_map@.subrange(0, callee_len as int);
                let ov_sub = caller_ovs@.subrange(0, caller_ov_len as int);
                let prs = pub_ranges@.subrange(0, pr_len as int);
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
                        && spec_m3_callee_bind_default_ok(
                            caller_nodes@, caller_regions@, ov_sub, prs, callee_nodes@, vs, c_reg, bind, env, single_trace,
                        )
                    )
                by {
                    assert(single_h@[0] == h_reg_sec);
                    assert(spec_regions_env_valid(caller_nodes@, single_h@, rdata_base, rdata@, env));
                    assert(spec_callee_bind_geom_ok(caller_nodes@, single_h@, callee_nodes@, vs, c_reg_sec, bind_0, env));
                    assert(spec_callee_region_kind_ok(c_reg, caller_regions@[hr as int], bind, fallthrough, ov_sub));
                    assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee_nodes@, vs, c_reg, bind, env));

                    let env_cal = spec_subst_env(caller_nodes@, vs, env);
                    let cb = spec_region_base(callee_nodes@, c_reg, env_cal);
                    let cl = spec_region_len(callee_nodes@, c_reg, env_cal);
                    let hb = spec_region_base(caller_nodes@, h_reg, env);
                    let hl = spec_region_len(caller_nodes@, h_reg, env);
                    lemma_node_embedding_sound(csub, callee_len as nat, callee_num_vars as nat, caller_nodes@, caller_num_vars as nat, vs, nm, env, c_reg.len_node as nat);
                    lemma_eval_node_prefix(csub, callee_nodes@, c_reg.len_node as nat, env_cal);
                    assert(nm[c_reg.len_node as int] == cl_m);
                    assert(cl == spec_eval_node(caller_nodes@, cl_m as nat, env));
                    if cl > 0u64 {
                        if fast_c0_zero {
                            lemma_eval_const_node(caller_nodes@, zero_cand as nat, 0u64, env);
                        } else if let (Some(c_off), SymNode::Const(cl_v), SymNode::Const(spo), SymNode::Const(spl)) = (
                            bind.const_sub_off,
                            caller_nodes@[cl_m as int],
                            caller_nodes@[spr.off_node as int],
                            caller_nodes@[spr.len_node as int],
                        ) {
                            lemma_eval_const_node(caller_nodes@, cl_m as nat, cl_v, env);
                            lemma_eval_const_node(caller_nodes@, spr.off_node as nat, spo, env);
                            lemma_eval_const_node(caller_nodes@, spr.len_node as nat, spl, env);
                        } else if bind.const_sub_off.is_none() {
                            let dn = bind.sub_off_node.unwrap();
                            let _ = spec_eval_node(caller_nodes@, dn as nat, env);
                            let _ = spec_eval_node(caller_nodes@, spr.len_node as nat, env);
                        } else {
                            let c_off = bind.const_sub_off.unwrap();
                            let sn = rb.shifted_off_node.unwrap();
                            lemma_eval_const_node(caller_nodes@, sn as nat, c_off as u64, env);
                            let _ = spec_eval_node(caller_nodes@, spr.len_node as nat, env);
                        }
                        let spro = spec_eval_node(caller_nodes@, spr.off_node as nat, env);
                        let sprl = spec_eval_node(caller_nodes@, spr.len_node as nat, env);
                        assert((spro as int) <= (cb as int) - (hb as int));
                        assert(((cb as int) - (hb as int)) + (cl as int) <= (spro as int) + (sprl as int));
                        assert forall|c_off_i: int| 0 <= c_off_i && c_off_i < (cl as int) implies ({
                            let h_off = #[trigger] (((cb as int) - (hb as int)) + c_off_i);
                            spec_addr_in_pub_ranges(caller_nodes@, caller_regions@, prs, env, ((hb as int) + h_off) as u64)
                        }) by {
                            let h_off = ((cb as int) - (hb as int)) + c_off_i;
                            let addr = ((hb as int) + h_off) as u64;
                            assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);
                            assert((hb as int) <= (cb as int) + c_off_i && (cb as int) + c_off_i < (hb as int) + (hl as int));
                            assert(((hb as int) + h_off) == (cb as int) + c_off_i);
                            assert(spec_addr_in_pub_range(caller_nodes@, caller_regions@, spr, env, addr));
                            lemma_addr_in_pub_range_implies_in_ranges(
                                caller_nodes@, caller_regions@, prs, env, addr, rb.caller_pr_idx as int,
                            );
                        };
                    }
                };
            }
            true
        }
    }
}

/// Checks all `CalleeRegionBind` entries together with optional `M3CallRangeBind`s.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn check_m3_all_callee_region_binds_exec(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_regions: &[MemRegionSpec],
    caller_steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    callee_nodes: &[SymNode],
    callee_len: usize,
    callee_num_vars: u16,
    callee_regions: &[MemRegionSpec],
    callee_var_subst: &[u16],
    callee_node_map: &[u16],
    binds: &[CalleeRegionBind],
    region_pub_binds: &[Option<M3CallRangeBind>],
    fallthrough: u64,
    caller_ovs: &[TrackedMemByte],
    caller_ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    single_trace: bool,
) -> (ok: bool)
    requires
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
        callee_len <= callee_nodes@.len(),
        spec_nodes_wf(callee_nodes@.subrange(0, callee_len as int), callee_num_vars as int),
        spec_regions_wf(callee_regions@, callee_len as int),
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
        caller_ov_len <= caller_ovs@.len(),
        spec_overrides_wf(caller_ovs@.subrange(0, caller_ov_len as int), caller_regions@.len() as int, caller_nodes@.len() as int),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), caller_regions@, caller_nodes@.len() as int),
    ensures
        ok ==> (
            binds@.len() == callee_regions@.len()
            && (forall|cr: int| 0 <= cr < binds@.len() ==> (
                ((#[trigger] binds@[cr]).caller_region_idx as int) < caller_regions@.len()
                && spec_callee_region_kind_ok(
                    callee_regions@[cr],
                    caller_regions@[binds@[cr].caller_region_idx as int],
                    binds@[cr],
                    fallthrough,
                    caller_ovs@.subrange(0, caller_ov_len as int),
                )
            ))
            && (forall|env: PubEnv, cr: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && 0 <= cr < callee_regions@.len()
                ==> (
                    spec_callee_bind_geom_ok(
                        caller_nodes@,
                        caller_regions@,
                        callee_nodes@,
                        callee_var_subst@.subrange(0, callee_num_vars as int),
                        #[trigger] callee_regions@[cr],
                        binds@[cr],
                        env,
                    )
                    && spec_m3_callee_bind_default_ok(
                        caller_nodes@,
                        caller_regions@,
                        caller_ovs@.subrange(0, caller_ov_len as int),
                        pub_ranges@.subrange(0, pr_len as int),
                        callee_nodes@,
                        callee_var_subst@.subrange(0, callee_num_vars as int),
                        callee_regions@[cr],
                        binds@[cr],
                        env,
                        single_trace,
                    )
                ))
        ),
{
    if binds.len() != callee_regions.len() {
        return false;
    }
    if !region_pub_binds.is_empty() && region_pub_binds.len() != callee_regions.len() {
        return false;
    }
    let mut cr: usize = 0;
    while cr < callee_regions.len()
        invariant
            0 <= cr <= callee_regions@.len(),
            binds@.len() == callee_regions@.len(),
            region_pub_binds@.len() == 0 || region_pub_binds@.len() == callee_regions@.len(),
            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
            spec_regions_wf(caller_regions@, caller_nodes@.len() as int),
            callee_len <= callee_nodes@.len(),
            spec_nodes_wf(callee_nodes@.subrange(0, callee_len as int), callee_num_vars as int),
            spec_regions_wf(callee_regions@, callee_len as int),
            callee_len <= callee_node_map@.len(),
            (callee_num_vars as nat) <= callee_var_subst@.len(),
            caller_ov_len <= caller_ovs@.len(),
            spec_overrides_wf(caller_ovs@.subrange(0, caller_ov_len as int), caller_regions@.len() as int, caller_nodes@.len() as int),
            pr_len <= MAX_PUB_RANGES,
            spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), caller_regions@, caller_nodes@.len() as int),
            forall|j: int| 0 <= j < callee_len ==>
                (#[trigger] callee_node_map@[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(
                    callee_nodes@[j],
                    j,
                    caller_nodes@,
                    callee_var_subst@.subrange(0, callee_num_vars as int),
                    callee_node_map@.subrange(0, callee_len as int),
                ),
            forall|k: int| 0 <= k < cr ==> (
                ((#[trigger] binds@[k]).caller_region_idx as int) < caller_regions@.len()
                && spec_callee_region_kind_ok(
                    callee_regions@[k],
                    caller_regions@[binds@[k].caller_region_idx as int],
                    binds@[k],
                    fallthrough,
                    caller_ovs@.subrange(0, caller_ov_len as int),
                )
            ),
            forall|env: PubEnv, k: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env)
                    && 0 <= k < cr
                ==> (
                    spec_callee_bind_geom_ok(
                        caller_nodes@,
                        caller_regions@,
                        callee_nodes@,
                        callee_var_subst@.subrange(0, callee_num_vars as int),
                        #[trigger] callee_regions@[k],
                        binds@[k],
                        env,
                    )
                    && spec_m3_callee_bind_default_ok(
                        caller_nodes@,
                        caller_regions@,
                        caller_ovs@.subrange(0, caller_ov_len as int),
                        pub_ranges@.subrange(0, pr_len as int),
                        callee_nodes@,
                        callee_var_subst@.subrange(0, callee_num_vars as int),
                        callee_regions@[k],
                        binds@[k],
                        env,
                        single_trace,
                    )
                ),
        decreases callee_regions@.len() - cr,
    {
        proof {
            assert(spec_region_wf(callee_regions@[cr as int], callee_len as int));
        }
        let rb_opt = if region_pub_binds.is_empty() { None } else { region_pub_binds[cr] };
        if !check_m3_single_callee_region_bind_exec(
            caller_nodes, caller_num_vars, caller_regions, caller_steps, rdata_base, rdata,
            callee_nodes, callee_len, callee_num_vars, callee_var_subst, callee_node_map,
            callee_regions[cr], binds[cr], rb_opt, fallthrough, caller_ovs, caller_ov_len,
            pub_ranges, pr_len, single_trace,
        ) {
            return false;
        }
        cr += 1;
    }
    true
}

/// Verifies `m3_cc.entry_range_binds`: every callee entry `PubMemRange` byte maps either into
/// an active caller `PubMemRange` (`Some(eb)`) or into a `PubRo` / all-pub `PubUnknown` caller region (`None`).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn check_m3_entry_range_binds_exec(
    func: &FuncCert<'_>,
    callee: &FuncCert<'_>,
    m3_callee: &M3FuncCert<'_>,
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    caller_steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    post_push_core: &SymCoreState,
    caller_ovs: &[TrackedMemByte],
    post_push_ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cc: &CallCert<'_>,
    entry_range_binds: &[Option<M3CallRangeBind>],
) -> (ok: bool)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_m3_func_wf(*callee, *m3_callee),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        (callee.entry_func_node_len as usize) <= cc.callee_node_map@.len(),
        cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
        forall|j: int| 0 <= j < (callee.entry_func_node_len as int) ==>
            (#[trigger] cc.callee_node_map@[j] as nat) < caller_nodes@.len()
            && spec_node_embed_step_ok(
                callee.func_nodes@[j],
                j,
                caller_nodes@,
                cc.callee_var_subst@,
                cc.callee_node_map@.subrange(0, callee.entry_func_node_len as int),
            ),
        cc.region_binds@.len() == callee.regions@.len(),
        forall|cr: int| 0 <= cr < cc.region_binds@.len() ==>
            ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len(),
        post_push_ov_len <= caller_ovs@.len(),
        spec_overrides_wf(caller_ovs@.subrange(0, post_push_ov_len as int), func.regions@.len() as int, caller_nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, caller_ovs@.subrange(0, post_push_ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, caller_nodes@.len() as int),
        forall|env: PubEnv, cr: int|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                && #[trigger] spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                && 0 <= cr < callee.regions@.len()
            ==> spec_callee_bind_geom_ok(
                caller_nodes@, func.regions@, callee.func_nodes@, cc.callee_var_subst@,
                #[trigger] callee.regions@[cr], cc.region_binds@[cr], env,
            ),
    ensures
        ok ==> forall|env_pp: PubEnv, a: u64|
            spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_pp)
                && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env_pp)
                && spec_addr_in_pub_ranges(
                    callee.func_nodes@, callee.regions@, m3_callee.entry_pub_ranges@,
                    spec_subst_env(caller_nodes@, cc.callee_var_subst@, env_pp), a,
                )
            ==> (
                #[trigger] spec_addr_in_pub_ranges(
                    caller_nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env_pp, a,
                )
                || ({
                    let rm = spec_instantiate_rel(
                        caller_nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                        post_push_core.rip, caller_ovs@.subrange(0, post_push_ov_len as int), env_pp,
                    ).mem;
                    rm.dom().contains(a)
                        && match rm[a] {
                            SecByte::Public(_) => true,
                            _ => false,
                        }
                })
            ),
{
    let cal_prs = m3_callee.entry_pub_ranges;
    if entry_range_binds.len() != cal_prs.len() {
        return false;
    }
    let cal_efn = callee.entry_func_node_len as usize;
    if callee.uses_simd {
        if m3_callee.entry_pub_ranges.len() > 0
            || (m3_callee.blocks.len() > 0 && m3_callee.blocks[0].entry_pub_ranges.len() > 0)
        {
            return false;
        }
    }
    let ghost csub = callee.func_nodes@.subrange(0, cal_efn as int);
    let ghost nm = cc.callee_node_map@.subrange(0, cal_efn as int);
    let ghost post_push_ovs = caller_ovs@.subrange(0, post_push_ov_len as int);
    let ghost prs = pub_ranges@.subrange(0, pr_len as int);

    let mut pi: usize = 0;
    while pi < cal_prs.len()
        invariant
            0 <= pi <= cal_prs@.len(),
            cal_prs@ == m3_callee.entry_pub_ranges@,
            entry_range_binds@.len() == cal_prs@.len(),
            spec_func_wf(*func, rdata_base, rdata@),
            spec_func_wf(*callee, rdata_base, rdata@),
            spec_m3_func_wf(*callee, *m3_callee),
            spec_nodes_wf(caller_nodes@, caller_num_vars as int),
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            cal_efn == (callee.entry_func_node_len as usize),
            csub == callee.func_nodes@.subrange(0, cal_efn as int),
            nm == cc.callee_node_map@.subrange(0, cal_efn as int),
            cal_efn <= cc.callee_node_map@.len(),
            cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
            forall|j: int| 0 <= j < cal_efn ==>
                (#[trigger] cc.callee_node_map@[j] as nat) < caller_nodes@.len()
                && spec_node_embed_step_ok(callee.func_nodes@[j], j, caller_nodes@, cc.callee_var_subst@, nm),
            cc.region_binds@.len() == callee.regions@.len(),
            forall|cr: int| 0 <= cr < cc.region_binds@.len() ==>
                ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len(),
            post_push_ovs == caller_ovs@.subrange(0, post_push_ov_len as int),
            post_push_ov_len <= caller_ovs@.len(),
            spec_overrides_wf(post_push_ovs, func.regions@.len() as int, caller_nodes@.len() as int),
            spec_overrides_default_compat(func.regions@, post_push_ovs),
            prs == pub_ranges@.subrange(0, pr_len as int),
            pr_len <= MAX_PUB_RANGES,
            spec_pub_ranges_wf(prs, func.regions@, caller_nodes@.len() as int),
            forall|env: PubEnv, cr: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env)
                    && 0 <= cr < callee.regions@.len()
                ==> spec_callee_bind_geom_ok(
                    caller_nodes@, func.regions@, callee.func_nodes@, cc.callee_var_subst@,
                    #[trigger] callee.regions@[cr], cc.region_binds@[cr], env,
                ),
            forall|k: int, env_pp: PubEnv, a: u64|
                0 <= k < pi
                    && spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_pp)
                    && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env_pp)
                    && spec_addr_in_pub_range(
                        callee.func_nodes@, callee.regions@, #[trigger] cal_prs@[k],
                        spec_subst_env(caller_nodes@, cc.callee_var_subst@, env_pp), a,
                    )
                ==> (
                    #[trigger] spec_addr_in_pub_ranges(caller_nodes@, func.regions@, prs, env_pp, a)
                    || ({
                        let rm = spec_instantiate_rel(
                            caller_nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                            post_push_core.rip, post_push_ovs, env_pp,
                        ).mem;
                        rm.dom().contains(a)
                            && match rm[a] {
                                SecByte::Public(_) => true,
                                _ => false,
                            }
                    })
                ),
        decreases cal_prs@.len() - pi,
    {
        let cpr = cal_prs[pi];
        proof {
            assert(m3_callee.entry_pub_ranges@[pi as int] == cpr);
            assert(spec_pub_range_wf(cpr, callee.regions@, cal_efn as int));
        }
        let cr = cpr.region_idx as usize;
        let bind = cc.region_binds[cr];
        let hr = bind.caller_region_idx;
        let h_reg = func.regions[hr as usize];
        proof {
            assert(spec_region_wf(callee.regions@[cr as int], cal_efn as int));
            assert(spec_region_wf(h_reg, func.entry_func_node_len as int));
        }

        match entry_range_binds[pi] {
            None => {
                let pub_ro_or_unknown = region_is_pub_ro_exec(h_reg.kind)
                    || (region_uses_overrides_exec(h_reg.kind)
                        && matches!(h_reg.default_class, RegionDefault::PubUnknown)
                        && check_region_overrides_all_pub_exec(caller_ovs, post_push_ov_len, hr));
                if !pub_ro_or_unknown {
                    return false;
                }
                proof {
                    assert forall|env_pp: PubEnv, a: u64|
                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_pp)
                            && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env_pp)
                            && spec_addr_in_pub_range(
                                callee.func_nodes@, callee.regions@, cpr,
                                spec_subst_env(caller_nodes@, cc.callee_var_subst@, env_pp), a,
                            )
                        implies ({
                            let rm = spec_instantiate_rel(
                                caller_nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                                post_push_core.rip, post_push_ovs, env_pp,
                            ).mem;
                            rm.dom().contains(a)
                                && match rm[a] {
                                    SecByte::Public(_) => true,
                                    _ => false,
                                }
                        })
                    by {
                        let env_cal = spec_subst_env(caller_nodes@, cc.callee_var_subst@, env_pp);
                        let rel_pp = spec_instantiate_rel(
                            caller_nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                            post_push_core.rip, post_push_ovs, env_pp,
                        );
                        assert(spec_callee_bind_geom_ok(
                            caller_nodes@, func.regions@, callee.func_nodes@, cc.callee_var_subst@,
                            callee.regions@[cr as int], bind, env_pp,
                        ));
                        let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr as int], env_cal);
                        let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr as int], env_cal);
                        let hb = spec_region_base(caller_nodes@, h_reg, env_pp);
                        let hl = spec_region_len(caller_nodes@, h_reg, env_pp);
                        assert(spec_region_contains(cb, cl, a));
                        assert(spec_region_contains(hb, hl, a));
                        lemma_all_u64_contains(a);
                        lemma_scan_region_byte_exact(
                            caller_nodes@, func.regions@, rdata_base, rdata@, post_push_ovs, env_pp, hr as int, a, 0,
                        );
                        if !spec_region_is_pub_ro(h_reg.kind) {
                            let h_off = (a as int) - (hb as int);
                            if let Some(ab) = spec_lookup_override_opt(post_push_ovs, hr, h_off) {
                                lemma_lookup_override_some_in_seq(post_push_ovs, hr, h_off, ab);
                                let oi = choose|oi: int|
                                    0 <= oi < post_push_ovs.len()
                                    && (#[trigger] post_push_ovs[oi]).region_idx == hr
                                    && (post_push_ovs[oi].off as int) == h_off
                                    && post_push_ovs[oi].val == ab;
                                assert(spec_abs_byte_is_pub(post_push_ovs[oi].val));
                                assert(match rel_pp.mem[a] { SecByte::Public(_) => true, _ => false });
                            } else {
                                lemma_region_one_byte_default_pub_is_public(
                                    caller_nodes@, func.regions@, hr, post_push_ovs, env_pp, a,
                                );
                            }
                        }
                    };
                }
            }
            Some(eb) => {
                if (eb.caller_pr_idx as usize) >= pr_len {
                    return false;
                }
                let spr = pub_ranges[eb.caller_pr_idx as usize];
                if spr.region_idx != hr {
                    return false;
                }
                let m_off = cc.callee_node_map[cpr.off_node as usize];
                let m_len = cc.callee_node_map[cpr.len_node as usize];
                proof {
                    assert(prs[eb.caller_pr_idx as int] == spr);
                    assert(spec_pub_range_wf(prs[eb.caller_pr_idx as int], func.regions@, caller_nodes@.len() as int));
                    assert((cc.callee_node_map@[cpr.off_node as int] as nat) < caller_nodes@.len());
                    assert((cc.callee_node_map@[cpr.len_node as int] as nat) < caller_nodes@.len());
                }
                if !check_m3_shifted_range_in_pub_range_exec(
                    caller_nodes, caller_num_vars, caller_steps, bind, false, m_off, m_len, spr, eb,
                ) {
                    return false;
                }
                proof {
                    assert forall|env_pp: PubEnv, a: u64|
                        spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_pp)
                            && spec_regions_env_valid(caller_nodes@, func.regions@, rdata_base, rdata@, env_pp)
                            && spec_addr_in_pub_range(
                                callee.func_nodes@, callee.regions@, cpr,
                                spec_subst_env(caller_nodes@, cc.callee_var_subst@, env_pp), a,
                            )
                        implies #[trigger] spec_addr_in_pub_ranges(caller_nodes@, func.regions@, prs, env_pp, a)
                    by {
                        let env_cal = spec_subst_env(caller_nodes@, cc.callee_var_subst@, env_pp);
                        assert forall|j: int| 0 <= j < cal_efn implies
                            (#[trigger] nm[j] as nat) < caller_nodes@.len()
                            && spec_node_embed_step_ok(csub[j], j, caller_nodes@, cc.callee_var_subst@, nm)
                        by {
                            assert(csub[j] == callee.func_nodes@[j]);
                            assert(nm[j] == cc.callee_node_map@[j]);
                        };
                        lemma_node_embedding_sound(csub, cal_efn as nat, callee.num_func_vars as nat, caller_nodes@, caller_num_vars as nat, cc.callee_var_subst@, nm, env_pp, cpr.off_node as nat);
                        lemma_node_embedding_sound(csub, cal_efn as nat, callee.num_func_vars as nat, caller_nodes@, caller_num_vars as nat, cc.callee_var_subst@, nm, env_pp, cpr.len_node as nat);
                        lemma_eval_node_prefix(csub, callee.func_nodes@, cpr.off_node as nat, env_cal);
                        lemma_eval_node_prefix(csub, callee.func_nodes@, cpr.len_node as nat, env_cal);
                        assert(nm[cpr.off_node as int] == m_off && nm[cpr.len_node as int] == m_len);

                        assert(spec_callee_bind_geom_ok(
                            caller_nodes@, func.regions@, callee.func_nodes@, cc.callee_var_subst@,
                            callee.regions@[cr as int], bind, env_pp,
                        ));
                        let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr as int], env_cal);
                        let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr as int], env_cal);
                        let hb = spec_region_base(caller_nodes@, h_reg, env_pp);
                        let hl = spec_region_len(caller_nodes@, h_reg, env_pp);
                        let _ = spec_eval_node(caller_nodes@, spr.len_node as nat, env_pp);
                        let _ = spec_eval_node(caller_nodes@, m_len as nat, env_pp);
                        assert(spec_region_contains(cb, cl, a));
                        assert(spec_region_contains(hb, hl, a));
                        assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);
                        assert((cb as int) - (hb as int) + ((a as int) - (cb as int)) == (a as int) - (hb as int));
                        assert(spec_addr_in_pub_range(caller_nodes@, func.regions@, spr, env_pp, a));
                        lemma_addr_in_pub_range_implies_in_ranges(
                            caller_nodes@, func.regions@, prs, env_pp, a, eb.caller_pr_idx as int,
                        );
                    };
                }
            }
        }
        pi += 1;
    }

    proof {
        reveal(spec_addr_in_pub_ranges);
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
proof fn lemma_m3_term_call_entry_single_addr_matches(
    caller_nodes: Seq<SymNode>,
    caller_regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    callee: FuncCert<'_>,
    callee_entry_prs: Seq<PubMemRange>,
    vs_entry: Seq<u16>,
    binds: Seq<CalleeRegionBind>,
    fallthrough: u64,
    post_push_core: SymCoreState,
    post_push_ovs: Seq<TrackedMemByte>,
    caller_prs: Seq<PubMemRange>,
    env_pp: PubEnv,
    env_cal_base: PubEnv,
    env_cal: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    a: u64,
    single_trace: bool,
)
    requires
        spec_func_wf(callee, rdata_base, rdata),
        spec_pub_ranges_wf(callee_entry_prs, callee.regions@, callee.entry_func_node_len as int),
        spec_regions_wf(caller_regions, caller_nodes.len() as int),
        spec_overrides_default_compat(caller_regions, post_push_ovs),
        spec_pub_ranges_wf(caller_prs, caller_regions, caller_nodes.len() as int),
        spec_no_param_ov_on_pub_ranges(post_push_ovs, caller_prs),
        vs_entry.len() == (callee.num_func_vars as nat),
        binds.len() == callee.regions@.len(),
        env_cal_base == spec_subst_env(caller_nodes, vs_entry, env_pp),
        env_cal == (PubEnv { rw_pub_mem: s1_m.mem, ..env_cal_base }),
        spec_regions_env_valid(caller_nodes, caller_regions, rdata_base, rdata, env_pp),
        spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata, env_cal),
        spec_eval_node(callee.func_nodes@, callee.ret_addr_node as nat, env_cal) == fallthrough,
        forall|cr: int| 0 <= cr < binds.len() ==> (
            ((#[trigger] binds[cr]).caller_region_idx as int) < caller_regions.len()
            && spec_callee_region_kind_ok(
                callee.regions@[cr],
                caller_regions[binds[cr].caller_region_idx as int],
                binds[cr],
                fallthrough,
                post_push_ovs,
            )
            && spec_callee_bind_geom_ok(
                caller_nodes, caller_regions, callee.func_nodes@, vs_entry,
                callee.regions@[cr], binds[cr], env_pp,
            )
            && spec_m3_callee_bind_default_ok(
                caller_nodes, caller_regions, post_push_ovs, caller_prs,
                callee.func_nodes@, vs_entry, callee.regions@[cr], binds[cr], env_pp, single_trace,
            )
        ),
        forall|cr: u8, off: int|
            (cr as int) < callee.regions@.len()
                && (#[trigger] spec_lookup_override_opt(callee.entry_overrides@, cr, off)).is_some()
            ==> ({
                let cal_ab = spec_lookup_override_opt(callee.entry_overrides@, cr, off).unwrap();
                let cal_sb = spec_instantiate_byte(callee.func_nodes@, cal_ab, env_cal_base);
                let bind = binds[cr as int];
                let hr = bind.caller_region_idx;
                cal_sb == SecByte::Secret
                    || (matches!(cal_sb, SecByte::Public(_))
                        && spec_region_uses_overrides(caller_regions[hr as int].kind)
                        && bind.const_sub_off.is_some()
                        && match spec_lookup_override_opt(
                            post_push_ovs,
                            hr,
                            (bind.const_sub_off.unwrap() as int) + off,
                        ) {
                            Some(src_ab) => sec_byte_subsumes(
                                cal_sb,
                                spec_instantiate_byte(caller_nodes, src_ab, env_pp),
                            ),
                            None => false,
                        })
            }),
        (spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_entry_prs, env_cal_base, a)
            ==> (
                spec_addr_in_pub_ranges(caller_nodes, caller_regions, caller_prs, env_pp, a)
                || match spec_instantiate_rel(
                    caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags,
                    post_push_core.rip, post_push_ovs, env_pp,
                ).mem[a] {
                    SecByte::Public(_) => true,
                    _ => false,
                }
            )),
        ({
            let rel_pp_b = spec_instantiate_rel(
                caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags,
                post_push_core.rip, post_push_ovs, env_pp,
            );
            let rel_pp_w = spec_with_pub_ranges(caller_nodes, caller_regions, caller_prs, env_pp, rel_pp_b);
            let rel_cal_in_w = spec_with_pub_ranges(callee.func_nodes@, callee.regions@, callee_entry_prs, env_cal, spec_func_entry_rel(callee, env_cal));
            rel_cal_in_w.mem_readable[a]
                && rel_matches(rel_pp_b, param_env1, s1_m)
                && rel_matches(rel_pp_b, param_env2, s2_m)
                && rel_matches(rel_pp_w, param_env1, s1_m)
                && rel_matches(rel_pp_w, param_env2, s2_m)
        }),
    ensures
        ({
            let rel_cal_in_w = spec_with_pub_ranges(callee.func_nodes@, callee.regions@, callee_entry_prs, env_cal, spec_func_entry_rel(callee, env_cal));
            s1_m.mem_dma[a] == rel_cal_in_w.mem_dma[a]
                && s2_m.mem_dma[a] == rel_cal_in_w.mem_dma[a]
                && sec_byte_matches(rel_cal_in_w.mem[a], spec_callee_param_env(callee, s1_m), s1_m.mem[a])
                && sec_byte_matches(rel_cal_in_w.mem[a], spec_callee_param_env(callee, s2_m), s2_m.mem[a])
        }),
{
    let cal_efn = callee.entry_func_node_len as usize;
    let rel_pp_b = spec_instantiate_rel(
        caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags,
        post_push_core.rip, post_push_ovs, env_pp,
    );
    let rel_pp_w = spec_with_pub_ranges(caller_nodes, caller_regions, caller_prs, env_pp, rel_pp_b);
    let rel_cal_in_b = spec_func_entry_rel(callee, env_cal);
    let rel_cal_in_w = spec_with_pub_ranges(callee.func_nodes@, callee.regions@, callee_entry_prs, env_cal, spec_func_entry_rel(callee, env_cal));
    lemma_all_u64_contains(a);
    assert(rel_cal_in_b.mem_readable[a]);
    let cr = choose|cr: int| 0 <= cr < callee.regions@.len() && spec_region_contains(
        spec_region_base(callee.func_nodes@, #[trigger] callee.regions@[cr], env_cal),
        spec_region_len(callee.func_nodes@, callee.regions@[cr], env_cal),
        a,
    );
    assert(0 <= cr && cr <= 255 && ((cr as u8) as int) == cr);
    lemma_scan_region_byte_exact(
        callee.func_nodes@, callee.regions@, rdata_base, rdata,
        callee.entry_overrides@, env_cal, cr, a, 0,
    );
    let c_reg = callee.regions@[cr];
    let cb = spec_region_base(callee.func_nodes@, c_reg, env_cal);
    let cl = spec_region_len(callee.func_nodes@, c_reg, env_cal);
    lemma_eval_node_same_sym(callee.func_nodes@, c_reg.base_node as nat, env_cal, env_cal_base);
    lemma_eval_node_same_sym(callee.func_nodes@, c_reg.len_node as nat, env_cal, env_cal_base);
    assert(cl > 0u64);
    let bind = binds[cr];
    let hr = bind.caller_region_idx as int;
    assert(0 <= hr && hr <= 255 && (hr as u8) == bind.caller_region_idx);
    let h_reg = caller_regions[hr];
    assert(spec_callee_bind_geom_ok(caller_nodes, caller_regions, callee.func_nodes@, vs_entry, c_reg, bind, env_pp));
    assert(spec_m3_callee_bind_default_ok(
        caller_nodes, caller_regions, post_push_ovs, caller_prs, callee.func_nodes@, vs_entry, c_reg, bind, env_pp, single_trace,
    ));
    assert(spec_callee_region_kind_ok(c_reg, h_reg, bind, fallthrough, post_push_ovs));
    let hb = spec_region_base(caller_nodes, h_reg, env_pp);
    let hl = spec_region_len(caller_nodes, h_reg, env_pp);
    assert(spec_region_contains(hb, hl, a));
    assert(rel_pp_b.mem_readable[a]);
    assert(rel_pp_w.mem_readable[a]);
    lemma_scan_region_byte_exact(caller_nodes, caller_regions, rdata_base, rdata, post_push_ovs, env_pp, hr, a, 0);
    assert(sec_byte_matches(rel_pp_b.mem[a], param_env1, s1_m.mem[a]));
    assert(sec_byte_matches(rel_pp_b.mem[a], param_env2, s2_m.mem[a]));
    assert(sec_byte_matches(rel_pp_w.mem[a], param_env1, s1_m.mem[a]));
    assert(sec_byte_matches(rel_pp_w.mem[a], param_env2, s2_m.mem[a]));
    assert(s1_m.mem_dma[a] == rel_pp_b.mem_dma[a] && s2_m.mem_dma[a] == rel_pp_b.mem_dma[a]);

    if rel_cal_in_b.mem_dma[a] {
        let cdma = choose|cdma: int| 0 <= cdma < callee.regions@.len()
            && (#[trigger] callee.regions@[cdma]).is_dma
            && spec_region_contains(
                spec_region_base(callee.func_nodes@, callee.regions@[cdma], env_cal),
                spec_region_len(callee.func_nodes@, callee.regions@[cdma], env_cal),
                a,
            );
        lemma_eval_node_same_sym(callee.func_nodes@, callee.regions@[cdma].base_node as nat, env_cal, env_cal_base);
        lemma_eval_node_same_sym(callee.func_nodes@, callee.regions@[cdma].len_node as nat, env_cal, env_cal_base);
        assert(spec_callee_bind_geom_ok(caller_nodes, caller_regions, callee.func_nodes@, vs_entry, callee.regions@[cdma], binds[cdma], env_pp));
        assert(spec_callee_region_kind_ok(callee.regions@[cdma], caller_regions[binds[cdma].caller_region_idx as int], binds[cdma], fallthrough, post_push_ovs));
        let hdma = binds[cdma].caller_region_idx as int;
        assert(caller_regions[hdma].is_dma);
        assert(spec_region_contains(
            spec_region_base(caller_nodes, caller_regions[hdma], env_pp),
            spec_region_len(caller_nodes, caller_regions[hdma], env_pp),
            a,
        ));
        assert(rel_pp_b.mem_dma[a]);
    }
    if rel_pp_b.mem_dma[a] {
        let hdma = choose|hdma: int| 0 <= hdma < caller_regions.len()
            && (#[trigger] caller_regions[hdma]).is_dma
            && spec_region_contains(
                spec_region_base(caller_nodes, caller_regions[hdma], env_pp),
                spec_region_len(caller_nodes, caller_regions[hdma], env_pp),
                a,
            );
        assert(spec_region_wf(caller_regions[hdma], caller_nodes.len() as int));
        assert(caller_regions[hdma].kind == RegionKind::BufferRw || caller_regions[hdma].kind == RegionKind::StackArgRo);
        if hdma != hr {
            assert(!spec_regions_may_overlap(caller_regions[hdma].kind, h_reg.kind));
            assert(spec_ranges_disjoint(
                spec_region_base(caller_nodes, caller_regions[hdma], env_pp),
                spec_region_len(caller_nodes, caller_regions[hdma], env_pp) as nat,
                hb, hl as nat,
            ));
            assert(false);
        }
        assert(c_reg.is_dma);
        assert(spec_region_addr_dma(callee.func_nodes@, callee.regions@, env_cal, a));
        assert(rel_cal_in_b.mem_dma[a]);
    }

    let c_off_a = (a as int) - (cb as int);
    let h_off_a = (a as int) - (hb as int);
    assert(((cb as int) - (hb as int)) + c_off_a == h_off_a);
    assert(((hb as int) + h_off_a) as u64 == a);
    match c_reg.kind {
        RegionKind::SecretRo => {}
        RegionKind::ImageRdata | RegionKind::PublicRo => {
            assert(spec_region_is_pub_ro(h_reg.kind));
            assert(rel_cal_in_b.mem[a] == SecByte::Public(env_pp.pub_mem[a]));
            assert(rel_pp_b.mem[a] == SecByte::Public(env_pp.pub_mem[a]));
        }
        RegionKind::StackRetAddr { ret_node } => {
            assert(ret_node == callee.ret_addr_node);
            assert(cl == 8u64);
            assert(0 <= c_off_a && c_off_a < 8);
            let sub_off = bind.const_sub_off.unwrap();
            assert((cb as int) == (hb as int) + (sub_off as int));
            assert(h_off_a == (sub_off as int) + c_off_a);
            let _ = spec_extract_byte(fallthrough, c_off_a);
            assert(spec_lookup_override_abs(post_push_ovs, bind.caller_region_idx, (sub_off as int) + c_off_a)
                == AbsByte::Const(spec_extract_byte(fallthrough, c_off_a)));
            lemma_lookup_override_opt_vs_abs(post_push_ovs, bind.caller_region_idx, (sub_off as int) + c_off_a);
            assert(rel_pp_b.mem[a] == SecByte::Public(spec_extract_byte(fallthrough, c_off_a)));
            assert(rel_cal_in_b.mem[a] == SecByte::Public(spec_extract_byte(fallthrough, c_off_a)));
        }
        RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
            match spec_lookup_override_opt(callee.entry_overrides@, cr as u8, c_off_a) {
                Some(cal_ab) => {
                    assert(spec_override_wf(
                        TrackedMemByte { region_idx: cr as u8, off: c_off_a as u32, val: cal_ab },
                        callee.regions@.len() as int, cal_efn as int,
                    )) by {
                        lemma_lookup_override_some_in_seq(callee.entry_overrides@, cr as u8, c_off_a, cal_ab);
                        let oi = choose|oi: int| 0 <= oi < callee.entry_overrides@.len()
                            && (#[trigger] callee.entry_overrides@[oi]).region_idx == (cr as u8)
                            && (callee.entry_overrides@[oi].off as int) == c_off_a
                            && callee.entry_overrides@[oi].val == cal_ab;
                        assert(spec_override_wf(callee.entry_overrides@[oi], callee.regions@.len() as int, cal_efn as int));
                    };
                    if let AbsByte::PubExpr { node, .. } = cal_ab {
                        lemma_eval_node_same_sym(callee.func_nodes@, node as nat, env_cal, env_cal_base);
                    }
                    let cal_sb = spec_instantiate_byte(callee.func_nodes@, cal_ab, env_cal_base);
                    assert(rel_cal_in_b.mem[a] == cal_sb);
                    if cal_sb != SecByte::Secret {
                        let sub_off = bind.const_sub_off.unwrap();
                        assert((cb as int) == (hb as int) + (sub_off as int));
                        assert(h_off_a == (sub_off as int) + c_off_a);
                        assert(sec_byte_subsumes(cal_sb, rel_pp_b.mem[a]));
                        assert(matches!(cal_sb, SecByte::Public(_)));
                    }
                }
                None => {
                    if spec_region_default_is_pub(c_reg.default_class, c_off_a) {
                        assert(rel_cal_in_b.mem[a] == SecByte::Public(s1_m.mem[a]));
                        assert(0 <= c_off_a && c_off_a < (cl as int));
                        if spec_region_is_pub_ro(h_reg.kind) {
                            assert(rel_pp_b.mem[a] == SecByte::Public(env_pp.pub_mem[a]));
                        } else if spec_region_default_is_pub(h_reg.default_class, h_off_a) {
                            lemma_region_one_byte_default_pub_is_public(
                                caller_nodes, caller_regions, hr as u8, post_push_ovs, env_pp, a,
                            );
                        } else if spec_addr_in_pub_ranges(caller_nodes, caller_regions, caller_prs, env_pp, a) {
                            if let Some(ab) = spec_lookup_override_opt(post_push_ovs, hr as u8, h_off_a) {
                                lemma_lookup_override_some_in_seq(post_push_ovs, hr as u8, h_off_a, ab);
                                let oi = choose|oi: int|
                                    0 <= oi < post_push_ovs.len()
                                    && (#[trigger] post_push_ovs[oi]).region_idx == (hr as u8)
                                    && (post_push_ovs[oi].off as int) == h_off_a
                                    && post_push_ovs[oi].val == ab;
                                reveal(spec_addr_in_pub_ranges);
                                let pj = choose|pj: int|
                                    0 <= pj < caller_prs.len()
                                    && spec_addr_in_pub_range(caller_nodes, caller_regions, #[trigger] caller_prs[pj], env_pp, a);
                                let pr_reg = caller_prs[pj].region_idx as int;
                                assert(spec_pub_range_wf(caller_prs[pj], caller_regions, caller_nodes.len() as int));
                                if pr_reg != hr {
                                    assert(spec_region_wf(caller_regions[pr_reg], caller_nodes.len() as int));
                                    assert(!spec_regions_may_overlap(caller_regions[pr_reg].kind, h_reg.kind));
                                    assert(spec_ranges_disjoint(
                                        spec_region_base(caller_nodes, caller_regions[pr_reg], env_pp),
                                        spec_region_len(caller_nodes, caller_regions[pr_reg], env_pp) as nat,
                                        hb, hl as nat,
                                    ));
                                    assert(false);
                                }
                                assert(post_push_ovs[oi].region_idx == caller_prs[pj].region_idx);
                                assert(match rel_pp_b.mem[a] { SecByte::Param(_) => false, _ => true });
                            }
                            reveal(spec_addr_in_pub_ranges);
                            let pj = choose|pj: int|
                                0 <= pj < caller_prs.len()
                                && spec_addr_in_pub_range(caller_nodes, caller_regions, #[trigger] caller_prs[pj], env_pp, a);
                            lemma_with_pub_ranges_in_range_is_pub(
                                caller_nodes, caller_regions, caller_prs, env_pp, rel_pp_b, param_env1, s1_m, pj, a,
                            );
                            lemma_with_pub_ranges_in_range_is_pub(
                                caller_nodes, caller_regions, caller_prs, env_pp, rel_pp_b, param_env2, s2_m, pj, a,
                            );
                        } else {
                            let ab = spec_lookup_override_opt(post_push_ovs, bind.caller_region_idx, h_off_a).unwrap();
                            assert(spec_abs_byte_is_pub(ab));
                            assert(match rel_pp_b.mem[a] { SecByte::Public(_) => true, _ => false });
                        }
                        assert(s1_m.mem[a] == s2_m.mem[a]);
                    }
                }
            }
        }
    }

    if callee_entry_prs.len() > 0
        && rel_cal_in_b.mem[a] == SecByte::Secret
        && spec_addr_in_pub_ranges(callee.func_nodes@, callee.regions@, callee_entry_prs, env_cal, a)
    {
        lemma_addr_in_pub_ranges_same_sym(
            callee.func_nodes@, callee.regions@, callee_entry_prs, env_cal, env_cal_base, a,
        );
        assert(rel_cal_in_w.mem[a] == SecByte::Public(s1_m.mem[a]));
        if spec_addr_in_pub_ranges(caller_nodes, caller_regions, caller_prs, env_pp, a) {
            if let Some(ab) = spec_lookup_override_opt(post_push_ovs, hr as u8, h_off_a) {
                lemma_lookup_override_some_in_seq(post_push_ovs, hr as u8, h_off_a, ab);
                let oi = choose|oi: int|
                    0 <= oi < post_push_ovs.len()
                    && (#[trigger] post_push_ovs[oi]).region_idx == (hr as u8)
                    && (post_push_ovs[oi].off as int) == h_off_a
                    && post_push_ovs[oi].val == ab;
                reveal(spec_addr_in_pub_ranges);
                let pj = choose|pj: int|
                    0 <= pj < caller_prs.len()
                    && spec_addr_in_pub_range(caller_nodes, caller_regions, #[trigger] caller_prs[pj], env_pp, a);
                let pr_reg = caller_prs[pj].region_idx as int;
                assert(spec_pub_range_wf(caller_prs[pj], caller_regions, caller_nodes.len() as int));
                if pr_reg != hr {
                    assert(spec_region_wf(caller_regions[pr_reg], caller_nodes.len() as int));
                    assert(!spec_regions_may_overlap(caller_regions[pr_reg].kind, h_reg.kind));
                    assert(spec_ranges_disjoint(
                        spec_region_base(caller_nodes, caller_regions[pr_reg], env_pp),
                        spec_region_len(caller_nodes, caller_regions[pr_reg], env_pp) as nat,
                        hb, hl as nat,
                    ));
                    assert(false);
                }
                assert(post_push_ovs[oi].region_idx == caller_prs[pj].region_idx);
                assert(match rel_pp_b.mem[a] { SecByte::Param(_) => false, _ => true });
            }
            reveal(spec_addr_in_pub_ranges);
            let pj = choose|pj: int|
                0 <= pj < caller_prs.len()
                && spec_addr_in_pub_range(caller_nodes, caller_regions, #[trigger] caller_prs[pj], env_pp, a);
            lemma_with_pub_ranges_in_range_is_pub(
                caller_nodes, caller_regions, caller_prs, env_pp, rel_pp_b, param_env1, s1_m, pj, a,
            );
            lemma_with_pub_ranges_in_range_is_pub(
                caller_nodes, caller_regions, caller_prs, env_pp, rel_pp_b, param_env2, s2_m, pj, a,
            );
            assert(s1_m.mem[a] == s2_m.mem[a]);
        } else {
            assert(match rel_pp_b.mem[a] { SecByte::Public(_) => true, _ => false });
            assert(s1_m.mem[a] == s2_m.mem[a]);
        }
    }
}

#[verifier::opaque]
pub(crate) open spec fn trig_m3_call_entry(
    env_pp: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
) -> bool {
    true
}

pub(crate) open spec fn spec_m3_term_call_entry_ok(
    callee: FuncCert<'_>,
    m3_callee: Option<M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: Seq<u8>,
    pub_mem: Map<u64, u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    env_cal_base: PubEnv,
    env_cal: PubEnv,
    fallthrough: u64,
) -> bool {
    let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee, 0, env_cal);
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
    spec_eval_node(callee.func_nodes@, callee.ret_addr_node as nat, env_cal) == fallthrough
        && env_cal.vars.len() >= (callee.blocks@[0].num_entry_vars as nat)
        && env_cal.pub_mem == pub_mem
        && spec_all_constraints_hold(callee.func_nodes@, callee.preconditions@, env_cal)
        && spec_all_constraints_hold(
            callee.blocks@[0].nodes@,
            callee.blocks@[0].assumptions@.subrange(0, callee.blocks@[0].num_entry_assumptions as int),
            env_cal,
        )
        && spec_regions_env_valid(callee.blocks@[0].nodes@, callee.regions@, rdata_base, rdata, env_cal)
        && spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata, env_cal)
        && spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata, env_cal_base)
        && spec_func_entry_rel(callee, env_cal).mem_writable == rel_cal_in.mem_writable
        && spec_func_entry_rel(callee, env_cal_base).mem_writable == rel_cal_in.mem_writable
        && spec_perm_substate(s1_cal_in, s1_m)
        && spec_perm_substate(s2_cal_in, s2_m)
        && rel_matches(rel_cal_in, spec_callee_param_env(callee, s1_m), s1_cal_in)
        && rel_matches(rel_cal_in, spec_callee_param_env(callee, s2_m), s2_cal_in)
        && spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, s1_cal_in)
        && spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, s2_cal_in)
}

#[verifier::spinoff_prover]
proof fn lemma_simd_callee_entry_rel_eq(
    callee: FuncCert<'_>,
    m3_callee: Option<M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env_cal: PubEnv,
)
    requires
        callee.uses_simd,
        spec_func_wf(callee, rdata_base, rdata),
        spec_m3_func_opt_wf(callee, m3_callee),
        env_cal.vars.len() >= (callee.num_func_vars as nat),
        spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata, env_cal),
        match m3_callee {
            Some(mc) => mc.entry_pub_ranges@.len() == 0 && mc.blocks@[0].entry_pub_ranges@.len() == 0,
            None => true,
        },
    ensures
        spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee, 0, env_cal)
            == (SpecRelState { irq_handler_rip: None, ..spec_eff_m3_func_entry_rel(callee, m3_callee, env_cal) }),
{
    let rel_cal_in = spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee, 0, env_cal);
    let y0 = callee.block_entry_ymms@[0].bytes@;
    assert(crate::symbolic::simd::spec_simd_entry_ymm_ok(y0));
    assert(crate::symbolic::simd::spec_instantiate_ymm(callee.blocks@[0].nodes@, y0, env_cal)
        =~= crate::symbolic::simd::spec_instantiate_ymm(callee.func_nodes@, y0, env_cal)) by {
        assert forall|i: int| 0 <= i < 512 implies
            #[trigger] crate::symbolic::simd::spec_instantiate_ymm(callee.blocks@[0].nodes@, y0, env_cal)[i]
                == crate::symbolic::simd::spec_instantiate_ymm(callee.func_nodes@, y0, env_cal)[i]
        by {
            match y0[i] {
                AbsByte::Const(_) | AbsByte::Secret | AbsByte::Param(_) | AbsByte::CallerXmm(_) => {}
                AbsByte::PubExpr { .. } => { assert(false); }
            }
        };
    };
    if let Some(mc) = m3_callee {
        assert(spec_m3_block_entry_rel(callee, callee.blocks@[0], mc.blocks@[0], env_cal)
            == spec_block_entry_rel(callee, callee.blocks@[0], env_cal));
        assert(spec_m3_func_entry_rel(callee, mc, env_cal) == spec_func_entry_rel(callee, env_cal));
    }
    lemma_func_entry_eq_block0_entry(callee, rdata_base, rdata, env_cal);
    let r_b0 = spec_block_entry_rel(callee, callee.blocks@[0], env_cal);
    let r_fn = spec_func_entry_rel(callee, env_cal);
    let r_eff = spec_eff_m3_func_entry_rel(callee, m3_callee, env_cal);
    assert(rel_cal_in.ymm == r_eff.ymm);
    assert(rel_cal_in.regs == r_b0.regs && r_b0.regs == r_fn.regs);
    assert(rel_cal_in.flags == r_b0.flags && r_b0.flags == r_fn.flags);
    assert(rel_cal_in.if_flag == r_b0.if_flag && r_b0.if_flag == r_fn.if_flag);
    assert(rel_cal_in.rip == r_b0.rip && r_b0.rip == r_fn.rip);
    assert(rel_cal_in.irq_handler_rip.is_none());
    assert(rel_cal_in.mem_readable == r_b0.mem_readable && r_b0.mem_readable == r_fn.mem_readable);
    assert(rel_cal_in.mem_writable == r_b0.mem_writable && r_b0.mem_writable == r_fn.mem_writable);
    assert(rel_cal_in.mem_sink == r_b0.mem_sink && r_b0.mem_sink == r_fn.mem_sink);
    assert(rel_cal_in.mem_dma == r_b0.mem_dma && r_b0.mem_dma == r_fn.mem_dma);
    assert(rel_cal_in.mem == r_b0.mem && r_b0.mem == r_fn.mem);
}

#[verifier::spinoff_prover]
proof fn lemma_simd_callee_entry_matches_ymm(
    callee: FuncCert<'_>,
    m3_callee: Option<M3FuncCert<'_>>,
    env_cal: PubEnv,
    s_m: SpecConcreteState,
)
    requires
        callee.uses_simd,
        callee.blocks@.len() > 0,
        callee.block_entry_ymms@.len() == callee.blocks@.len(),
        crate::symbolic::simd::spec_simd_entry_ymm_ok(callee.block_entry_ymms@[0].bytes@),
        s_m.regs.len() == 128,
        s_m.ymm.len() == 512,
    ensures
        crate::isa::simd::spec_rel_matches_ymm(
            spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee, 0, env_cal).ymm,
            s_m.ymm,
            spec_callee_param_env(callee, s_m),
        ),
{
    let y0 = callee.block_entry_ymms@[0].bytes@;
    let ry = crate::symbolic::simd::spec_instantiate_ymm(callee.blocks@[0].nodes@, y0, env_cal);
    let pe = spec_callee_param_env(callee, s_m);
    assert(spec_eff_m3_block_entry_rel(callee, callee.blocks@[0], m3_callee, 0, env_cal).ymm == Some(ry));
    assert forall|i: int| 0 <= i < 512 implies sec_byte_matches(#[trigger] ry[i], pe, s_m.ymm[i]) by {
        if 192 <= i && i < 512 && (i % 32) < 16 {
            let xs: int = ((i / 32) - 6) * 16 + (i % 32);
            assert(y0[i] == AbsByte::CallerXmm(xs as u8));
            assert(pe[128 + xs] == s_m.ymm[i]);
        } else {
            assert(y0[i] == AbsByte::Secret);
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub(crate) fn check_m3_term_call_callee_entry_exec(
    func: &FuncCert<'_>,
    callee: &FuncCert<'_>,
    m3_callee: Option<&M3FuncCert<'_>>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    post_push_core: &SymCoreState,
    caller_ovs: &[TrackedMemByte],
    post_push_ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    fallthrough: u64,
    cc: &CallCert<'_>,
    m3_cc: &M3CallCert<'_>,
    single_trace: bool,
) -> (ok: bool)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_m3_func_opt_wf(*callee, spec_m3_func_opt_of_ref(m3_callee)),
        spec_block_header_wf(*func, *block),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        post_push_core.rip == callee.entry_rip,
        spec_abs_regs_wf(post_push_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(post_push_core.flags, block.nodes@.len() as int),
        post_push_ov_len <= caller_ovs@.len(),
        spec_overrides_wf(caller_ovs@.subrange(0, post_push_ov_len as int), func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, caller_ovs@.subrange(0, post_push_ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, block.nodes@.len() as int),
        spec_no_param_ov_on_pub_ranges(
            caller_ovs@.subrange(0, post_push_ov_len as int),
            pub_ranges@.subrange(0, pr_len as int),
        ),
        cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
        cc.callee_node_map@.len() == (callee.entry_func_node_len as nat),
    ensures
        ok ==> (
            cc.region_binds@.len() == callee.regions@.len()
            && (forall|cr: int| 0 <= cr < cc.region_binds@.len() ==> (
                ((#[trigger] cc.region_binds@[cr]).caller_region_idx as int) < func.regions@.len()
                && (spec_region_is_writable(callee.regions@[cr].kind)
                    ==> spec_region_is_writable(func.regions@[cc.region_binds@[cr].caller_region_idx as int].kind))
            ))
            && (forall|env: PubEnv, cr: int|
                spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                    && #[trigger] spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && 0 <= cr < callee.regions@.len()
                ==> (
                    spec_callee_bind_geom_ok(
                        block.nodes@, func.regions@, callee.func_nodes@,
                        cc.callee_var_subst@,
                        #[trigger] callee.regions@[cr], cc.region_binds@[cr], env,
                    )
                    && spec_m3_callee_bind_default_ok(
                        block.nodes@, func.regions@, caller_ovs@.subrange(0, post_push_ov_len as int),
                        pub_ranges@.subrange(0, pr_len as int),
                        callee.func_nodes@, cc.callee_var_subst@,
                        callee.regions@[cr], cc.region_binds@[cr], env, single_trace,
                    )
                ))
            && spec_caller_invs_preserved_across_callee(
                *func, *callee, block.nodes@, block.steps@, rdata_base, rdata@, cc.callee_var_subst@,
            )
            && (forall|env_pp: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>,
                    s1_m: SpecConcreteState, s2_m: SpecConcreteState|
                #[trigger] trig_m3_call_entry(env_pp, param_env1, param_env2, s1_m, s2_m)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env_pp.pub_mem)
                    && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_pp)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env_pp)
                    && ({
                        let rel_pp_b = spec_instantiate_rel(
                            block.nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                            post_push_core.rip, caller_ovs@.subrange(0, post_push_ov_len as int), env_pp,
                        );
                        let rel_pp_w = spec_with_pub_ranges(
                            block.nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env_pp, rel_pp_b,
                        );
                        rel_matches(rel_pp_b, param_env1, s1_m)
                            && rel_matches(rel_pp_b, param_env2, s2_m)
                            && rel_matches(rel_pp_w, param_env1, s1_m)
                            && rel_matches(rel_pp_w, param_env2, s2_m)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_pp, s1_m)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_pp, s2_m)
                    })
                ==> ({
                    let env_cal_base = spec_subst_env(block.nodes@, cc.callee_var_subst@, env_pp);
                    let env_cal = PubEnv {
                        rw_pub_mem: s1_m.mem,
                        ..env_cal_base
                    };
                    spec_m3_term_call_entry_ok(
                        *callee, spec_m3_func_opt_of_ref(m3_callee), rdata_base, rdata@, env_pp.pub_mem, s1_m, s2_m, env_cal_base, env_cal, fallthrough,
                    )
                }))
        ),
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let cal_efn = callee.entry_func_node_len as usize;
    if callee.uses_simd {
        if let Some(mc) = m3_callee {
            if mc.entry_pub_ranges.len() > 0
                || (mc.blocks.len() > 0 && mc.blocks[0].entry_pub_ranges.len() > 0)
            {
                return false;
            }
        }
    }
    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
    }

    if !check_node_prefix_embedding(
        callee.func_nodes, cal_efn, callee.num_func_vars, nodes, num_vars, cc.callee_var_subst, cc.callee_node_map,
    ) {
        return false;
    }
    if !check_mapped_constraints_prefix_proven(
        callee.preconditions, callee.preconditions.len(), cal_efn, cc.callee_node_map, steps, cc.callee_precond_proofs,
    ) {
        return false;
    }

    let mapped_ret_n = cc.callee_node_map[callee.ret_addr_node as usize];
    if (cc.ret_addr_const_node as usize) >= nodes.len()
        || !sym_node_eq(nodes[cc.ret_addr_const_node as usize], SymNode::Const(fallthrough))
        || !check_step_proves_eq(steps, cc.ret_addr_eq_step, mapped_ret_n, cc.ret_addr_const_node)
    {
        return false;
    }

    if !check_sym_flags_embed_subsumes(
        callee.func_nodes, cal_efn, callee.num_func_vars, nodes, num_vars,
        cc.callee_var_subst, cc.callee_node_map, steps,
        callee.entry_core.flags, post_push_core.flags, cc.entry_flag_eq_steps,
    ) {
        return false;
    }
    if !check_callee_entry_regs(
        callee.func_nodes, cal_efn, callee.num_func_vars, nodes, num_vars,
        cc.callee_var_subst, cc.callee_node_map, steps,
        &callee.entry_core.regs, &post_push_core.regs, cc.entry_reg_eq_steps,
    ) {
        return false;
    }
    if !check_m3_all_callee_region_binds_exec(
        nodes, num_vars, func.regions, steps, rdata_base, rdata,
        callee.func_nodes, cal_efn, callee.num_func_vars, callee.regions,
        cc.callee_var_subst, cc.callee_node_map, cc.region_binds, m3_cc.region_pub_binds,
        fallthrough, caller_ovs, post_push_ov_len, pub_ranges, pr_len, single_trace,
    ) {
        return false;
    }
    if !check_callee_entry_overrides(
        callee.func_nodes, cal_efn, callee.num_func_vars, callee.regions, callee.entry_overrides,
        nodes, num_vars, func.regions, cc.callee_var_subst, cc.callee_node_map, steps,
        cc.region_binds, caller_ovs, post_push_ov_len, cc.entry_ov_eq_steps,
    ) {
        return false;
    }
    proof {
        assert(cc.callee_var_subst@.subrange(0, callee.num_func_vars as int) =~= cc.callee_var_subst@);
        assert(cc.callee_node_map@.subrange(0, cal_efn as int) =~= cc.callee_node_map@);
    }
    if let Some(mc) = m3_callee {
        if !check_m3_entry_range_binds_exec(
            func, callee, mc, nodes, num_vars, steps, rdata_base, rdata,
            post_push_core, caller_ovs, post_push_ov_len, pub_ranges, pr_len, cc, m3_cc.entry_range_binds,
        ) {
            return false;
        }
    } else if !m3_cc.entry_range_binds.is_empty() {
        return false;
    }
    if !check_call_region_invs_exec(
        func, callee, nodes, num_vars, steps, rdata_base, rdata, cc,
    ) {
        return false;
    }

    proof {
        let post_push_ovs = caller_ovs@.subrange(0, post_push_ov_len as int);
        let prs = pub_ranges@.subrange(0, pr_len as int);
        let csub = callee.func_nodes@.subrange(0, cal_efn as int);
        let vs_entry = cc.callee_var_subst@;
        assert(cc.callee_var_subst@.subrange(0, callee.num_func_vars as int) =~= vs_entry);
        let nm_entry = cc.callee_node_map@;
        assert(cc.callee_node_map@.subrange(0, cal_efn as int) =~= nm_entry);
        assert forall|i: int| 0 <= i < csub.len() implies #[trigger] callee.func_nodes@[i] == csub[i] by {};
        assert forall|j: int| 0 <= j < cal_efn as int implies
            (#[trigger] nm_entry[j] as nat) < nodes@.len()
            && spec_node_embed_step_ok(csub[j], j, nodes@, vs_entry, nm_entry)
        by {
            assert(csub[j] == callee.func_nodes@[j]);
        };

        assert forall|env_pp: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState|
            #[trigger] trig_m3_call_entry(env_pp, param_env1, param_env2, s1_m, s2_m)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env_pp.pub_mem)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_pp)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env_pp)
                && ({
                    let rel_pp_b = spec_instantiate_rel(
                        nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                        post_push_core.rip, post_push_ovs, env_pp,
                    );
                    let rel_pp_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env_pp, rel_pp_b);
                    rel_matches(rel_pp_b, param_env1, s1_m)
                        && rel_matches(rel_pp_b, param_env2, s2_m)
                        && rel_matches(rel_pp_w, param_env1, s1_m)
                        && rel_matches(rel_pp_w, param_env2, s2_m)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env_pp, s1_m)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env_pp, s2_m)
                })
            implies ({
                let env_cal_base = spec_subst_env(nodes@, vs_entry, env_pp);
                let env_cal = PubEnv {
                    rw_pub_mem: s1_m.mem,
                    ..env_cal_base
                };
                spec_m3_term_call_entry_ok(
                    *callee, spec_m3_func_opt_of_ref(m3_callee), rdata_base, rdata@, env_pp.pub_mem, s1_m, s2_m, env_cal_base, env_cal, fallthrough,
                )
            })
        by {
            let rel_pp_b = spec_instantiate_rel(
                nodes@, func.regions@, post_push_core.regs@, post_push_core.flags,
                post_push_core.rip, post_push_ovs, env_pp,
            );
            let env_cal_base = spec_subst_env(nodes@, vs_entry, env_pp);
            let env_cal = PubEnv {
                rw_pub_mem: s1_m.mem,
                ..env_cal_base
            };
            assert forall|ci: int| 0 <= ci < callee.preconditions@.len() implies
                #[trigger] spec_eval_constraint(callee.func_nodes@, callee.preconditions@[ci], env_cal)
            by {
                let pidx = cc.callee_precond_proofs@[ci] as int;
                assert(spec_eval_constraint(nodes@, steps@[pidx].out, env_pp));
                lemma_mapped_constraint_sound(
                    csub, cal_efn as nat, callee.num_func_vars as nat,
                    nodes@, num_vars as nat, vs_entry, nm_entry,
                    env_pp, callee.preconditions@[ci],
                );
                assert(spec_constraint_wf(callee.preconditions@[ci], cal_efn as int));
                lemma_constraints_prefix_env_invariant(
                    csub, callee.num_func_vars as nat, csub, callee.func_nodes@,
                    seq![callee.preconditions@[ci]], env_cal_base, env_cal,
                );
                assert(spec_eval_constraint(csub, seq![callee.preconditions@[ci]][0], env_cal_base));
            };
            assert(spec_all_constraints_hold(callee.func_nodes@, callee.preconditions@, env_cal));
            assert(spec_pub_mem_matches_rdata(rdata_base, rdata@, env_cal.pub_mem));
            assert(spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal));
            lemma_regions_prefix_env_invariant(
                csub, callee.num_func_vars as nat, callee.func_nodes@, callee.func_nodes@,
                callee.regions@, rdata_base, rdata@, env_cal, env_cal_base,
            );
            assert(spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata@, env_cal_base));
            if let Some(mc) = m3_callee { lemma_m3_func_entry_eq_block0_entry(*callee, *mc, rdata_base, rdata@, env_cal); } else { lemma_func_entry_eq_block0_entry(*callee, rdata_base, rdata@, env_cal); }

            lemma_node_embedding_sound(
                csub, cal_efn as nat, callee.num_func_vars as nat,
                nodes@, num_vars as nat, vs_entry, nm_entry,
                env_pp, callee.ret_addr_node as nat,
            );
            lemma_eval_node_prefix(csub, callee.func_nodes@, callee.ret_addr_node as nat, env_cal_base);
            lemma_eval_node_same_sym(callee.func_nodes@, callee.ret_addr_node as nat, env_cal, env_cal_base);
            lemma_eval_const_node(nodes@, cc.ret_addr_const_node as nat, fallthrough, env_pp);
            if mapped_ret_n != cc.ret_addr_const_node {
                assert(spec_eval_constraint(nodes@, steps@[cc.ret_addr_eq_step.unwrap() as int].out, env_pp));
            }
            assert(spec_eval_node(callee.func_nodes@, callee.ret_addr_node as nat, env_cal) == fallthrough);

            let rel_cal_in_b = spec_func_entry_rel(*callee, env_cal);
            let rel_cal_base_b = spec_func_entry_rel(*callee, env_cal_base);
            lemma_instantiate_rel_sync_core_and_perms(
                callee.func_nodes@, callee.regions@,
                callee.entry_core.regs@, callee.entry_core.flags, callee.entry_core.rip,
                callee.entry_core.regs@, callee.entry_core.flags, callee.entry_core.rip,
                callee.entry_overrides@, callee.entry_overrides@,
                env_cal, Map::empty(),
            );
            assert forall|i: int| 0 <= i < 128 implies #[trigger] rel_cal_in_b.regs[i] == rel_cal_base_b.regs[i] by {
                assert(spec_abs_byte_wf(callee.entry_core.regs@[i], cal_efn as int));
                if let AbsByte::PubExpr { node, .. } = callee.entry_core.regs@[i] {
                    lemma_eval_node_same_sym(callee.func_nodes@, node as nat, env_cal, env_cal_base);
                }
            };
            lemma_term_call_flags_same_sym(callee.func_nodes@, callee.entry_core.flags, env_cal, env_cal_base);
            assert forall|r: int| 0 <= r < callee.regions@.len() implies (
                spec_region_base(callee.func_nodes@, #[trigger] callee.regions@[r], env_cal)
                    == spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal_base)
                && spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal)
                    == spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal_base)
            ) by {
                lemma_eval_node_same_sym(callee.func_nodes@, callee.regions@[r].base_node as nat, env_cal, env_cal_base);
                lemma_eval_node_same_sym(callee.func_nodes@, callee.regions@[r].len_node as nat, env_cal, env_cal_base);
            };
            assert forall|a: u64|
                spec_region_addr_writable(callee.func_nodes@, callee.regions@, env_cal, a)
                    == spec_region_addr_writable(callee.func_nodes@, callee.regions@, env_cal_base, a)
            by {
                if spec_region_addr_writable(callee.func_nodes@, callee.regions@, env_cal, a) {
                    let r = choose|r: int| 0 <= r < callee.regions@.len() && spec_region_is_writable((#[trigger] callee.regions@[r]).kind) && spec_region_contains(spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal), spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal), a);
                    assert(spec_region_contains(spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal_base), spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal_base), a));
                }
                if spec_region_addr_writable(callee.func_nodes@, callee.regions@, env_cal_base, a) {
                    let r = choose|r: int| 0 <= r < callee.regions@.len() && spec_region_is_writable((#[trigger] callee.regions@[r]).kind) && spec_region_contains(spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal_base), spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal_base), a);
                    assert(spec_region_contains(spec_region_base(callee.func_nodes@, callee.regions@[r], env_cal), spec_region_len(callee.func_nodes@, callee.regions@[r], env_cal), a));
                }
            };
            assert(rel_cal_base_b.mem_writable =~= rel_cal_in_b.mem_writable);

            let rel_cal_in = spec_eff_m3_block_entry_rel(*callee, callee.blocks@[0], spec_m3_func_opt_of_ref(m3_callee), 0, env_cal);
            if callee.uses_simd {
                lemma_simd_callee_entry_rel_eq(*callee, spec_m3_func_opt_of_ref(m3_callee), rdata_base, rdata@, env_cal);
            }
            assert(rel_cal_in == (SpecRelState { irq_handler_rip: None, ..spec_eff_m3_func_entry_rel(*callee, spec_m3_func_opt_of_ref(m3_callee), env_cal) }));
            let c1_in = SpecConcreteState {
                mem_readable: rel_cal_in.mem_readable,
                mem_writable: rel_cal_in.mem_writable,
                mem_sink: rel_cal_in.mem_sink,
                ..s1_m
            };
            let c2_in = SpecConcreteState {
                mem_readable: rel_cal_in.mem_readable,
                mem_writable: rel_cal_in.mem_writable,
                mem_sink: rel_cal_in.mem_sink,
                ..s2_m
            };

            assert forall|a: u64| #[trigger] rel_cal_in.mem_readable[a] implies rel_pp_b.mem_readable[a] by {
                lemma_all_u64_contains(a);
                let cr = choose|cr: int| 0 <= cr < callee.regions@.len() && spec_region_contains(
                    spec_region_base(callee.func_nodes@, #[trigger] callee.regions@[cr], env_cal),
                    spec_region_len(callee.func_nodes@, callee.regions@[cr], env_cal),
                    a,
                );
                assert(spec_callee_bind_geom_ok(nodes@, func.regions@, callee.func_nodes@, vs_entry, callee.regions@[cr], cc.region_binds@[cr], env_pp));
                let hr = cc.region_binds@[cr].caller_region_idx as int;
                assert(spec_region_contains(
                    spec_region_base(nodes@, func.regions@[hr], env_pp),
                    spec_region_len(nodes@, func.regions@[hr], env_pp),
                    a,
                ));
            };
            assert forall|a: u64| #[trigger] rel_cal_in.mem_writable[a] implies (
                rel_pp_b.mem_writable[a] && rel_cal_in.mem_sink[a] == rel_pp_b.mem_sink[a]
            ) by {
                lemma_all_u64_contains(a);
                let cw = choose|cw: int| 0 <= cw < callee.regions@.len()
                    && spec_region_is_writable((#[trigger] callee.regions@[cw]).kind)
                    && spec_region_contains(
                        spec_region_base(callee.func_nodes@, callee.regions@[cw], env_cal),
                        spec_region_len(callee.func_nodes@, callee.regions@[cw], env_cal),
                        a,
                    );
                assert(spec_callee_bind_geom_ok(nodes@, func.regions@, callee.func_nodes@, vs_entry, callee.regions@[cw], cc.region_binds@[cw], env_pp));
                assert(spec_callee_region_kind_ok(callee.regions@[cw], func.regions@[cc.region_binds@[cw].caller_region_idx as int], cc.region_binds@[cw], fallthrough, post_push_ovs));
                let hw = cc.region_binds@[cw].caller_region_idx as int;
                assert(spec_region_is_writable(func.regions@[hw].kind));
                assert(spec_region_contains(
                    spec_region_base(nodes@, func.regions@[hw], env_pp),
                    spec_region_len(nodes@, func.regions@[hw], env_pp),
                    a,
                ));
                if rel_cal_in.mem_sink[a] {
                    let cs = choose|cs: int| 0 <= cs < callee.regions@.len()
                        && (#[trigger] callee.regions@[cs]).is_sink
                        && spec_region_contains(
                            spec_region_base(callee.func_nodes@, callee.regions@[cs], env_cal),
                            spec_region_len(callee.func_nodes@, callee.regions@[cs], env_cal),
                            a,
                        );
                    assert(spec_region_wf(callee.regions@[cs], cal_efn as int));
                    assert(callee.regions@[cs].kind == RegionKind::BufferRw);
                    if cs != cw {
                        assert(!spec_regions_may_overlap(callee.regions@[cs].kind, callee.regions@[cw].kind));
                        assert(spec_ranges_disjoint(
                            spec_region_base(callee.func_nodes@, callee.regions@[cs], env_cal),
                            spec_region_len(callee.func_nodes@, callee.regions@[cs], env_cal) as nat,
                            spec_region_base(callee.func_nodes@, callee.regions@[cw], env_cal),
                            spec_region_len(callee.func_nodes@, callee.regions@[cw], env_cal) as nat,
                        ));
                        assert(false);
                    }
                    assert(func.regions@[hw].is_sink);
                    assert(spec_region_addr_sink(nodes@, func.regions@, env_pp, a));
                }
                if rel_pp_b.mem_sink[a] {
                    let hs = choose|hs: int| 0 <= hs < func.regions@.len()
                        && (#[trigger] func.regions@[hs]).is_sink
                        && spec_region_contains(
                            spec_region_base(nodes@, func.regions@[hs], env_pp),
                            spec_region_len(nodes@, func.regions@[hs], env_pp),
                            a,
                        );
                    assert(spec_region_wf(func.regions@[hs], nodes@.len() as int));
                    assert(func.regions@[hs].kind == RegionKind::BufferRw);
                    if hs != hw {
                        assert(!spec_regions_may_overlap(func.regions@[hs].kind, func.regions@[hw].kind));
                        assert(spec_ranges_disjoint(
                            spec_region_base(nodes@, func.regions@[hs], env_pp),
                            spec_region_len(nodes@, func.regions@[hs], env_pp) as nat,
                            spec_region_base(nodes@, func.regions@[hw], env_pp),
                            spec_region_len(nodes@, func.regions@[hw], env_pp) as nat,
                        ));
                        assert(false);
                    }
                    assert(callee.regions@[cw].is_sink);
                    assert(spec_region_addr_sink(callee.func_nodes@, callee.regions@, env_cal, a));
                }
            };
            assert(spec_perm_substate(c1_in, s1_m));
            assert(spec_perm_substate(c2_in, s2_m));

            assert forall|a: u64| #[trigger] rel_cal_in.mem_readable[a] implies (
                c1_in.mem_dma[a] == rel_cal_in.mem_dma[a]
                && c2_in.mem_dma[a] == rel_cal_in.mem_dma[a]
                && sec_byte_matches(rel_cal_in.mem[a], spec_callee_param_env(*callee, s1_m), c1_in.mem[a])
                && sec_byte_matches(rel_cal_in.mem[a], spec_callee_param_env(*callee, s2_m), c2_in.mem[a])
            ) by {
                if m3_callee.is_none() {
                    reveal(spec_addr_in_pub_ranges);
                    assert(!spec_addr_in_pub_ranges(
                        callee.func_nodes@, callee.regions@,
                        spec_eff_m3_func_entry_prs(spec_m3_func_opt_of_ref(m3_callee)), env_cal, a,
                    ));
                }
                lemma_m3_term_call_entry_single_addr_matches(
                    nodes@, func.regions@, rdata_base, rdata@, *callee, spec_eff_m3_func_entry_prs(spec_m3_func_opt_of_ref(m3_callee)), vs_entry, cc.region_binds@,
                    fallthrough, *post_push_core, post_push_ovs, prs, env_pp, env_cal_base, env_cal,
                    param_env1, param_env2, s1_m, s2_m, a, single_trace,
                );
            };

            let pe_cal1 = spec_callee_param_env(*callee, s1_m);
            let pe_cal2 = spec_callee_param_env(*callee, s2_m);
            assert forall|i: int| 0 <= i < 128 implies (
                sec_byte_matches(#[trigger] rel_cal_in.regs[i], pe_cal1, c1_in.regs[i])
                && sec_byte_matches(rel_cal_in.regs[i], pe_cal2, c2_in.regs[i])
            ) by {
                assert(rel_cal_in.regs[i] == rel_cal_base_b.regs[i]);
                assert(sec_byte_matches(rel_pp_b.regs[i], param_env1, s1_m.regs[i]));
                assert(sec_byte_matches(rel_pp_b.regs[i], param_env2, s2_m.regs[i]));
            };
            if callee.uses_simd {
                lemma_simd_callee_entry_matches_ymm(*callee, spec_m3_func_opt_of_ref(m3_callee), env_cal, s1_m);
                lemma_simd_callee_entry_matches_ymm(*callee, spec_m3_func_opt_of_ref(m3_callee), env_cal, s2_m);
            }
            assert(rel_flags_subsumes(rel_cal_base_b.flags, rel_pp_b.flags));
            assert(sec_bit_subsumes(rel_cal_base_b.if_flag, rel_pp_b.if_flag));
            assert(rel_cal_in.flags == rel_cal_base_b.flags && rel_cal_in.if_flag == rel_cal_base_b.if_flag);
            assert(rel_matches(rel_cal_in, pe_cal1, c1_in));
            assert(rel_matches(rel_cal_in, pe_cal2, c2_in));

            assert(spec_func_region_invs_hold(*callee, env_cal_base, s1_m));
            assert(spec_func_region_invs_hold(*callee, env_cal_base, s2_m));
            lemma_region_invs_prefix_env_invariant(
                csub, callee.num_func_vars as nat, callee.func_nodes@, callee.func_nodes@,
                callee.regions@, callee.region_invs@, callee.precond_steps@, rdata_base, rdata@, env_cal_base, env_cal, s1_m,
            );
            lemma_region_invs_prefix_env_invariant(
                csub, callee.num_func_vars as nat, callee.func_nodes@, callee.func_nodes@,
                callee.regions@, callee.region_invs@, callee.precond_steps@, rdata_base, rdata@, env_cal_base, env_cal, s2_m,
            );
            assert forall|ci_i: int| 0 <= ci_i < callee.region_invs@.len() implies
                #[trigger] spec_single_region_inv_holds(callee.func_nodes@, callee.regions@, callee.region_invs@[ci_i], env_cal, c1_in)
            by {
                assert(spec_single_region_inv_holds(callee.func_nodes@, callee.regions@, callee.region_invs@[ci_i], env_cal, s1_m));
            };
            assert forall|ci_i: int| 0 <= ci_i < callee.region_invs@.len() implies
                #[trigger] spec_single_region_inv_holds(callee.func_nodes@, callee.regions@, callee.region_invs@[ci_i], env_cal, c2_in)
            by {
                assert(spec_single_region_inv_holds(callee.func_nodes@, callee.regions@, callee.region_invs@[ci_i], env_cal, s2_m));
            };
            assert(spec_func_region_invs_hold(*callee, env_cal, c1_in));
            assert(spec_func_region_invs_hold(*callee, env_cal, c2_in));
            assert(spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, c1_in));
            assert(spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, c2_in));
        };
    }
    true
}

} // verus!
