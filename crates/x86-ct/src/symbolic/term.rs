//! Unified non-Call, non-Rep terminator checkers (`Jmp`, `Jcc` incl. `single_trace`,
//! `Fallthrough`, `Ret`, `Iretq`, split `Hlt` `no_irq`/`irq`, and `Ud2`).

use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::exec::*;
use crate::symbolic::release::*;
use crate::symbolic::step::*;
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
pub(crate) fn check_term_jcc_single_trace(
    func: &FuncCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    inst: X86Inst,
    inst_len: u64,
    taken_edge: &Option<EdgeCert<'_>>,
    not_taken_edge: &Option<EdgeCert<'_>>,
) -> (ok: bool)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
    ensures
        ok ==> (
            matches!(inst, X86Inst::Jcc { .. })
            && (forall|env: PubEnv, param_env: Seq<u8>, ext: ExtStepInput, s_pre: SpecConcreteState|
                #![trigger
                    rel_matches(spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env), param_env, s_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                ]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                    && rel_matches(
                        spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env),
                        param_env,
                        s_pre,
                    )
                    && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                ==> (
                    eval_inst_ext_spec(inst, inst_len, ext, s_pre).is_some()
                    && ({
                        let s_post = eval_inst_ext_spec(inst, inst_len, ext, s_pre).unwrap().0;
                        exists|next_b: int, next_env: PubEnv|
                            0 <= next_b < func.blocks@.len()
                            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                            && spec_all_constraints_hold(
                                func.blocks@[next_b].nodes@,
                                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                                next_env,
                            )
                            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                            && #[trigger] rel_matches(spec_block_entry_rel(*func, func.blocks@[next_b], next_env), param_env, s_post)
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s_post)
                    })
                ))
        ),
{
    let X86Inst::Jcc { cc, target } = inst else { return false; };
    let (Some(te), Some(fe)) = (taken_edge, not_taken_edge) else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let taken_core = SymCoreState { rip: target, ..*core };
    let not_taken_core = SymCoreState { rip: fallthrough, ..*core };
    let empty_hyps: &[Constraint] = &[];
    if !check_edge_cert(func, rdata_base, rdata, nodes, num_vars, steps, None, empty_hyps, &taken_core, overrides, ov_len, te) {
        return false;
    }
    if !check_edge_cert(func, rdata_base, rdata, nodes, num_vars, steps, None, empty_hyps, &not_taken_core, overrides, ov_len, fe) {
        return false;
    }
    proof {
        reveal(eval_inst_ext_spec);
        reveal(eval_inst_raw_spec);
        reveal(eval_stack_branch_spec);
        let ovs = overrides@.subrange(0, ov_len as int);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        assert forall|env: PubEnv, param_env: Seq<u8>, ext: ExtStepInput, s_pre: SpecConcreteState|
            #![trigger
                rel_matches(spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env), param_env, s_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s_pre)
            ]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && rel_matches(
                    spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env),
                    param_env,
                    s_pre,
                )
                && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
            implies (
                eval_inst_ext_spec(inst, inst_len, ext, s_pre).is_some()
                && ({
                    let s_post = eval_inst_ext_spec(inst, inst_len, ext, s_pre).unwrap().0;
                    exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < func.blocks@.len()
                        && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                        && spec_all_constraints_hold(
                            func.blocks@[next_b].nodes@,
                            func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                        && #[trigger] rel_matches(spec_block_entry_rel(*func, func.blocks@[next_b], next_env), param_env, s_post)
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s_post)
                })
            )
        by {
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, env));
            let s_post = eval_inst_ext_spec(inst, inst_len, ext, s_pre).unwrap().0;
            let taken = spec_eval_cond(s_pre.flags, cc);
            let chosen_core = if taken { taken_core } else { not_taken_core };
            let chosen_edge = if taken { *te } else { *fe };
            let rel_ch = spec_instantiate_rel(nodes@, func.regions@, chosen_core.regs@, chosen_core.flags, chosen_core.rip, ovs, env);
            assert(rel_matches(rel_ch, param_env, s_post));
            let env_s = spec_sync_rw_pub_mem(env, rel_ch.mem);
            let nb = chosen_edge.target_block as int;
            let nenv = spec_canonical_block_env(*func, func.blocks@[nb], spec_subst_env(nodes@, chosen_edge.var_subst@, env_s));
            assert(rel_subsumes(spec_block_entry_rel(*func, func.blocks@[nb], nenv), rel_ch));
            lemma_rel_subsumes_matches(spec_block_entry_rel(*func, func.blocks@[nb], nenv), rel_ch, param_env, s_post);
            lemma_region_invs_hold_eq_mem(nodes@, func.regions@, func.region_invs@, env, s_post, s_pre);
            assert(spec_block_header_wf(*func, func.blocks@[nb]));
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, func.blocks@[nb].nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, nenv, s_post,
            );
            assert(rel_matches(spec_block_entry_rel(*func, func.blocks@[nb], nenv), param_env, s_post));
        };
    }
    true
}


// P4.5 `Iretq` and `Hlt` Terminator Checkers & Soundness Proofs
// ============================================================================

#[verifier::spinoff_prover]
#[verifier::rlimit(180)]
pub(crate) fn check_term_iretq(
    func: &FuncCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    inst: X86Inst,
    inst_len: u64,
    ic: &IretqCert<'_>,
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        nodes@.len() <= 65535,
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
    ensures
        ok ==> forall|env: PubEnv|
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            ==> ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                );
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && #[trigger] spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && spec_isr_frame_inv_holds(*func, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> rel_matches(spec_func_exit_rel(*func, exit_env), param_env, s_post)
                                        && spec_func_region_invs_hold(*func, exit_env, s_post))
                    })
            }),
{
    if !matches!(inst, X86Inst::Iretq) {
        return false;
    }
    let Some(fr) = func.isr_frame_region else {
        return false;
    };
    let efn_len = func.entry_func_node_len as usize;
    let fn_len = func.func_nodes.len();
    if func.num_exit_vars != func.num_func_vars || efn_len != fn_len {
        return false;
    }
    proof {
        lemma_regions_wf_monotone(func.regions@, efn_len as int, nodes@.len() as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@,
            func.func_nodes@.subrange(0, efn_len as int),
            func.precond_steps@, nodes@,
        );
    }
    let f_reg = func.regions[fr as usize];
    if ic.rsp_hint.node != f_reg.base_node {
        return false;
    }
    let aw_rsp = read_reg_abs_exec(&core.regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, ic.rsp_hint) {
        return false;
    }
    if (ic.cs_const_node as usize) >= nodes.len()
        || !sym_node_eq(nodes[ic.cs_const_node as usize], SymNode::Const(KERNEL_CS_SEL))
        || (ic.ss_const_node as usize) >= nodes.len()
        || !sym_node_eq(nodes[ic.ss_const_node as usize], SymNode::Const(KERNEL_SS_SEL))
    {
        return false;
    }
    if (ic.frame_rip_mem.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(steps, ic.frame_rip_mem.addr_eq_step, ic.rsp_hint.node, ic.frame_rip_mem.addr_node)
        || !check_node_is_offset64(nodes, num_vars, steps, ic.rsp_hint.node, 8u64, ic.frame_cs_mem.raw_addr_node, ic.frame_cs_mem.addr_node, ic.frame_cs_mem.addr_eq_step)
        || !check_node_is_offset64(nodes, num_vars, steps, ic.rsp_hint.node, 16u64, ic.frame_rflags_mem.raw_addr_node, ic.frame_rflags_mem.addr_node, ic.frame_rflags_mem.addr_eq_step)
        || !check_node_is_offset64(nodes, num_vars, steps, ic.rsp_hint.node, 24u64, ic.frame_rsp_mem.raw_addr_node, ic.frame_rsp_mem.addr_node, ic.frame_rsp_mem.addr_eq_step)
        || !check_node_is_offset64(nodes, num_vars, steps, ic.rsp_hint.node, 32u64, ic.frame_ss_mem.raw_addr_node, ic.frame_ss_mem.addr_node, ic.frame_ss_mem.addr_eq_step)
    {
        return false;
    }
    if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, steps, Width::W64, &ic.frame_rip_mem)
        || !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, steps, Width::W64, &ic.frame_cs_mem)
        || !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, steps, Width::W64, &ic.frame_rflags_mem)
        || !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, steps, Width::W64, &ic.frame_rsp_mem)
        || !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, steps, Width::W64, &ic.frame_ss_mem)
    {
        return false;
    }
    let empty_fv: &[FreshVarDecl] = &[];
    let dummy_bctx = StepBlockCtx {
        num_entry_vars: num_vars,
        fresh_vars: empty_fv,
        region_invs: func.region_invs,
    };
    let mut dummy_cv: u16 = num_vars;
    let mut ret_bound: Option<FreshLoadBind> = None;
    let Some(aw_rip) = read_mem_abs_exec(
        nodes, num_vars, func.regions, steps, rdata_base, rdata, overrides, ov_len,
        dummy_bctx, &mut dummy_cv, &mut ret_bound, Width::W64, &ic.frame_rip_mem,
    ) else { return false; };
    if ret_bound.is_some() { return false; }

    let Some(aw_cs) = read_mem_abs_exec(
        nodes, num_vars, func.regions, steps, rdata_base, rdata, overrides, ov_len,
        dummy_bctx, &mut dummy_cv, &mut ret_bound, Width::W64, &ic.frame_cs_mem,
    ) else { return false; };
    if ret_bound.is_some() { return false; }

    let Some(_aw_rf) = read_mem_abs_exec(
        nodes, num_vars, func.regions, steps, rdata_base, rdata, overrides, ov_len,
        dummy_bctx, &mut dummy_cv, &mut ret_bound, Width::W64, &ic.frame_rflags_mem,
    ) else { return false; };
    if ret_bound.is_some() { return false; }

    let Some(aw_new_rsp) = read_mem_abs_exec(
        nodes, num_vars, func.regions, steps, rdata_base, rdata, overrides, ov_len,
        dummy_bctx, &mut dummy_cv, &mut ret_bound, Width::W64, &ic.frame_rsp_mem,
    ) else { return false; };
    if ret_bound.is_some() { return false; }

    let Some(aw_ss) = read_mem_abs_exec(
        nodes, num_vars, func.regions, steps, rdata_base, rdata, overrides, ov_len,
        dummy_bctx, &mut dummy_cv, &mut ret_bound, Width::W64, &ic.frame_ss_mem,
    ) else { return false; };
    if ret_bound.is_some() { return false; }

    if !check_word_pub_masked(nodes, num_vars, steps, aw_rip, Width::W64, PubOpHint { node: func.ret_addr_node, eq_step: ic.rip_val_eq_step })
        || !check_word_pub_masked(nodes, num_vars, steps, aw_cs, Width::W64, PubOpHint { node: ic.cs_const_node, eq_step: ic.cs_val_eq_step })
        || !check_word_pub_masked(nodes, num_vars, steps, aw_new_rsp, Width::W64, ic.new_rsp_hint)
        || !check_word_pub_masked(nodes, num_vars, steps, aw_ss, Width::W64, PubOpHint { node: ic.ss_const_node, eq_step: ic.ss_val_eq_step })
    {
        return false;
    }

    let mut post_regs = core.regs;
    let new_rsp_aw = word_from_node_abs(ic.new_rsp_hint.node, nodes.len());
    write_reg_abs_exec(&mut post_regs, 4, Width::W64, true, new_rsp_aw, Ghost(nodes@.len() as int));
    let post_flags = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(true),
    };

    if ic.exit_ov_eq_steps.len() != func.exit_overrides.len()
        || ic.exit_postcond_proofs.len() != func.postconditions.len()
    {
        return false;
    }
    let mut pci: usize = 0;
    while pci < func.postconditions.len()
        invariant
            0 <= pci <= func.postconditions@.len(),
            ic.exit_postcond_proofs@.len() == func.postconditions@.len(),
            forall|k: int| 0 <= k < pci ==> {
                let pidx = #[trigger] ic.exit_postcond_proofs@[k] as int;
                0 <= pidx < steps@.len() && steps@[pidx].out == func.postconditions@[k]
            },
        decreases func.postconditions@.len() - pci,
    {
        let pidx = ic.exit_postcond_proofs[pci] as usize;
        if pidx >= steps.len() || !constraint_eq_exec(steps[pidx].out, func.postconditions[pci]) {
            return false;
        }
        pci += 1;
    }
    if !check_exit_flags_prefix_subsumes(func.func_nodes, nodes, num_vars, steps, func.exit_core.flags, post_flags, ic.exit_flag_eq_steps)
        || !check_exit_regs_prefix_subsumes(func.func_nodes, nodes, num_vars, steps, &func.exit_core.regs, &post_regs, ic.exit_reg_eq_steps)
        || !check_exit_ovs_prefix_subsumes(func.func_nodes, nodes, num_vars, steps, func.regions.len(), func.exit_overrides, overrides, ov_len, ic.exit_ov_eq_steps)
    {
        return false;
    }

    proof {
        reveal(spec_step_inst_ct);
        reveal(spec_step_iret_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_iret_obs_ct);
        assert(func.func_nodes@.subrange(0, efn_len as int) =~= func.func_nodes@);
        assert forall|env: PubEnv|
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                );
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && #[trigger] spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && spec_isr_frame_inv_holds(*func, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> rel_matches(spec_func_exit_rel(*func, exit_env), param_env, s_post)
                                        && spec_func_region_invs_hold(*func, exit_env, s_post))
                    })
            })
        by {
            let ovs = overrides@.subrange(0, ov_len as int);
            let rel_pre = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            let _ = spec_instantiate_word(nodes@, aw_rsp, env);
            let vrsp = spec_eval_node(nodes@, ic.rsp_hint.node as nat, env);
            assert(spec_region_wf(func.regions@[fr as int], fn_len as int));
            lemma_eval_node_prefix(func.func_nodes@, nodes@, f_reg.base_node as nat, env);
            assert(nodes@[f_reg.len_node as int] == func.func_nodes@[f_reg.len_node as int]);
            lemma_eval_const_node(nodes@, f_reg.len_node as nat, 40u64, env);
            assert(spec_region_base(nodes@, func.regions@[fr as int], env) == vrsp);
            assert(spec_region_len(nodes@, func.regions@[fr as int], env) == 40u64);
            assert((vrsp as int) + 40 <= (u64::MAX as int) + 1);

            if ic.rsp_hint.node != ic.frame_rip_mem.addr_node {
                assert(spec_eval_constraint(nodes@, steps@[ic.frame_rip_mem.addr_eq_step.unwrap() as int].out, env));
            }
            let ea0 = spec_eval_node(nodes@, ic.frame_rip_mem.addr_node as nat, env);
            let ea8 = spec_eval_node(nodes@, ic.frame_cs_mem.addr_node as nat, env);
            let ea16 = spec_eval_node(nodes@, ic.frame_rflags_mem.addr_node as nat, env);
            let ea24 = spec_eval_node(nodes@, ic.frame_rsp_mem.addr_node as nat, env);
            let ea32 = spec_eval_node(nodes@, ic.frame_ss_mem.addr_node as nat, env);
            assert(ea0 == vrsp);
            assert(ea8 == (vrsp + 8) as u64);
            assert(ea16 == (vrsp + 16) as u64);
            assert(ea24 == (vrsp + 24) as u64);
            assert(ea32 == (vrsp + 32) as u64);

            let sw_rip_ex = spec_read_mem_rel(rel_pre, vrsp, Width::W64).unwrap();
            let sw_cs_ex = spec_read_mem_rel(rel_pre, (vrsp + 8) as u64, Width::W64).unwrap();
            let _sw_rf_ex = spec_read_mem_rel(rel_pre, (vrsp + 16) as u64, Width::W64).unwrap();
            let sw_rsp_ex = spec_read_mem_rel(rel_pre, (vrsp + 24) as u64, Width::W64).unwrap();
            let sw_ss_ex = spec_read_mem_rel(rel_pre, (vrsp + 32) as u64, Width::W64).unwrap();

            let sw_rip_abs = spec_instantiate_word(nodes@, aw_rip, env);
            let sw_cs_abs = spec_instantiate_word(nodes@, aw_cs, env);
            let sw_rsp_abs = spec_instantiate_word(nodes@, aw_new_rsp, env);
            let sw_ss_abs = spec_instantiate_word(nodes@, aw_ss, env);

            let ret_v = spec_eval_node(nodes@, func.ret_addr_node as nat, env);
            let new_rsp = spec_eval_node(nodes@, ic.new_rsp_hint.node as nat, env);
            lemma_eval_const_node(nodes@, ic.cs_const_node as nat, KERNEL_CS_SEL, env);
            lemma_eval_const_node(nodes@, ic.ss_const_node as nat, KERNEL_SS_SEL, env);
            assert(spec_word_to_public(sw_rip_abs, Width::W64) == Some(ret_v));
            assert(spec_word_to_public(sw_cs_abs, Width::W64) == Some(KERNEL_CS_SEL));
            assert(spec_word_to_public(sw_rsp_abs, Width::W64) == Some(new_rsp));
            assert(spec_word_to_public(sw_ss_abs, Width::W64) == Some(KERNEL_SS_SEL));

            reveal(spec_word_to_public);
            assert forall|k: int| 0 <= k < 8 implies sw_rip_ex.bytes@[k] == sw_rip_abs.bytes@[k] by {
                assert(sec_byte_subsumes(sw_rip_abs.bytes@[k], sw_rip_ex.bytes@[k]));
                assert(sw_rip_abs.bytes@[k] != SecByte::Secret);
            };
            assert(sw_rip_ex.bytes@ =~= sw_rip_abs.bytes@);
            assert(sw_rip_ex.bytes == sw_rip_abs.bytes);
            assert(sw_rip_ex == sw_rip_abs);

            assert forall|k: int| 0 <= k < 8 implies sw_cs_ex.bytes@[k] == sw_cs_abs.bytes@[k] by {
                assert(sec_byte_subsumes(sw_cs_abs.bytes@[k], sw_cs_ex.bytes@[k]));
                assert(sw_cs_abs.bytes@[k] != SecByte::Secret);
            };
            assert(sw_cs_ex.bytes@ =~= sw_cs_abs.bytes@);
            assert(sw_cs_ex.bytes == sw_cs_abs.bytes);
            assert(sw_cs_ex == sw_cs_abs);

            assert forall|k: int| 0 <= k < 8 implies sw_rsp_ex.bytes@[k] == sw_rsp_abs.bytes@[k] by {
                assert(sec_byte_subsumes(sw_rsp_abs.bytes@[k], sw_rsp_ex.bytes@[k]));
                assert(sw_rsp_abs.bytes@[k] != SecByte::Secret);
            };
            assert(sw_rsp_ex.bytes@ =~= sw_rsp_abs.bytes@);
            assert(sw_rsp_ex.bytes == sw_rsp_abs.bytes);
            assert(sw_rsp_ex == sw_rsp_abs);

            assert forall|k: int| 0 <= k < 8 implies sw_ss_ex.bytes@[k] == sw_ss_abs.bytes@[k] by {
                assert(sec_byte_subsumes(sw_ss_abs.bytes@[k], sw_ss_ex.bytes@[k]));
                assert(sw_ss_abs.bytes@[k] != SecByte::Secret);
            };
            assert(sw_ss_ex.bytes@ =~= sw_ss_abs.bytes@);
            assert(sw_ss_ex.bytes == sw_ss_abs.bytes);
            assert(sw_ss_ex == sw_ss_abs);

            lemma_eval_node_prefix(func.func_nodes@, nodes@, func.ret_addr_node as nat, env);
            let ret_v_fn = spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env);
            assert(ret_v == ret_v_fn);

            let _ = spec_instantiate_word(nodes@, new_rsp_aw, env);
            let rel_stepped = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
            assert(rel_stepped.rip == ret_v_fn);
            let rel_refined = SpecRelState {
                flags: RelFlags { df: SecBit::Public(false), ..rel_stepped.flags },
                if_flag: SecBit::Public(true),
                ..rel_stepped
            };
            let rel_post_sym = spec_instantiate_rel(
                nodes@, func.regions@, post_regs@, post_flags, ret_v_fn, ovs, env,
            );
            assert(rel_subsumes(rel_post_sym, rel_refined));

            let env_s = spec_sync_rw_pub_mem(env, rel_stepped.mem);
            lemma_sync_rw_pub_mem_unchanged(
                nodes@, func.regions@, post_regs@, post_flags, ret_v_fn,
                post_regs@, post_flags, ret_v_fn, ovs, env,
            );
            lemma_constraints_and_steps_same_sym(nodes@, Seq::empty(), steps@, env_s, env);
            lemma_regions_prefix_env_invariant(
                func.func_nodes@, func.num_func_vars as nat, nodes@, nodes@,
                func.regions@, rdata_base, rdata@, env_s, env,
            );
            assert forall|ci: int| 0 <= ci < func.postconditions@.len() implies
                #[trigger] spec_eval_constraint(func.func_nodes@, func.postconditions@[ci], env_s)
            by {
                let pidx = ic.exit_postcond_proofs@[ci] as int;
                assert(spec_eval_constraint(nodes@, steps@[pidx].out, env_s));
                lemma_constraints_prefix_env_invariant(
                    func.func_nodes@, func.num_exit_vars as nat, nodes@, func.func_nodes@,
                    seq![func.postconditions@[ci]], env_s, env_s,
                );
                assert(spec_eval_constraint(func.func_nodes@, seq![func.postconditions@[ci]][0], env_s)
                    == spec_eval_constraint(nodes@, seq![func.postconditions@[ci]][0], env_s));
            };
            assert forall|a: u64| match spec_instantiate_rel(
                nodes@, func.regions@, post_regs@, post_flags, ret_v_fn, ovs, env_s,
            ).mem[a] {
                SecByte::Public(v) => #[trigger] env_s.rw_pub_mem[a] == v,
                _ => true,
            } by {
                lemma_all_u64_contains(a);
            };
            lemma_shared_func_rel_subsumes(
                func.func_nodes@, func.num_func_vars as nat, func.func_nodes@, nodes@,
                func.regions@, rdata_base, rdata@,
                func.exit_core.regs@, func.exit_core.flags,
                post_regs@, post_flags, ret_v_fn,
                func.exit_overrides@, ovs, env_s, env_s,
            );
            lemma_eval_node_same_sym(func.func_nodes@, func.ret_addr_node as nat, env_s, env);
            assert(spec_instantiate_rel(nodes@, func.regions@, post_regs@, post_flags, ret_v_fn, ovs, env_s) == rel_post_sym);
            let rel_exit = spec_func_exit_rel(*func, env_s);
            assert(rel_subsumes(rel_exit, rel_post_sym));
            lemma_no_mem_write_preserves_invs(
                nodes@, func.regions@, func.region_invs@, env, env_s, rel_pre, rel_stepped, inst, inst_len,
            );

            assert forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_stepped, param_env, s_post)]
                spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                    && spec_isr_frame_inv_holds(*func, env, s_pre)
                    && rel_matches(rel_pre, param_env, s_pre)
                    && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                        == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                    && rel_matches(rel_stepped, param_env, s_post)
                implies rel_matches(rel_exit, param_env, s_post)
                    && spec_func_region_invs_hold(*func, env_s, s_post)
            by {
                lemma_read_reg_rel_sound(rel_pre, param_env, s_pre, 4u8, Width::W64, true);
                assert(spec_read_reg_concrete(s_pre.regs, 4u8, Width::W64, true) == vrsp);
                reveal(eval_inst_ext_spec);
                reveal(eval_hlt_iret_spec);
                reveal(spec_read_mem_concrete);
                let new_rflags = spec_read_mem_concrete(s_pre, (vrsp + 16) as u64, Width::W64).unwrap();
                assert(new_rflags == spec_post_mem_word_concrete(s_pre.mem, (vrsp + 16) as u64, Width::W64));
                assert((new_rflags & 0x0600u64) == 0x0200u64);
                lemma_unpack_rflags_if1_df0_mask(new_rflags);
                assert(!s_post.flags.df && s_post.if_flag);
                assert(rel_matches(rel_refined, param_env, s_post));
                lemma_rel_subsumes_matches(rel_post_sym, rel_refined, param_env, s_post);
                lemma_rel_subsumes_matches(rel_exit, rel_post_sym, param_env, s_post);
                assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env_s, s_post));
                lemma_region_invs_prefix_env_invariant(
                    func.func_nodes@, func.num_func_vars as nat, nodes@, func.func_nodes@,
                    func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env_s, env_s, s_post,
                );
            };
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, env_s, env));
        };
    }
    true
}


pub(crate) proof fn lemma_hlt_bitvec_helpers(x: u64, d: u64, v: u64)
    ensures
        x >= 55u64 ==> (
            (x & !0xfu64) <= x
            && sub(x, 15u64) <= (x & !0xfu64)
            && (x & !0xfu64) >= 40u64
        ),
        x >= d ==> x.wrapping_add(0u64.wrapping_sub(d)) == sub(x, d),
        spec_pack_u64(
            spec_extract_byte(v, 0), spec_extract_byte(v, 1),
            spec_extract_byte(v, 2), spec_extract_byte(v, 3),
            spec_extract_byte(v, 4), spec_extract_byte(v, 5),
            spec_extract_byte(v, 6), spec_extract_byte(v, 7),
        ) == v,
{
    if x >= 55u64 {
        assert((x & !0xfu64) <= x && sub(x, 15u64) <= (x & !0xfu64) && (x & !0xfu64) >= 40u64)
            by (bit_vector)
            requires x >= 55u64;
    }
    if x >= d {
        assert(add(x, sub(0u64, d)) == sub(x, d))
            by (bit_vector)
            requires x >= d;
    }
    let b0 = spec_extract_byte(v, 0);
    let b1 = spec_extract_byte(v, 1);
    let b2 = spec_extract_byte(v, 2);
    let b3 = spec_extract_byte(v, 3);
    let b4 = spec_extract_byte(v, 4);
    let b5 = spec_extract_byte(v, 5);
    let b6 = spec_extract_byte(v, 6);
    let b7 = spec_extract_byte(v, 7);
    assert((
        (b0 as u64)
        | ((b1 as u64) << 8u64)
        | ((b2 as u64) << 16u64)
        | ((b3 as u64) << 24u64)
        | ((b4 as u64) << 32u64)
        | ((b5 as u64) << 40u64)
        | ((b6 as u64) << 48u64)
        | ((b7 as u64) << 56u64)
    ) == v)
        by (bit_vector)
        requires
            b0 == ((v & 0xffu64) as u8),
            b1 == (((v >> 8u64) & 0xffu64) as u8),
            b2 == (((v >> 16u64) & 0xffu64) as u8),
            b3 == (((v >> 24u64) & 0xffu64) as u8),
            b4 == (((v >> 32u64) & 0xffu64) as u8),
            b5 == (((v >> 40u64) & 0xffu64) as u8),
            b6 == (((v >> 48u64) & 0xffu64) as u8),
            b7 == (((v >> 56u64) & 0xffu64) as u8);
}


proof fn lemma_eval_isr_low_node(
    nodes: Seq<SymNode>,
    frame_rsp: u64,
    scr: u64,
    env_isr: PubEnv,
)
    requires
        nodes.len() == 8,
        nodes[1] == SymNode::Var(1),
        nodes[4] == (SymNode::AddrVal {
            base: Some(1),
            index: None,
            scale: 1,
            disp: 0u64.wrapping_sub(scr),
            mask: u64::MAX,
        }),
        env_isr.vars.len() == 3,
        env_isr.vars[1] == frame_rsp,
        frame_rsp >= scr,
    ensures
        spec_eval_node(nodes, 4nat, env_isr) == sub(frame_rsp, scr),
{
    assert((frame_rsp.wrapping_add(0u64).wrapping_add(0u64.wrapping_sub(scr)) & u64::MAX) == sub(frame_rsp, scr))
        by (bit_vector)
        requires frame_rsp >= scr;
    lemma_eval_var_node(nodes, 1nat, 1u16, env_isr);
    reveal(spec_eval_node);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(110)]
proof fn lemma_deliver_hlt_interrupt_props(
    s: SpecConcreteState,
    inst_len: u64,
    ext: ExtStepInput,
    s_m: SpecConcreteState,
    obs: SpecObs,
)
    requires
        s.regs.len() == 128,
        s.if_flag,
        ext.irq_deliver,
        eval_inst_ext_spec(X86Inst::Hlt, inst_len, ext, s) == Some((s_m, obs)),
    ensures
        ({
            let fallthrough = s.rip.wrapping_add(inst_len);
            let old_rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
            let frame_rsp = sub(old_rsp & !0xfu64, 40u64);
            let rf = spec_pack_rflags(s.flags, true);
            s_m.regs.len() == 128
                && s_m.ymm == s.ymm
                && s_m.rip == s.irq_handler_rip
                && !s_m.if_flag
                && s_m.flags == s.flags
                && s_m.irq_handler_rip == s.irq_handler_rip
                && s_m.mem_readable == s.mem_readable
                && s_m.mem_writable == s.mem_writable
                && s_m.mem_sink == s.mem_sink
                && s_m.mem_dma == s.mem_dma
                && (forall|i: int| 0 <= i < 128 ==> #[trigger] s_m.regs[i] == (
                    if 32 <= i && i < 40 { spec_extract_byte(frame_rsp, i - 32) } else { s.regs[i] }
                ))
                && (forall|a: u64| !((frame_rsp as int) <= (a as int) && (a as int) < (frame_rsp as int) + 40) ==>
                    #[trigger] s_m.mem[a] == s.mem[a])
                && (forall|k: int| 0 <= k < 8 ==> #[trigger] s_m.mem[(frame_rsp + k) as u64] == spec_extract_byte(fallthrough, k))
                && (forall|k: int| 0 <= k < 8 ==> #[trigger] s_m.mem[(frame_rsp + (8 + k)) as u64] == spec_extract_byte(KERNEL_CS_SEL, k))
                && (forall|k: int| 0 <= k < 8 ==> #[trigger] s_m.mem[(frame_rsp + (16 + k)) as u64] == spec_extract_byte(rf, k))
                && (forall|k: int| 0 <= k < 8 ==> #[trigger] s_m.mem[(frame_rsp + (24 + k)) as u64] == spec_extract_byte(old_rsp, k))
                && (forall|k: int| 0 <= k < 8 ==> #[trigger] s_m.mem[(frame_rsp + (32 + k)) as u64] == spec_extract_byte(KERNEL_SS_SEL, k))
                && spec_post_mem_word_concrete(s_m.mem, (frame_rsp + 16) as u64, Width::W64) == rf
        }),
{
    reveal(eval_inst_ext_spec);
    reveal(eval_hlt_iret_spec);
    reveal(spec_write_mem_concrete);
    reveal(spec_write_reg_concrete);
    let fallthrough = s.rip.wrapping_add(inst_len);
    let old_rsp = spec_read_reg_concrete(s.regs, 4u8, Width::W64, true);
    let frame_rsp = sub(old_rsp & !0xfu64, 40u64);
    let rf = spec_pack_rflags(s.flags, true);
    assert((frame_rsp as int) + 40 <= (u64::MAX as int) + 1);
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[(frame_rsp + k) as u64] by {};
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[((frame_rsp + 8) as u64 + k) as u64] by {
        assert(((frame_rsp + 8) as u64 + k) as u64 == (frame_rsp + (8 + k)) as u64);
        assert(s.mem_writable[(frame_rsp + (8 + k)) as u64]);
    };
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[((frame_rsp + 16) as u64 + k) as u64] by {
        assert(((frame_rsp + 16) as u64 + k) as u64 == (frame_rsp + (16 + k)) as u64);
        assert(s.mem_writable[(frame_rsp + (16 + k)) as u64]);
    };
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[((frame_rsp + 24) as u64 + k) as u64] by {
        assert(((frame_rsp + 24) as u64 + k) as u64 == (frame_rsp + (24 + k)) as u64);
        assert(s.mem_writable[(frame_rsp + (24 + k)) as u64]);
    };
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s.mem_writable[((frame_rsp + 32) as u64 + k) as u64] by {
        assert(((frame_rsp + 32) as u64 + k) as u64 == (frame_rsp + (32 + k)) as u64);
        assert(s.mem_writable[(frame_rsp + (32 + k)) as u64]);
    };
    let m0 = spec_write_mem_concrete(s, frame_rsp, Width::W64, fallthrough).unwrap();
    let s0 = SpecConcreteState { mem: m0, ..s };
    let m1 = spec_write_mem_concrete(s0, (frame_rsp + 8) as u64, Width::W64, KERNEL_CS_SEL).unwrap();
    let s1 = SpecConcreteState { mem: m1, ..s0 };
    let m2 = spec_write_mem_concrete(s1, (frame_rsp + 16) as u64, Width::W64, rf).unwrap();
    let s2 = SpecConcreteState { mem: m2, ..s1 };
    let m3 = spec_write_mem_concrete(s2, (frame_rsp + 24) as u64, Width::W64, old_rsp).unwrap();
    let s3 = SpecConcreteState { mem: m3, ..s2 };
    let m4 = spec_write_mem_concrete(s3, (frame_rsp + 32) as u64, Width::W64, KERNEL_SS_SEL).unwrap();
    assert(s_m.mem == m4);

    assert forall|k: int| 0 <= k < 8 implies #[trigger] s_m.mem[(frame_rsp + k) as u64] == spec_extract_byte(fallthrough, k) by {
        let a = (frame_rsp + k) as u64;
        assert((a as int) == (frame_rsp as int) + k);
        assert(m4[a] == m3[a]);
        assert(m3[a] == m2[a]);
        assert(m2[a] == m1[a]);
        assert(m1[a] == m0[a]);
        if k == 0 {
            assert(a == frame_rsp);
        }
    };
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s_m.mem[(frame_rsp + (8 + k)) as u64] == spec_extract_byte(KERNEL_CS_SEL, k) by {
        let a = (frame_rsp + (8 + k)) as u64;
        assert((a as int) == (frame_rsp as int) + 8 + k);
        assert(m4[a] == m3[a]);
        assert(m3[a] == m2[a]);
        assert(m2[a] == m1[a]);
        if k == 0 {
            assert(a == (frame_rsp + 8) as u64);
        } else {
            assert(a == ((frame_rsp + 8) as u64 + k) as u64);
        }
    };
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s_m.mem[(frame_rsp + (16 + k)) as u64] == spec_extract_byte(rf, k) by {
        let a = (frame_rsp + (16 + k)) as u64;
        assert((a as int) == (frame_rsp as int) + 16 + k);
        assert(m4[a] == m3[a]);
        assert(m3[a] == m2[a]);
        if k == 0 {
            assert(a == (frame_rsp + 16) as u64);
        } else {
            assert(a == ((frame_rsp + 16) as u64 + k) as u64);
        }
    };
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s_m.mem[(frame_rsp + (24 + k)) as u64] == spec_extract_byte(old_rsp, k) by {
        let a = (frame_rsp + (24 + k)) as u64;
        assert((a as int) == (frame_rsp as int) + 24 + k);
        assert(m4[a] == m3[a]);
        if k == 0 {
            assert(a == (frame_rsp + 24) as u64);
        } else {
            assert(a == ((frame_rsp + 24) as u64 + k) as u64);
        }
    };
    assert forall|k: int| 0 <= k < 8 implies #[trigger] s_m.mem[(frame_rsp + (32 + k)) as u64] == spec_extract_byte(KERNEL_SS_SEL, k) by {
        let a = (frame_rsp + (32 + k)) as u64;
        assert((a as int) == (frame_rsp as int) + 32 + k);
        if k == 0 {
            assert(a == (frame_rsp + 32) as u64);
        } else {
            assert(a == ((frame_rsp + 32) as u64 + k) as u64);
        }
    };
    let ea16 = (frame_rsp + 16) as u64;
    assert(ea16 == (frame_rsp + (16 + 0)) as u64 && s_m.mem[(frame_rsp + (16 + 0)) as u64] == spec_extract_byte(rf, 0));
    assert((ea16 + 1) as u64 == (frame_rsp + (16 + 1)) as u64 && s_m.mem[(frame_rsp + (16 + 1)) as u64] == spec_extract_byte(rf, 1));
    assert((ea16 + 2) as u64 == (frame_rsp + (16 + 2)) as u64 && s_m.mem[(frame_rsp + (16 + 2)) as u64] == spec_extract_byte(rf, 2));
    assert((ea16 + 3) as u64 == (frame_rsp + (16 + 3)) as u64 && s_m.mem[(frame_rsp + (16 + 3)) as u64] == spec_extract_byte(rf, 3));
    assert((ea16 + 4) as u64 == (frame_rsp + (16 + 4)) as u64 && s_m.mem[(frame_rsp + (16 + 4)) as u64] == spec_extract_byte(rf, 4));
    assert((ea16 + 5) as u64 == (frame_rsp + (16 + 5)) as u64 && s_m.mem[(frame_rsp + (16 + 5)) as u64] == spec_extract_byte(rf, 5));
    assert((ea16 + 6) as u64 == (frame_rsp + (16 + 6)) as u64 && s_m.mem[(frame_rsp + (16 + 6)) as u64] == spec_extract_byte(rf, 6));
    assert((ea16 + 7) as u64 == (frame_rsp + (16 + 7)) as u64 && s_m.mem[(frame_rsp + (16 + 7)) as u64] == spec_extract_byte(rf, 7));
    assert forall|i: int| 0 <= i < 128 implies #[trigger] s_m.regs[i] == (
        if 32 <= i && i < 40 { spec_extract_byte(frame_rsp, i - 32) } else { s.regs[i] }
    ) by {};
    assert forall|a: u64| !((frame_rsp as int) <= (a as int) && (a as int) < (frame_rsp as int) + 40)
        implies #[trigger] s_m.mem[a] == s.mem[a]
    by {
        assert(m4[a] == m3[a]);
        assert(m3[a] == m2[a]);
        assert(m2[a] == m1[a]);
        assert(m1[a] == m0[a]);
        assert(m0[a] == s.mem[a]);
    };
    assert((((rf & 0xffu64) as u8) as u64)
        | (((((rf >> 8u64) & 0xffu64) as u8) as u64) << 8u64)
        | (((((rf >> 16u64) & 0xffu64) as u8) as u64) << 16u64)
        | (((((rf >> 24u64) & 0xffu64) as u8) as u64) << 24u64)
        | (((((rf >> 32u64) & 0xffu64) as u8) as u64) << 32u64)
        | (((((rf >> 40u64) & 0xffu64) as u8) as u64) << 40u64)
        | (((((rf >> 48u64) & 0xffu64) as u8) as u64) << 48u64)
        | (((((rf >> 56u64) & 0xffu64) as u8) as u64) << 56u64) == rf) by (bit_vector);
    assert(s_m.rip == s.irq_handler_rip);
    assert(!s_m.if_flag);
    assert(s_m.flags == s.flags);
    assert(s_m.irq_handler_rip == s.irq_handler_rip);
    assert(s_m.mem_readable == s.mem_readable);
    assert(s_m.mem_writable == s.mem_writable);
    assert(s_m.mem_sink == s.mem_sink);
    assert(s_m.mem_dma == s.mem_dma);
    assert(spec_post_mem_word_concrete(s_m.mem, ea16, Width::W64) == rf);
}

#[verifier::spinoff_prover]
#[verifier::spinoff_prover]
#[verifier::rlimit(140)]
proof fn lemma_hlt_irq_entry_mem_matches(
    isr: FuncCert<'_>,
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    hr: u8,
    sp_off: u32,
    isr_scratch_bytes: u32,
    fallthrough: u64,
    old_rsp: u64,
    frame_rsp: u64,
    isr_low: u64,
    env: PubEnv,
    env_isr: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
)
    requires
        spec_isr_func_shape_ok(isr, isr_scratch_bytes),
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        spec_regions_env_valid(isr.func_nodes@, isr.regions@, rdata_base, rdata, env_isr),
        (hr as int) < regions.len(),
        regions[hr as int].kind == RegionKind::StackFrame,
        ({
            let hb = spec_region_base(nodes, regions[hr as int], env);
            let hl = spec_region_len(nodes, regions[hr as int], env);
            (hb as int) <= (isr_low as int)
                && (isr_low as int) + (isr_scratch_bytes as int) == (frame_rsp as int)
                && (frame_rsp as int) + 40 <= (old_rsp as int)
                && (old_rsp as int) == (hb as int) + (sp_off as int)
                && (sp_off as u64) <= hl
                && (hb as int) + (hl as int) <= (u64::MAX as int) + 1
        }),
        spec_eval_node(isr.func_nodes@, 0nat, env_isr) == fallthrough,
        spec_eval_node(isr.func_nodes@, 1nat, env_isr) == frame_rsp,
        spec_eval_node(isr.func_nodes@, 2nat, env_isr) == old_rsp,
        spec_eval_node(isr.func_nodes@, 3nat, env_isr) == (isr_scratch_bytes as u64),
        spec_eval_node(isr.func_nodes@, 4nat, env_isr) == isr_low,
        spec_eval_node(isr.func_nodes@, 5nat, env_isr) == 40u64,
        spec_eval_node(isr.func_nodes@, 6nat, env_isr) == KERNEL_CS_SEL,
        spec_eval_node(isr.func_nodes@, 7nat, env_isr) == KERNEL_SS_SEL,
        rel_matches(
            spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, pre_ovs, env),
            param_env1,
            s1_pre,
        ),
        rel_matches(
            spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, pre_ovs, env),
            param_env2,
            s2_pre,
        ),
        s1_m.mem_dma == s1_pre.mem_dma,
        s2_m.mem_dma == s2_pre.mem_dma,
        forall|k: int| 0 <= k < 8 ==> #[trigger] s1_m.mem[(frame_rsp + k) as u64] == spec_extract_byte(fallthrough, k)
            && s2_m.mem[(frame_rsp + k) as u64] == spec_extract_byte(fallthrough, k),
        forall|k: int| 0 <= k < 8 ==> #[trigger] s1_m.mem[(frame_rsp + (8 + k)) as u64] == spec_extract_byte(KERNEL_CS_SEL, k)
            && s2_m.mem[(frame_rsp + (8 + k)) as u64] == spec_extract_byte(KERNEL_CS_SEL, k),
        forall|k: int| 0 <= k < 8 ==> #[trigger] s1_m.mem[(frame_rsp + (24 + k)) as u64] == spec_extract_byte(old_rsp, k)
            && s2_m.mem[(frame_rsp + (24 + k)) as u64] == spec_extract_byte(old_rsp, k),
        forall|k: int| 0 <= k < 8 ==> #[trigger] s1_m.mem[(frame_rsp + (32 + k)) as u64] == spec_extract_byte(KERNEL_SS_SEL, k)
            && s2_m.mem[(frame_rsp + (32 + k)) as u64] == spec_extract_byte(KERNEL_SS_SEL, k),
    ensures
        ({
            let rel_isr_fn = spec_func_entry_rel(isr, env_isr);
            forall|a: u64| #[trigger] rel_isr_fn.mem_readable[a] ==> (
                s1_m.mem_dma[a] == rel_isr_fn.mem_dma[a]
                && s2_m.mem_dma[a] == rel_isr_fn.mem_dma[a]
                && sec_byte_matches(rel_isr_fn.mem[a], s1_m.regs, s1_m.mem[a])
                && sec_byte_matches(rel_isr_fn.mem[a], s2_m.regs, s2_m.mem[a])
            )
        }),
{
    reveal(spec_isr_func_shape_ok);
    let hb = spec_region_base(nodes, regions[hr as int], env);
    let hl = spec_region_len(nodes, regions[hr as int], env);
    let rel_pre = spec_instantiate_rel(nodes, regions, core.regs@, core.flags, core.rip, pre_ovs, env);
    let rel_isr_fn = spec_func_entry_rel(isr, env_isr);
    assert forall|a: u64| #[trigger] rel_isr_fn.mem_readable[a] implies (
        s1_m.mem_dma[a] == rel_isr_fn.mem_dma[a]
        && s2_m.mem_dma[a] == rel_isr_fn.mem_dma[a]
        && sec_byte_matches(rel_isr_fn.mem[a], s1_m.regs, s1_m.mem[a])
        && sec_byte_matches(rel_isr_fn.mem[a], s2_m.regs, s2_m.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        let cr = choose|cr: int| 0 <= cr < isr.regions@.len() && spec_region_contains(
            spec_region_base(isr.func_nodes@, #[trigger] isr.regions@[cr], env_isr),
            spec_region_len(isr.func_nodes@, isr.regions@[cr], env_isr),
            a,
        );
        assert(cr == 0 || cr == 1);
        assert(spec_region_contains(hb, hl, a));
        assert(spec_region_contains(spec_region_base(nodes, regions[hr as int], env), spec_region_len(nodes, regions[hr as int], env), a));
        if rel_isr_fn.mem_dma[a] {
            let cd = choose|cd: int| 0 <= cd < isr.regions@.len() && (#[trigger] isr.regions@[cd]).is_dma;
            assert(cd == 0 || cd == 1);
            assert(false);
        }
        if rel_pre.mem_dma[a] {
            let hd = choose|hd: int| 0 <= hd < regions.len()
                && (#[trigger] regions[hd]).is_dma
                && spec_region_contains(spec_region_base(nodes, regions[hd], env), spec_region_len(nodes, regions[hd], env), a);
            assert(spec_region_wf(regions[hd], nodes.len() as int));
            assert(hd != (hr as int));
            assert(!spec_regions_may_overlap(regions[hd].kind, regions[hr as int].kind));
            assert(spec_ranges_disjoint(spec_region_base(nodes, regions[hd], env), spec_region_len(nodes, regions[hd], env) as nat, hb, hl as nat));
            assert(false);
        }
        assert(rel_pre.mem_readable[a]);
        assert(s1_pre.mem_dma[a] == rel_pre.mem_dma[a]);
        assert(s2_pre.mem_dma[a] == rel_pre.mem_dma[a]);

        lemma_scan_region_byte_exact(
            isr.func_nodes@, isr.regions@, rdata_base, rdata,
            isr.entry_overrides@, env_isr, cr, a, 0,
        );
        if cr == 0 {
            let off0 = (a as int) - (isr_low as int);
            lemma_lookup_override_wrong_region_none(isr.entry_overrides@, 0u8, off0);
            assert(rel_isr_fn.mem[a] == SecByte::Secret);
        } else {
            let off1 = (a as int) - (frame_rsp as int);
            assert(0 <= off1 && off1 < 40);
            if off1 < 8 {
                let k = off1;
                assert(a == (frame_rsp + k) as u64);
                assert(s1_m.mem[(frame_rsp + k) as u64] == spec_extract_byte(fallthrough, k));
                assert(spec_lookup_override_opt(isr.entry_overrides@, 1u8, off1)
                    == Some(AbsByte::PubExpr { node: 0, byte_idx: k as u8 }));
                assert(rel_isr_fn.mem[a] == SecByte::Public(spec_extract_byte(fallthrough, k)));
            } else if off1 < 16 {
                let k = off1 - 8;
                assert(a == (frame_rsp + (8 + k)) as u64);
                assert(s1_m.mem[(frame_rsp + (8 + k)) as u64] == spec_extract_byte(KERNEL_CS_SEL, k));
                assert(spec_lookup_override_opt(isr.entry_overrides@, 1u8, off1)
                    == Some(AbsByte::PubExpr { node: 6, byte_idx: k as u8 }));
                assert(rel_isr_fn.mem[a] == SecByte::Public(spec_extract_byte(KERNEL_CS_SEL, k)));
            } else if off1 < 24 {
                assert(spec_lookup_override_opt(isr.entry_overrides@, 1u8, off1).is_none());
                assert(rel_isr_fn.mem[a] == SecByte::Secret);
            } else if off1 < 32 {
                let k = off1 - 24;
                assert(a == (frame_rsp + (24 + k)) as u64);
                assert(s1_m.mem[(frame_rsp + (24 + k)) as u64] == spec_extract_byte(old_rsp, k));
                assert(spec_lookup_override_opt(isr.entry_overrides@, 1u8, off1)
                    == Some(AbsByte::PubExpr { node: 2, byte_idx: k as u8 }));
                assert(rel_isr_fn.mem[a] == SecByte::Public(spec_extract_byte(old_rsp, k)));
            } else {
                let k = off1 - 32;
                assert(a == (frame_rsp + (32 + k)) as u64);
                assert(s1_m.mem[(frame_rsp + (32 + k)) as u64] == spec_extract_byte(KERNEL_SS_SEL, k));
                assert(spec_lookup_override_opt(isr.entry_overrides@, 1u8, off1)
                    == Some(AbsByte::PubExpr { node: 7, byte_idx: k as u8 }));
                assert(rel_isr_fn.mem[a] == SecByte::Public(spec_extract_byte(KERNEL_SS_SEL, k)));
            }
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_hlt_irq_entry_valid(
    func: FuncCert<'_>,
    isr: FuncCert<'_>,
    nodes: Seq<SymNode>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    hr: u8,
    sp_off: u32,
    isr_scratch_bytes: u32,
    fallthrough: u64,
    old_rsp: u64,
    inst_len: u64,
    ext: ExtStepInput,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_func_wf(isr, rdata_base, rdata),
        spec_isr_func_shape_ok(isr, isr_scratch_bytes),
        func.expected_irq_rip == Some(isr.entry_rip),
        (func.entry_func_node_len as nat) <= nodes.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes[i] == func.func_nodes@[i],
        spec_regions_wf(func.regions@, nodes.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_regions_env_valid(nodes, func.regions@, rdata_base, rdata, env),
        (hr as int) < func.regions@.len(),
        func.regions@[hr as int].kind == RegionKind::StackFrame,
        (sp_off as u64) >= (isr_scratch_bytes as u64) + 55u64,
        ({
            let hb = spec_region_base(nodes, func.regions@[hr as int], env);
            let hl = spec_region_len(nodes, func.regions@[hr as int], env);
            (sp_off as u64) <= hl
                && (hb as int) + (sp_off as int) <= (u64::MAX as int)
                && old_rsp == (hb + (sp_off as u64)) as u64
        }),
        fallthrough == core.rip.wrapping_add(inst_len),
        core.flags.df == AbsFlag::Const(false),
        core.flags.if_flag == AbsFlag::Const(true),
        ext.irq_deliver,
        ({
            let rel_pre = SpecRelState {
                irq_handler_rip: Some(isr.entry_rip),
                ..spec_instantiate_rel(nodes, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env)
            };
            spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 4u8, Width::W64, true), Width::W64) == Some(old_rsp)
                && rel_matches(rel_pre, param_env1, s1_pre)
                && rel_matches(rel_pre, param_env2, s2_pre)
                && spec_step_inst_ext_ct(X86Inst::Hlt, inst_len, ext, rel_pre).is_some()
                && eval_inst_ext_spec(X86Inst::Hlt, inst_len, ext, s1_pre)
                    == Some((s1_m, spec_step_obs_ext_ct(X86Inst::Hlt, inst_len, ext, rel_pre)))
                && eval_inst_ext_spec(X86Inst::Hlt, inst_len, ext, s2_pre)
                    == Some((s2_m, spec_step_obs_ext_ct(X86Inst::Hlt, inst_len, ext, rel_pre)))
        }),
    ensures
        ({
            let frame_rsp = sub(old_rsp & !0xfu64, 40u64);
            let env_isr = PubEnv {
                vars: seq![fallthrough, frame_rsp, old_rsp],
                pub_mem: env.pub_mem,
                rw_pub_mem: s1_m.mem,
            };
            let rel_isr_in = spec_block_entry_rel(isr, isr.blocks@[0], env_isr);
            let s1_isr_in = SpecConcreteState {
                mem_readable: rel_isr_in.mem_readable,
                mem_writable: rel_isr_in.mem_writable,
                mem_sink: rel_isr_in.mem_sink,
                ..s1_m
            };
            let s2_isr_in = SpecConcreteState {
                mem_readable: rel_isr_in.mem_readable,
                mem_writable: rel_isr_in.mem_writable,
                mem_sink: rel_isr_in.mem_sink,
                ..s2_m
            };
            let hb = spec_region_base(nodes, func.regions@[hr as int], env);
            spec_eval_node(isr.func_nodes@, isr.ret_addr_node as nat, env_isr) == fallthrough
                && env_isr.vars.len() >= (isr.blocks@[0].num_entry_vars as nat)
                && spec_all_constraints_hold(isr.func_nodes@, isr.preconditions@, env_isr)
                && spec_all_constraints_hold(
                    isr.blocks@[0].nodes@,
                    isr.blocks@[0].assumptions@.subrange(0, isr.blocks@[0].num_entry_assumptions as int),
                    env_isr,
                )
                && spec_regions_env_valid(isr.blocks@[0].nodes@, isr.regions@, rdata_base, rdata, env_isr)
                && spec_perm_substate(s1_isr_in, s1_m)
                && spec_perm_substate(s2_isr_in, s2_m)
                && rel_matches(rel_isr_in, s1_m.regs, s1_isr_in)
                && rel_matches(rel_isr_in, s2_m.regs, s2_isr_in)
                && spec_region_invs_hold(isr.blocks@[0].nodes@, isr.regions@, isr.region_invs@, env_isr, s1_isr_in)
                && spec_region_invs_hold(isr.blocks@[0].nodes@, isr.regions@, isr.region_invs@, env_isr, s2_isr_in)
                && spec_expected_irq_matches(isr, s1_isr_in)
                && spec_expected_irq_matches(isr, s2_isr_in)
                && spec_isr_frame_inv_holds(isr, env_isr, s1_isr_in)
                && spec_isr_frame_inv_holds(isr, env_isr, s2_isr_in)
                && (forall|i: int| 0 <= i < 128 && !(32 <= i && i < 40) ==> (
                    #[trigger] s1_m.regs[i] == s1_pre.regs[i]
                    && s2_m.regs[i] == s2_pre.regs[i]
                ))
                && (forall|a: u64| !((hb as int) <= (a as int) && (a as int) < (hb as int) + (sp_off as int)) ==> (
                    !#[trigger] rel_isr_in.mem_writable[a]
                    && s1_m.mem[a] == s1_pre.mem[a]
                    && s2_m.mem[a] == s2_pre.mem[a]
                ))
        }),
{
    reveal(spec_isr_func_shape_ok);
    let hb = spec_region_base(nodes, func.regions@[hr as int], env);
    let hl = spec_region_len(nodes, func.regions@[hr as int], env);
    let scr = isr_scratch_bytes as u64;
    assert(old_rsp >= 55u64);
    lemma_hlt_bitvec_helpers(old_rsp, 0u64, 0u64);
    let aligned_rsp = old_rsp & !0xfu64;
    let frame_rsp = sub(aligned_rsp, 40u64);
    assert(frame_rsp >= scr);
    lemma_hlt_bitvec_helpers(frame_rsp, scr, 0u64);
    let isr_low = sub(frame_rsp, scr);
    assert((hb as int) <= (isr_low as int));
    assert((isr_low as int) + (scr as int) == (frame_rsp as int));
    assert((frame_rsp as int) + 40 == (aligned_rsp as int));
    assert((aligned_rsp as int) <= (old_rsp as int));
    assert((old_rsp as int) == (hb as int) + (sp_off as int));
    assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);

    let env_isr = PubEnv {
        vars: seq![fallthrough, frame_rsp, old_rsp],
        pub_mem: env.pub_mem,
        rw_pub_mem: s1_m.mem,
    };
    lemma_eval_var_node(isr.func_nodes@, 0nat, 0u16, env_isr);
    lemma_eval_var_node(isr.func_nodes@, 1nat, 1u16, env_isr);
    lemma_eval_var_node(isr.func_nodes@, 2nat, 2u16, env_isr);
    lemma_eval_const_node(isr.func_nodes@, 3nat, scr, env_isr);
    lemma_eval_isr_low_node(isr.func_nodes@, frame_rsp, scr, env_isr);
    assert(spec_eval_node(isr.func_nodes@, 4nat, env_isr) == isr_low);
    lemma_eval_const_node(isr.func_nodes@, 5nat, 40u64, env_isr);
    lemma_eval_const_node(isr.func_nodes@, 6nat, KERNEL_CS_SEL, env_isr);
    lemma_eval_const_node(isr.func_nodes@, 7nat, KERNEL_SS_SEL, env_isr);

    assert forall|ci: int| 0 <= ci < isr.preconditions@.len() implies
        #[trigger] spec_eval_constraint(isr.func_nodes@, isr.preconditions@[ci], env_isr)
    by {
        assert(ci == 0 || ci == 1 || ci == 2);
    };
    assert(spec_all_constraints_hold(isr.func_nodes@, isr.preconditions@, env_isr));
    assert(spec_regions_env_valid(isr.func_nodes@, isr.regions@, rdata_base, rdata, env_isr));
    lemma_func_entry_eq_block0_entry(isr, rdata_base, rdata, env_isr);

    let rel_pre_base = spec_instantiate_rel(nodes, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env);
    let rel_pre = SpecRelState { irq_handler_rip: Some(isr.entry_rip), ..rel_pre_base };
    lemma_read_reg_rel_sound(rel_pre, param_env1, s1_pre, 4u8, Width::W64, true);
    lemma_read_reg_rel_sound(rel_pre, param_env2, s2_pre, 4u8, Width::W64, true);
    assert(spec_read_reg_concrete(s1_pre.regs, 4u8, Width::W64, true) == old_rsp);
    assert(spec_read_reg_concrete(s2_pre.regs, 4u8, Width::W64, true) == old_rsp);

    let rel_isr_in = spec_block_entry_rel(isr, isr.blocks@[0], env_isr);
    let rel_isr_fn = spec_func_entry_rel(isr, env_isr);
    assert(rel_isr_in == rel_isr_fn);
    let s1_isr_in = SpecConcreteState {
        mem_readable: rel_isr_in.mem_readable,
        mem_writable: rel_isr_in.mem_writable,
        mem_sink: rel_isr_in.mem_sink,
        ..s1_m
    };
    let s2_isr_in = SpecConcreteState {
        mem_readable: rel_isr_in.mem_readable,
        mem_writable: rel_isr_in.mem_writable,
        mem_sink: rel_isr_in.mem_sink,
        ..s2_m
    };

    assert(s1_pre.if_flag && s2_pre.if_flag);
    let obs_hlt = spec_step_obs_ext_ct(X86Inst::Hlt, inst_len, ext, rel_pre);
    lemma_deliver_hlt_interrupt_props(s1_pre, inst_len, ext, s1_m, obs_hlt);
    lemma_deliver_hlt_interrupt_props(s2_pre, inst_len, ext, s2_m, obs_hlt);
    let rf1 = spec_pack_rflags(s1_pre.flags, true);
    let rf2 = spec_pack_rflags(s2_pre.flags, true);
    lemma_pack_rflags_if1_df0_mask(s1_pre.flags);
    lemma_pack_rflags_if1_df0_mask(s2_pre.flags);
    lemma_hlt_bitvec_helpers(0u64, 0u64, rf1);
    lemma_hlt_bitvec_helpers(0u64, 0u64, rf2);

    assert forall|a: u64| #[trigger] rel_isr_in.mem_readable[a] implies s1_m.mem_readable[a] && s2_m.mem_readable[a] by {
        lemma_all_u64_contains(a);
        let cr = choose|cr: int| 0 <= cr < isr.regions@.len() && spec_region_contains(
            spec_region_base(isr.func_nodes@, #[trigger] isr.regions@[cr], env_isr),
            spec_region_len(isr.func_nodes@, isr.regions@[cr], env_isr),
            a,
        );
        assert(cr == 0 || cr == 1);
        assert(spec_region_contains(hb, hl, a));
        assert(spec_region_contains(
            spec_region_base(nodes, func.regions@[hr as int], env),
            spec_region_len(nodes, func.regions@[hr as int], env),
            a,
        ));
        assert(rel_pre.mem_readable[a]);
    };
    assert forall|a: u64| #[trigger] rel_isr_in.mem_writable[a] implies (
        s1_m.mem_writable[a]
        && s2_m.mem_writable[a]
        && s1_isr_in.mem_sink[a] == s1_m.mem_sink[a]
        && s2_isr_in.mem_sink[a] == s2_m.mem_sink[a]
        && (hb as int) <= (a as int) && (a as int) < (hb as int) + (sp_off as int)
    ) by {
        lemma_all_u64_contains(a);
        let cw = choose|cw: int| 0 <= cw < isr.regions@.len()
            && spec_region_is_writable((#[trigger] isr.regions@[cw]).kind)
            && spec_region_contains(
                spec_region_base(isr.func_nodes@, isr.regions@[cw], env_isr),
                spec_region_len(isr.func_nodes@, isr.regions@[cw], env_isr),
                a,
            );
        assert(cw == 0);
        assert(spec_region_contains(hb, hl, a));
        assert(spec_region_contains(
            spec_region_base(nodes, func.regions@[hr as int], env),
            spec_region_len(nodes, func.regions@[hr as int], env),
            a,
        ));
        assert(rel_pre.mem_writable[a]);
        if rel_isr_in.mem_sink[a] {
            let cs = choose|cs: int| 0 <= cs < isr.regions@.len() && (#[trigger] isr.regions@[cs]).is_sink;
            assert(cs == 0 || cs == 1);
            assert(false);
        }
        if rel_pre.mem_sink[a] {
            let hs = choose|hs: int| 0 <= hs < func.regions@.len()
                && (#[trigger] func.regions@[hs]).is_sink
                && spec_region_contains(
                    spec_region_base(nodes, func.regions@[hs], env),
                    spec_region_len(nodes, func.regions@[hs], env),
                    a,
                );
            assert(spec_region_wf(func.regions@[hs], nodes.len() as int));
            assert(hs != (hr as int));
            assert(!spec_regions_may_overlap(func.regions@[hs].kind, func.regions@[hr as int].kind));
            assert(spec_ranges_disjoint(
                spec_region_base(nodes, func.regions@[hs], env),
                spec_region_len(nodes, func.regions@[hs], env) as nat,
                hb,
                hl as nat,
            ));
            assert(false);
        }
    };
    assert(spec_perm_substate(s1_isr_in, s1_m));
    assert(spec_perm_substate(s2_isr_in, s2_m));

    assert forall|a: u64| !((hb as int) <= (a as int) && (a as int) < (hb as int) + (sp_off as int)) implies (
        !#[trigger] rel_isr_in.mem_writable[a]
        && s1_m.mem[a] == s1_pre.mem[a]
        && s2_m.mem[a] == s2_pre.mem[a]
    ) by {
        if rel_isr_in.mem_writable[a] {
            assert((hb as int) <= (a as int) && (a as int) < (hb as int) + (sp_off as int));
            assert(false);
        }
    };

    assert forall|i: int| 0 <= i < 128 implies (
        sec_byte_matches(#[trigger] rel_isr_in.regs[i], s1_m.regs, s1_isr_in.regs[i])
        && sec_byte_matches(rel_isr_in.regs[i], s2_m.regs, s2_isr_in.regs[i])
    ) by {
        assert(rel_isr_in.regs[i] == spec_instantiate_byte(isr.func_nodes@, isr.entry_core.regs@[i], env_isr));
    };
    assert forall|i: int| 0 <= i < 128 && !(32 <= i && i < 40) implies (
        #[trigger] s1_m.regs[i] == s1_pre.regs[i]
        && s2_m.regs[i] == s2_pre.regs[i]
    ) by {};

    assert(rel_matches(rel_pre_base, param_env1, s1_pre));
    assert(rel_matches(rel_pre_base, param_env2, s2_pre));
    lemma_hlt_irq_entry_mem_matches(
        isr, nodes, func.regions@, rdata_base, rdata, core, pre_ovs,
        hr, sp_off, isr_scratch_bytes, fallthrough, old_rsp, frame_rsp, isr_low,
        env, env_isr, param_env1, param_env2, s1_pre, s2_pre, s1_m, s2_m,
    );
    assert forall|a: u64| #[trigger] rel_isr_in.mem_readable[a] implies (
        s1_isr_in.mem_dma[a] == rel_isr_in.mem_dma[a]
        && s2_isr_in.mem_dma[a] == rel_isr_in.mem_dma[a]
        && sec_byte_matches(rel_isr_in.mem[a], s1_m.regs, s1_isr_in.mem[a])
        && sec_byte_matches(rel_isr_in.mem[a], s2_m.regs, s2_isr_in.mem[a])
    ) by {
        assert(rel_isr_fn.mem_readable[a]);
    };
    assert(rel_matches(rel_isr_in, s1_m.regs, s1_isr_in));
    assert(rel_matches(rel_isr_in, s2_m.regs, s2_isr_in));

    assert(spec_post_mem_word_concrete(s1_isr_in.mem, (frame_rsp + 16) as u64, Width::W64) == rf1);
    assert(spec_post_mem_word_concrete(s2_isr_in.mem, (frame_rsp + 16) as u64, Width::W64) == rf2);
    assert(spec_isr_frame_inv_holds(isr, env_isr, s1_isr_in));
    assert(spec_isr_frame_inv_holds(isr, env_isr, s2_isr_in));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_instantiate_rel_same_sym_perms(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    regs1: Seq<AbsByte>,
    flags1: SymFlags,
    rip1: u64,
    ovs1: Seq<TrackedMemByte>,
    env1: PubEnv,
    regs2: Seq<AbsByte>,
    flags2: SymFlags,
    rip2: u64,
    ovs2: Seq<TrackedMemByte>,
    env2: PubEnv,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        ({
            let r1 = spec_instantiate_rel(nodes, regions, regs1, flags1, rip1, ovs1, env1);
            let r2 = spec_instantiate_rel(nodes, regions, regs2, flags2, rip2, ovs2, env2);
            r1.mem_readable == r2.mem_readable
                && r1.mem_writable == r2.mem_writable
                && r1.mem_sink == r2.mem_sink
                && r1.mem_dma == r2.mem_dma
                && (forall|r: int| 0 <= r < regions.len() ==> (
                    spec_region_base(nodes, #[trigger] regions[r], env1) == spec_region_base(nodes, regions[r], env2)
                    && spec_region_len(nodes, regions[r], env1) == spec_region_len(nodes, regions[r], env2)
                ))
        }),
{
    let r1 = spec_instantiate_rel(nodes, regions, regs1, flags1, rip1, ovs1, env1);
    let r2 = spec_instantiate_rel(nodes, regions, regs2, flags2, rip2, ovs2, env2);
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env1) == spec_region_base(nodes, regions[r], env2)
        && spec_region_len(nodes, regions[r], env1) == spec_region_len(nodes, regions[r], env2)
    ) by {
        assert(spec_region_wf(regions[r], nodes.len() as int));
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env1, env2);
    };
    assert forall|a: u64|
        (#[trigger] r1.mem_readable[a] == r2.mem_readable[a])
        && (r1.mem_writable[a] == r2.mem_writable[a])
        && (r1.mem_sink[a] == r2.mem_sink[a])
        && (r1.mem_dma[a] == r2.mem_dma[a])
    by {
        lemma_all_u64_contains(a);
        if r1.mem_readable[a] {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if r2.mem_readable[a] {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
        if r1.mem_writable[a] {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if r2.mem_writable[a] {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
        if r1.mem_sink[a] {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if r2.mem_sink[a] {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
        if r1.mem_dma[a] {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a));
        }
        if r2.mem_dma[a] {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env2), spec_region_len(nodes, regions[r], env2), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env1), spec_region_len(nodes, regions[r], env1), a));
        }
    };
    assert(r1.mem_readable =~= r2.mem_readable);
    assert(r1.mem_writable =~= r2.mem_writable);
    assert(r1.mem_sink =~= r2.mem_sink);
    assert(r1.mem_dma =~= r2.mem_dma);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_hlt_irq_return_invs_hold(
    func: FuncCert<'_>,
    nodes: Seq<SymNode>,
    rdata_base: u64,
    rdata: Seq<u8>,
    orig_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    hr: u8,
    sp_off: u32,
    env: PubEnv,
    env_res: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    s1_res: SpecConcreteState,
    s2_res: SpecConcreteState,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        (func.entry_func_node_len as nat) <= nodes.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes[i] == func.func_nodes@[i],
        spec_regions_wf(func.regions@, nodes.len() as int),
        spec_regions_env_valid(nodes, func.regions@, rdata_base, rdata, env),
        (hr as int) < func.regions@.len(),
        func.regions@[hr as int].kind == RegionKind::StackFrame,
        (sp_off as u64) <= spec_region_len(nodes, func.regions@[hr as int], env),
        env_res.vars == env.vars,
        env_res.pub_mem == env.pub_mem,
        spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env, s1_pre),
        spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env, s2_pre),
        rel_matches(
            spec_instantiate_rel(nodes, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env),
            param_env1,
            s1_pre,
        ),
        rel_matches(
            spec_instantiate_rel(nodes, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env),
            param_env2,
            s2_pre,
        ),
        s1_m.mem_dma == s1_pre.mem_dma,
        s2_m.mem_dma == s2_pre.mem_dma,
        forall|a: u64|
            !((spec_region_base(nodes, func.regions@[hr as int], env) as int) <= (a as int)
                && (a as int) < (spec_region_base(nodes, func.regions@[hr as int], env) as int) + (sp_off as int))
                && !s1_m.mem_dma[a]
            ==> #[trigger] s1_res.mem[a] == s1_pre.mem[a],
        forall|a: u64|
            !((spec_region_base(nodes, func.regions@[hr as int], env) as int) <= (a as int)
                && (a as int) < (spec_region_base(nodes, func.regions@[hr as int], env) as int) + (sp_off as int))
                && !s2_m.mem_dma[a]
            ==> #[trigger] s2_res.mem[a] == s2_pre.mem[a],
    ensures
        spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env_res, s1_res),
        spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env_res, s2_res),
{
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let rel_pre = spec_instantiate_rel(nodes, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
    let hb = spec_region_base(nodes, func.regions@[hr as int], env);
    let hl = spec_region_len(nodes, func.regions@[hr as int], env);
    lemma_region_invs_wf_implies_basic(
        func.region_invs@, func.regions@, entry_fn, func.precond_steps@, nodes,
    );
    assert forall|ii: int|
        #![trigger spec_single_region_inv_holds(nodes, func.regions@, func.region_invs@[ii], env_res, s1_res)]
        #![trigger spec_single_region_inv_holds(nodes, func.regions@, func.region_invs@[ii], env_res, s2_res)]
        0 <= ii < func.region_invs@.len()
    implies (
        spec_single_region_inv_holds(nodes, func.regions@, func.region_invs@[ii], env_res, s1_res)
        && spec_single_region_inv_holds(nodes, func.regions@, func.region_invs@[ii], env_res, s2_res)
    ) by {
        let inv = func.region_invs@[ii];
        assert(spec_region_inv_wf(inv, func.regions@, func.func_nodes@, func.precond_steps@));
        let ir = inv.region_idx as int;
        assert(ir != (hr as int));
        assert(!func.regions@[ir].is_dma);
        assert(!spec_regions_may_overlap(func.regions@[ir].kind, func.regions@[hr as int].kind));
        lemma_eval_node_same_sym(nodes, func.regions@[ir].base_node as nat, env_res, env);
        lemma_eval_node_same_sym(nodes, func.regions@[ir].len_node as nat, env_res, env);
        let ib = spec_region_base(nodes, func.regions@[ir], env);
        let il = spec_region_len(nodes, func.regions@[ir], env);
        assert(spec_ranges_disjoint(ib, il as nat, hb, hl as nat));
        if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
            assert(spec_region_wf(func.regions@[target_region as int], nodes.len() as int));
            lemma_eval_node_same_sym(nodes, func.regions@[target_region as int].base_node as nat, env_res, env);
            lemma_eval_node_same_sym(nodes, func.regions@[target_region as int].len_node as nat, env_res, env);
        }
        assert(spec_single_region_inv_holds(nodes, func.regions@, inv, env, s1_pre));
        assert(spec_single_region_inv_holds(nodes, func.regions@, inv, env, s2_pre));
        assert forall|off: int|
            #[trigger] spec_inv_slot_active(inv, il, off)
            implies (
                spec_inv_value_ok(
                    nodes, func.regions@, inv, env_res,
                    spec_post_mem_word_concrete(s1_res.mem, (ib + off) as u64, inv.spec_width()),
                )
                && spec_inv_value_ok(
                    nodes, func.regions@, inv, env_res,
                    spec_post_mem_word_concrete(s2_res.mem, (ib + off) as u64, inv.spec_width()),
                )
            )
        by {
            let ea_s = (ib + off) as u64;
            assert forall|bj: int| 0 <= bj < inv.spec_slot_bytes() implies (
                #[trigger] s1_res.mem[(ea_s + bj) as u64] == s1_pre.mem[(ea_s + bj) as u64]
                && s2_res.mem[(ea_s + bj) as u64] == s2_pre.mem[(ea_s + bj) as u64]
            ) by {
                let a = (ea_s + bj) as u64;
                lemma_all_u64_contains(a);
                assert(a == (ib + (off + bj)) as u64);
                assert(spec_region_contains(ib, il, a));
                assert(!((hb as int) <= (a as int) && (a as int) < (hb as int) + (sp_off as int)));
                if rel_pre.mem_dma[a] {
                    let hd = choose|hd: int| 0 <= hd < func.regions@.len()
                        && (#[trigger] func.regions@[hd]).is_dma
                        && spec_region_contains(
                            spec_region_base(nodes, func.regions@[hd], env),
                            spec_region_len(nodes, func.regions@[hd], env),
                            a,
                        );
                    assert(spec_region_wf(func.regions@[hd], nodes.len() as int));
                    assert(hd != ir);
                    assert(!spec_regions_may_overlap(func.regions@[hd].kind, func.regions@[ir].kind));
                    assert(spec_ranges_disjoint(
                        spec_region_base(nodes, func.regions@[hd], env),
                        spec_region_len(nodes, func.regions@[hd], env) as nat,
                        ib,
                        il as nat,
                    ));
                    assert(false);
                }
                assert(rel_pre.mem_readable[a]);
                assert(!s1_m.mem_dma[a] && !s2_m.mem_dma[a]);
            };
            assert(s1_res.mem[(ea_s + 0) as u64] == s1_pre.mem[(ea_s + 0) as u64]);
            assert((ea_s + 0) as u64 == ea_s);
            if inv.spec_slot_bytes() >= 2 { assert(s1_res.mem[(ea_s + 1) as u64] == s1_pre.mem[(ea_s + 1) as u64]); }
            if inv.spec_slot_bytes() >= 4 {
                assert(s1_res.mem[(ea_s + 2) as u64] == s1_pre.mem[(ea_s + 2) as u64]);
                assert(s1_res.mem[(ea_s + 3) as u64] == s1_pre.mem[(ea_s + 3) as u64]);
            }
            if inv.spec_slot_bytes() >= 8 {
                assert(s1_res.mem[(ea_s + 4) as u64] == s1_pre.mem[(ea_s + 4) as u64]);
                assert(s1_res.mem[(ea_s + 5) as u64] == s1_pre.mem[(ea_s + 5) as u64]);
                assert(s1_res.mem[(ea_s + 6) as u64] == s1_pre.mem[(ea_s + 6) as u64]);
                assert(s1_res.mem[(ea_s + 7) as u64] == s1_pre.mem[(ea_s + 7) as u64]);
            }
            assert(spec_post_mem_word_concrete(s1_res.mem, ea_s, inv.spec_width())
                == spec_post_mem_word_concrete(s1_pre.mem, ea_s, inv.spec_width()));
            assert(spec_post_mem_word_concrete(s2_res.mem, ea_s, inv.spec_width())
                == spec_post_mem_word_concrete(s2_pre.mem, ea_s, inv.spec_width()));
            assert(spec_inv_value_ok(
                nodes, func.regions@, inv, env,
                spec_post_mem_word_concrete(s1_pre.mem, ea_s, inv.spec_width()),
            ));
            assert(spec_inv_value_ok(
                nodes, func.regions@, inv, env,
                spec_post_mem_word_concrete(s2_pre.mem, ea_s, inv.spec_width()),
            ));
        };
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(180)]
proof fn lemma_hlt_irq_return_valid(
    func: FuncCert<'_>,
    isr: FuncCert<'_>,
    nodes: Seq<SymNode>,
    num_vars: u16,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    orig_core: SymCoreState,
    res_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    post_ovs: Seq<TrackedMemByte>,
    hr: u8,
    sp_off: u32,
    rsp_node: u16,
    isr_scratch_bytes: u32,
    fallthrough: u64,
    old_rsp: u64,
    resume_edge: EdgeCert<'_>,
    entry_env: PubEnv,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    s1_cal_ret: SpecConcreteState,
    s2_cal_ret: SpecConcreteState,
    exit_cal_env: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_func_wf(isr, rdata_base, rdata),
        spec_isr_func_shape_ok(isr, isr_scratch_bytes),
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes, num_vars as int),
        spec_regions_wf(func.regions@, nodes.len() as int),
        spec_abs_regs_wf(orig_core.regs@, nodes.len() as int),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, nodes.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        spec_overrides_wf(post_ovs, func.regions@.len() as int, nodes.len() as int),
        spec_overrides_default_compat(func.regions@, post_ovs),
        (hr as int) < func.regions@.len(),
        func.regions@[hr as int].kind == RegionKind::StackFrame,
        func.regions@[hr as int].default_class == RegionDefault::Secret
            || (func.regions@[hr as int].default_class == RegionDefault::PubUnknown && s1_cal_ret == s2_cal_ret),
        forall|qo: int| 0 <= qo && qo < (sp_off as int) ==>
            (#[trigger] spec_lookup_override_opt(post_ovs, hr, qo)).is_none(),
        forall|qr: u8, qo: int|
            !(qr == hr && 0 <= qo && qo < (sp_off as int)) ==>
                #[trigger] spec_lookup_override_opt(post_ovs, qr, qo) == spec_lookup_override_opt(pre_ovs, qr, qo),
        (rsp_node as nat) < nodes.len(),
        spec_eval_node(nodes, rsp_node as nat, env) == old_rsp,
        res_core.rip == fallthrough,
        res_core.flags == (SymFlags {
            cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
            zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
            df: AbsFlag::Const(false), if_flag: AbsFlag::Const(true),
        }),
        forall|i: int| 0 <= i < 128 ==> #[trigger] res_core.regs@[i] == (
            if 32 <= i && i < 40 {
                AbsByte::PubExpr { node: rsp_node, byte_idx: (i - 32) as u8 }
            } else {
                orig_core.regs@[i]
            }
        ),
        env.vars.len() >= (num_vars as nat),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env, entry_env),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, env),
        spec_regions_env_valid(nodes, func.regions@, rdata_base, rdata, env),
        ({
            let hb = spec_region_base(nodes, func.regions@[hr as int], env);
            let hl = spec_region_len(nodes, func.regions@[hr as int], env);
            (sp_off as u64) <= hl
        }),
        (resume_edge.target_block as int) < func.blocks@.len(),
        forall|env_src: PubEnv|
            env_src.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_src)
                && spec_regions_env_valid(nodes, func.regions@, rdata_base, rdata, env_src)
                && spec_steps_hold_prefix(nodes, steps, steps.len() as int, env_src)
            ==> ({
                let dst = func.blocks@[resume_edge.target_block as int];
                let rel_src = #[trigger] spec_instantiate_rel(
                    nodes, func.regions@, res_core.regs@, res_core.flags, res_core.rip, post_ovs, env_src,
                );
                let env_src_s = spec_sync_rw_pub_mem(env_src, rel_src.mem);
                let env_dst = spec_canonical_block_env(func, dst, spec_subst_env(nodes, resume_edge.var_subst@, env_src_s));
                env_dst.vars.len() == (dst.num_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_src)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_dst)
                    && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, env_dst)
                    && spec_regions_env_valid(dst.nodes@, func.regions@, rdata_base, rdata, env_dst)
                    && rel_subsumes(spec_block_entry_rel(func, dst, env_dst), rel_src)
            }),
        ({
            let rel_pre = spec_instantiate_rel(nodes, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
            let frame_rsp = sub(old_rsp & !0xfu64, 40u64);
            let env_isr = PubEnv {
                vars: seq![fallthrough, frame_rsp, old_rsp],
                pub_mem: env.pub_mem,
                rw_pub_mem: s1_m.mem,
            };
            let rel_isr_in = spec_block_entry_rel(isr, isr.blocks@[0], env_isr);
            let hb = spec_region_base(nodes, func.regions@[hr as int], env);
            rel_matches(rel_pre, param_env1, s1_pre)
                && rel_matches(rel_pre, param_env2, s2_pre)
                && spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env, s1_pre)
                && spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env, s2_pre)
                && s1_m.mem_readable == s1_pre.mem_readable
                && s1_m.mem_writable == s1_pre.mem_writable
                && s1_m.mem_sink == s1_pre.mem_sink
                && s1_m.mem_dma == s1_pre.mem_dma
                && s2_m.mem_readable == s2_pre.mem_readable
                && s2_m.mem_writable == s2_pre.mem_writable
                && s2_m.mem_sink == s2_pre.mem_sink
                && s2_m.mem_dma == s2_pre.mem_dma
                && (forall|i: int| 0 <= i < 128 && !(32 <= i && i < 40) ==> (
                    #[trigger] s1_m.regs[i] == s1_pre.regs[i]
                    && s2_m.regs[i] == s2_pre.regs[i]
                ))
                && (forall|a: u64| !((hb as int) <= (a as int) && (a as int) < (hb as int) + (sp_off as int)) ==> (
                    !#[trigger] rel_isr_in.mem_writable[a]
                    && s1_m.mem[a] == s1_pre.mem[a]
                    && s2_m.mem[a] == s2_pre.mem[a]
                ))
                && s1_cal_ret.rip == fallthrough
                && s2_cal_ret.rip == fallthrough
                && s1_cal_ret.mem_dma == s1_m.mem_dma
                && s2_cal_ret.mem_dma == s2_m.mem_dma
                && exit_cal_env.vars.len() >= (isr.num_exit_vars as nat)
                && spec_env_agrees_func_prefix(isr.num_func_vars as nat, exit_cal_env, env_isr)
                && rel_matches(spec_func_exit_rel(isr, exit_cal_env), s1_m.regs, s1_cal_ret)
                && rel_matches(spec_func_exit_rel(isr, exit_cal_env), s2_m.regs, s2_cal_ret)
                && (forall|a: u64| !#[trigger] rel_isr_in.mem_writable[a] && !s1_m.mem_dma[a] ==>
                    s1_cal_ret.mem[a] == s1_m.mem[a])
                && (forall|a: u64| !#[trigger] rel_isr_in.mem_writable[a] && !s2_m.mem_dma[a] ==>
                    s2_cal_ret.mem[a] == s2_m.mem[a])
                && (forall|a: u64|
                    !#[trigger] rel_isr_in.mem_writable[a]
                        && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                        && s1_m.mem[a] == s2_m.mem[a]
                    ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
        }),
    ensures
        spec_call_return_continues(
            func, rdata_base, rdata, entry_env, param_env1, param_env2, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
        ),
{
    reveal(spec_isr_func_shape_ok);
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let rel_pre = spec_instantiate_rel(nodes, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
    let frame_rsp = sub(old_rsp & !0xfu64, 40u64);
    let env_isr = PubEnv {
        vars: seq![fallthrough, frame_rsp, old_rsp],
        pub_mem: env.pub_mem,
        rw_pub_mem: s1_m.mem,
    };
    let rel_isr_in = spec_block_entry_rel(isr, isr.blocks@[0], env_isr);
    let rel_isr_exit = spec_func_exit_rel(isr, exit_cal_env);
    let hb = spec_region_base(nodes, func.regions@[hr as int], env);
    let hl = spec_region_len(nodes, func.regions@[hr as int], env);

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
    let env_res = PubEnv { rw_pub_mem: s1_cal_ret.mem, ..env };
    lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), env_res, env);
    lemma_constraints_and_steps_same_sym(nodes, Seq::empty(), steps, env_res, env);
    lemma_regions_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, nodes, nodes, func.regions@, rdata_base, rdata, env_res, env,
    );
    lemma_eval_node_same_sym(nodes, rsp_node as nat, env_res, env);
    lemma_eval_var_node(isr.func_nodes@, 2nat, 2u16, exit_cal_env);
    assert(exit_cal_env.vars[2] == env_isr.vars[2]);
    assert(spec_eval_node(isr.func_nodes@, 2nat, exit_cal_env) == old_rsp);

    let rel_res = spec_instantiate_rel(nodes, func.regions@, res_core.regs@, res_core.flags, res_core.rip, post_ovs, env_res);
    lemma_instantiate_rel_same_sym_perms(
        nodes, func.regions@,
        res_core.regs@, res_core.flags, res_core.rip, post_ovs, env_res,
        orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env,
    );
    assert forall|r: int| 0 <= r < func.regions@.len() implies (
        match (#[trigger] func.regions@[r]).kind {
            RegionKind::StackRetAddr { ret_node } =>
                spec_eval_node(nodes, ret_node as nat, env_res) == spec_eval_node(nodes, ret_node as nat, env),
            _ => true,
        }
    ) by {
        if let RegionKind::StackRetAddr { ret_node } = func.regions@[r].kind {
            assert((ret_node as int) < nodes.len());
            lemma_eval_node_same_sym(nodes, ret_node as nat, env_res, env);
        }
    };

    assert forall|i: int| 0 <= i < 128 implies (
        sec_byte_matches(#[trigger] rel_res.regs[i], param_env1, s1_res.regs[i])
        && sec_byte_matches(rel_res.regs[i], param_env2, s2_res.regs[i])
    ) by {
        if 32 <= i && i < 40 {
            assert(isr.exit_core.regs@[i] == (AbsByte::PubExpr { node: 2, byte_idx: (i - 32) as u8 }));
            assert(rel_isr_exit.regs[i] == SecByte::Public(spec_extract_byte(old_rsp, (i - 32) as int)));
            assert(sec_byte_matches(rel_isr_exit.regs[i], s1_m.regs, s1_cal_ret.regs[i]));
            assert(sec_byte_matches(rel_isr_exit.regs[i], s2_m.regs, s2_cal_ret.regs[i]));
            assert(rel_res.regs[i] == SecByte::Public(spec_extract_byte(old_rsp, (i - 32) as int)));
        } else {
            assert(isr.exit_core.regs@[i] == AbsByte::Param(i as u8));
            assert(rel_isr_exit.regs[i] == SecByte::Param(i as u8));
            assert(sec_byte_matches(rel_isr_exit.regs[i], s1_m.regs, s1_cal_ret.regs[i]));
            assert(sec_byte_matches(rel_isr_exit.regs[i], s2_m.regs, s2_cal_ret.regs[i]));
            assert(s1_cal_ret.regs[i] == s1_m.regs[i]);
            assert(s2_cal_ret.regs[i] == s2_m.regs[i]);
            assert(s1_m.regs[i] == s1_pre.regs[i]);
            assert(s2_m.regs[i] == s2_pre.regs[i]);
            assert(spec_abs_byte_wf(orig_core.regs@[i], nodes.len() as int));
            if let AbsByte::PubExpr { node, .. } = orig_core.regs@[i] {
                lemma_eval_node_same_sym(nodes, node as nat, env_res, env);
            }
            assert(rel_res.regs[i] == rel_pre.regs[i]);
            assert(sec_byte_matches(rel_pre.regs[i], param_env1, s1_pre.regs[i]));
            assert(sec_byte_matches(rel_pre.regs[i], param_env2, s2_pre.regs[i]));
        }
    };

    assert(!s1_cal_ret.flags.df && s1_cal_ret.if_flag);
    assert(!s2_cal_ret.flags.df && s2_cal_ret.if_flag);

    assert forall|a: u64| #[trigger] rel_res.mem_readable[a] implies (
        s1_res.mem_dma[a] == rel_res.mem_dma[a]
        && s2_res.mem_dma[a] == rel_res.mem_dma[a]
        && sec_byte_matches(rel_res.mem[a], param_env1, s1_res.mem[a])
        && sec_byte_matches(rel_res.mem[a], param_env2, s2_res.mem[a])
    ) by {
        assert(rel_pre.mem_readable[a]);
        assert(s1_pre.mem_dma[a] == rel_pre.mem_dma[a]);
        assert(s2_pre.mem_dma[a] == rel_pre.mem_dma[a]);
        lemma_all_u64_contains(a);
        let r = choose|r: int| 0 <= r < func.regions@.len() && spec_region_contains(
            spec_region_base(nodes, #[trigger] func.regions@[r], env_res),
            spec_region_len(nodes, func.regions@[r], env_res),
            a,
        );
        lemma_eval_node_same_sym(nodes, func.regions@[r].base_node as nat, env_res, env);
        lemma_eval_node_same_sym(nodes, func.regions@[r].len_node as nat, env_res, env);
        let rb = spec_region_base(nodes, func.regions@[r], env);
        let rl = spec_region_len(nodes, func.regions@[r], env);
        assert(spec_region_contains(rb, rl, a));
        lemma_scan_region_byte_exact(nodes, func.regions@, rdata_base, rdata, post_ovs, env_res, r, a, 0);
        lemma_scan_region_byte_exact(nodes, func.regions@, rdata_base, rdata, pre_ovs, env, r, a, 0);

        if (hb as int) <= (a as int) && (a as int) < (hb as int) + (sp_off as int) {
            if r != (hr as int) {
                assert(!spec_regions_may_overlap(func.regions@[r].kind, func.regions@[hr as int].kind));
                assert(spec_ranges_disjoint(rb, rl as nat, hb, hl as nat));
                assert(false);
            }
            let off_h = (a as int) - (hb as int);
            assert(0 <= off_h && off_h < (sp_off as int));
            assert(spec_lookup_override_opt(post_ovs, hr, off_h).is_none());
            if func.regions@[hr as int].default_class == RegionDefault::Secret {
                assert(rel_res.mem[a] == SecByte::Secret);
            } else {
                assert(func.regions@[hr as int].default_class == RegionDefault::PubUnknown);
                assert(s1_cal_ret == s2_cal_ret);
                assert(rel_res.mem[a] == SecByte::Public(s1_cal_ret.mem[a]));
            }
        } else {
            assert(!rel_isr_in.mem_writable[a]);
            assert(s1_m.mem[a] == s1_pre.mem[a] && s2_m.mem[a] == s2_pre.mem[a]);
            let reg = func.regions@[r];
            assert(spec_region_wf(reg, nodes.len() as int));
            if !reg.is_dma && rel_pre.mem_dma[a] {
                let hd = choose|hd: int| 0 <= hd < func.regions@.len()
                    && (#[trigger] func.regions@[hd]).is_dma
                    && spec_region_contains(
                        spec_region_base(nodes, func.regions@[hd], env),
                        spec_region_len(nodes, func.regions@[hd], env),
                        a,
                    );
                assert(spec_region_wf(func.regions@[hd], nodes.len() as int));
                assert(hd != r);
                assert(!spec_regions_may_overlap(func.regions@[hd].kind, reg.kind));
                assert(spec_ranges_disjoint(
                    spec_region_base(nodes, func.regions@[hd], env),
                    spec_region_len(nodes, func.regions@[hd], env) as nat,
                    rb,
                    rl as nat,
                ));
                assert(false);
            }
            let off_r = (a as int) - (rb as int);
            match reg.kind {
                RegionKind::SecretRo => {
                    assert(rel_res.mem[a] == SecByte::Secret);
                }
                RegionKind::PublicRo | RegionKind::ImageRdata => {
                    assert(!rel_pre.mem_dma[a]);
                    assert(s1_cal_ret.mem[a] == s1_pre.mem[a] && s2_cal_ret.mem[a] == s2_pre.mem[a]);
                    assert(rel_res.mem[a] == rel_pre.mem[a]);
                    assert(sec_byte_matches(rel_pre.mem[a], param_env1, s1_pre.mem[a]));
                    assert(sec_byte_matches(rel_pre.mem[a], param_env2, s2_pre.mem[a]));
                }
                RegionKind::StackRetAddr { ret_node } => {
                    assert(!rel_pre.mem_dma[a]);
                    assert(s1_cal_ret.mem[a] == s1_pre.mem[a] && s2_cal_ret.mem[a] == s2_pre.mem[a]);
                    lemma_eval_node_same_sym(nodes, ret_node as nat, env_res, env);
                    assert(rel_res.mem[a] == rel_pre.mem[a]);
                    assert(sec_byte_matches(rel_pre.mem[a], param_env1, s1_pre.mem[a]));
                    assert(sec_byte_matches(rel_pre.mem[a], param_env2, s2_pre.mem[a]));
                }
                RegionKind::StackFrame | RegionKind::StackArgRo | RegionKind::BufferRw => {
                    assert(!(r == (hr as int) && 0 <= off_r && off_r < (sp_off as int)));
                    assert(spec_lookup_override_opt(post_ovs, r as u8, off_r)
                        == spec_lookup_override_opt(pre_ovs, r as u8, off_r));
                    match spec_lookup_override_opt(pre_ovs, r as u8, off_r) {
                        Some(ab) => {
                            lemma_overrides_default_compat_implies_no_dma(func.regions@, pre_ovs);
                            lemma_lookup_override_some_in_seq(pre_ovs, r as u8, off_r, ab);
                            let oi = choose|oi: int| 0 <= oi < pre_ovs.len()
                                && (#[trigger] pre_ovs[oi]).region_idx == (r as u8)
                                && (pre_ovs[oi].off as int) == off_r
                                && pre_ovs[oi].val == ab;
                            assert(spec_override_wf(pre_ovs[oi], func.regions@.len() as int, nodes.len() as int));
                            assert(!reg.is_dma);
                            if let AbsByte::PubExpr { node, .. } = ab {
                                lemma_eval_node_same_sym(nodes, node as nat, env_res, env);
                            }
                            assert(rel_res.mem[a] == rel_pre.mem[a]);
                            assert(sec_byte_matches(rel_pre.mem[a], param_env1, s1_pre.mem[a]));
                            assert(sec_byte_matches(rel_pre.mem[a], param_env2, s2_pre.mem[a]));
                            if !s1_m.mem_dma[a] {
                                assert(!s2_m.mem_dma[a]);
                                assert(s1_cal_ret.mem[a] == s1_pre.mem[a] && s2_cal_ret.mem[a] == s2_pre.mem[a]);
                            } else {
                                let hd = choose|hd: int| 0 <= hd < func.regions@.len()
                                    && (#[trigger] func.regions@[hd]).is_dma
                                    && spec_region_contains(
                                        spec_region_base(nodes, func.regions@[hd], env),
                                        spec_region_len(nodes, func.regions@[hd], env),
                                        a,
                                    );
                                assert(spec_region_wf(func.regions@[hd], nodes.len() as int));
                                assert(hd != r);
                                assert(!spec_regions_may_overlap(func.regions@[hd].kind, reg.kind));
                                assert(spec_ranges_disjoint(
                                    spec_region_base(nodes, func.regions@[hd], env),
                                    spec_region_len(nodes, func.regions@[hd], env) as nat,
                                    rb,
                                    rl as nat,
                                ));
                                assert(false);
                            }
                        }
                        None => {
                            if spec_region_default_is_pub(reg.default_class, off_r) {
                                assert(sec_byte_matches(rel_pre.mem[a], param_env1, s1_pre.mem[a]));
                                assert(sec_byte_matches(rel_pre.mem[a], param_env2, s2_pre.mem[a]));
                                assert(s1_pre.mem[a] == env.rw_pub_mem[a]);
                                assert(s2_pre.mem[a] == env.rw_pub_mem[a]);
                                assert(s1_m.mem[a] == s2_m.mem[a]);
                                assert(s1_m.mem_dma[a] == s2_m.mem_dma[a]);
                                assert(s1_cal_ret.mem[a] == s2_cal_ret.mem[a]);
                                assert(rel_res.mem[a] == SecByte::Public(s1_cal_ret.mem[a]));
                            } else {
                                assert(rel_res.mem[a] == SecByte::Secret);
                            }
                        }
                    }
                }
            }
        }
    };
    assert(rel_matches(rel_res, param_env1, s1_res));
    assert(rel_matches(rel_res, param_env2, s2_res));

    // Preserve `func.region_invs` across `[hb, hb + sp_off)`:
    assert forall|a: u64|
        !((hb as int) <= (a as int) && (a as int) < (hb as int) + (sp_off as int))
            && !s1_m.mem_dma[a]
        implies #[trigger] s1_res.mem[a] == s1_pre.mem[a]
    by {
        assert(!rel_isr_in.mem_writable[a]);
    };
    assert forall|a: u64|
        !((hb as int) <= (a as int) && (a as int) < (hb as int) + (sp_off as int))
            && !s2_m.mem_dma[a]
        implies #[trigger] s2_res.mem[a] == s2_pre.mem[a]
    by {
        assert(!rel_isr_in.mem_writable[a]);
    };
    lemma_hlt_irq_return_invs_hold(
        func, nodes, rdata_base, rdata, orig_core, pre_ovs, hr, sp_off,
        env, env_res, param_env1, param_env2, s1_pre, s2_pre, s1_m, s2_m, s1_res, s2_res,
    );

    let dst = func.blocks@[resume_edge.target_block as int];
    let env_res_s = spec_sync_rw_pub_mem(env_res, rel_res.mem);
    let nenv = spec_canonical_block_env(func, dst, spec_subst_env(nodes, resume_edge.var_subst@, env_res_s));
    assert(rel_subsumes(spec_block_entry_rel(func, dst, nenv), rel_res));
    lemma_rel_subsumes_matches(spec_block_entry_rel(func, dst, nenv), rel_res, param_env1, s1_res);
    lemma_rel_subsumes_matches(spec_block_entry_rel(func, dst, nenv), rel_res, param_env2, s2_res);
    assert(spec_block_header_wf(func, dst));
    lemma_region_invs_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, nodes, dst.nodes@,
        func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_res, nenv, s1_res,
    );
    lemma_region_invs_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, nodes, dst.nodes@,
        func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_res, nenv, s2_res,
    );
    assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, nenv, entry_env));
    assert(rel_matches(spec_block_entry_rel(func, func.blocks@[resume_edge.target_block as int], nenv), param_env1, s1_res));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(180)]
fn check_term_hlt_irq_only_base(
    funcs: &[FuncCert<'_>],
    fn_idx: usize,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    inst: X86Inst,
    inst_len: u64,
    hc: &HltCert<'_>,
    single_trace: bool,
) -> (ok: bool)
    requires
        fn_idx < funcs@.len(),
        forall|fi: int| 0 <= fi < funcs@.len() ==> spec_func_wf(#[trigger] funcs@[fi], rdata_base, rdata@),
        spec_block_header_wf(funcs@[fn_idx as int], *block),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), funcs@[fn_idx as int].regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(funcs@[fn_idx as int].regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            (forall|env: PubEnv, ext: ExtStepInput|
                env.vars.len() == (block.num_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                ==> (#[trigger] spec_step_inst_ext_ct(
                    inst,
                    inst_len,
                    ext,
                    spec_with_irq_rip(
                        spec_instantiate_rel(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        ),
                        funcs@[fn_idx as int].expected_irq_rip,
                    ),
                )).is_some())
            && (forall|entry_env: PubEnv, env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_m: SpecConcreteState, s2_m: SpecConcreteState|
                #![trigger
                    spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, env, entry_env),
                    rel_matches(spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env), param_env1, s1_pre),
                    rel_matches(spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env), funcs@[fn_idx as int].expected_irq_rip)).unwrap(), param_env1, s1_m),
                    rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env), funcs@[fn_idx as int].expected_irq_rip)).unwrap(), param_env2, s2_m)
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, env, entry_env)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_base = spec_instantiate_rel(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_pre = spec_with_irq_rip(rel_base, funcs@[fn_idx as int].expected_irq_rip);
                        let rel_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre).unwrap();
                        rel_matches(rel_base, param_env1, s1_pre)
                            && rel_matches(rel_base, param_env2, s2_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s1_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s2_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_m)
                            && rel_matches(rel_step, param_env2, s2_m)
                            && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                    })
                ==> (
                    (exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < funcs@[fn_idx as int].blocks@.len()
                        && next_env.vars.len() >= (funcs@[fn_idx as int].blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, next_env, entry_env)
                        && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, next_env)
                        && spec_all_constraints_hold(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].blocks@[next_b].assumptions@.subrange(0, funcs@[fn_idx as int].blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, next_env)
                        && #[trigger] rel_matches(spec_block_entry_rel(funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[next_b], next_env), param_env1, s1_m)
                        && rel_matches(spec_block_entry_rel(funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[next_b], next_env), param_env2, s2_m)
                        && spec_region_invs_hold(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, next_env, s1_m)
                        && spec_region_invs_hold(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, next_env, s2_m))
                    ||
                    (funcs@[fn_idx as int].isr_frame_region.is_none()
                        && exists|isr_idx: int, env_isr: PubEnv|
                            (fn_idx as int) < isr_idx
                            && isr_idx < funcs@.len()
                            && #[trigger] spec_call_witness_valid(
                                funcs@[fn_idx as int], funcs@[isr_idx], rdata_base, rdata@,
                                entry_env, param_env1, param_env2, s1_m, s2_m, env_isr,
                            ))
                ))
        ),
{
    if !matches!(inst, X86Inst::Hlt) {
        return false;
    }
    let func = &funcs[fn_idx];
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let orig_core = *core;
    let orig_ov_len = *ov_len;
    let ghost pre_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
    proof {
        assert(spec_func_wf(*func, rdata_base, rdata@));
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
    }

    let empty_hyps: &[Constraint] = &[];
    if !check_edge_cert(
        func, rdata_base, rdata, nodes, num_vars, steps,
        None, empty_hyps, &orig_core, overrides, orig_ov_len, &hc.stay_edge,
    ) {
        return false;
    }

    let if_val = match orig_core.flags.if_flag {
        AbsFlag::Const(b) => b,
        _ => return false,
    };

    if !if_val { return false; }
    // `IF == true` case: requires `hc.irq == Some(irq)`!
    let Some(ref irq) = hc.irq else {
        return false;
    };
    if !abs_flag_eq_exec(orig_core.flags.df, AbsFlag::Const(false))
        || func.isr_frame_region.is_some()
    {
        return false;
    }
    let isr_idx = irq.isr_idx as usize;
    if isr_idx <= fn_idx || isr_idx >= funcs.len() {
        return false;
    }
    let isr = &funcs[isr_idx];
    if isr.alt_exit.is_some() {
        return false;
    }
    proof {
        assert(spec_func_wf(*isr, rdata_base, rdata@));
    }
    if func.expected_irq_rip != Some(isr.entry_rip) {
        return false;
    }
    if irq.isr_scratch_bytes > 65536
        || (irq.sp_off as u64) < (irq.isr_scratch_bytes as u64) + 55u64
        || !check_isr_func_shape_exec(isr, irq.isr_scratch_bytes)
    {
        return false;
    }
    let hr = irq.stack_region_idx as usize;
    if hr >= func.regions.len() {
        return false;
    }
    let h_reg = func.regions[hr];
    proof {
        assert(spec_region_wf(func.regions@[hr as int], nodes@.len() as int));
    }
    if !region_kind_eq_exec(h_reg.kind, RegionKind::StackFrame)
        || !(region_default_eq_exec(h_reg.default_class, RegionDefault::Secret)
            || (single_trace && region_default_eq_exec(h_reg.default_class, RegionDefault::PubUnknown)))
    {
        return false;
    }
    let aw_rsp = read_reg_abs_exec(&orig_core.regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, irq.rsp_hint) {
        return false;
    }
    if !check_node_is_offset64(
        nodes, num_vars, steps, h_reg.base_node, irq.sp_off as u64,
        irq.sp_off_raw_node, irq.rsp_hint.node, irq.sp_off_eq_step,
    ) {
        return false;
    }

    let sp_off_u64 = irq.sp_off as u64;
    let fast_const_lt = match nodes[h_reg.len_node as usize] {
        SymNode::Const(cl) => sp_off_u64 < cl,
        _ => false,
    };
    if !fast_const_lt {
        if (irq.sp_bound_const_node as usize) >= nodes.len()
            || !sym_node_eq(nodes[irq.sp_bound_const_node as usize], SymNode::Const(sp_off_u64))
        {
            return false;
        }
        let ule_ok = match nodes[h_reg.len_node as usize] {
            SymNode::Const(cl) => sp_off_u64 <= cl,
            _ => match irq.sp_bound_ule_step {
                Some(us) => (us as usize) < steps.len()
                    && constraint_eq_exec(steps[us as usize].out, Constraint::Ule { a: irq.sp_bound_const_node, b: h_reg.len_node }),
                None => false,
            },
        };
        if !ule_ok {
            return false;
        }
        let Some(nws) = irq.no_wrap_step else { return false; };
        if (nws as usize) >= steps.len() {
            return false;
        }
        let nw_out = steps[nws as usize].out;
        let nw_ok = constraint_eq_exec(nw_out, Constraint::NoOverflowAdd { a: h_reg.base_node, b: irq.sp_bound_const_node })
            || constraint_eq_exec(nw_out, Constraint::Ule { a: h_reg.base_node, b: irq.rsp_hint.node });
        if !nw_ok {
            return false;
        }
    }

    let fallthrough = orig_core.rip.wrapping_add(inst_len);
    wipe_region_subrange_exec(
        overrides, ov_len, irq.stack_region_idx, 0u64, sp_off_u64,
        Ghost(func.regions@), Ghost(nodes@.len() as int),
    );
    let mut post_regs = orig_core.regs;
    let mut bk: usize = 0;
    while bk < 8
        invariant
            0 <= bk <= 8,
            (irq.rsp_hint.node as usize) < nodes@.len(),
            spec_abs_regs_wf(orig_core.regs@, nodes@.len() as int),
            forall|i: int| 0 <= i < 128 ==> #[trigger] post_regs@[i] == (
                if 32 <= i && i < 32 + (bk as int) {
                    AbsByte::PubExpr { node: irq.rsp_hint.node, byte_idx: (i - 32) as u8 }
                } else {
                    orig_core.regs@[i]
                }
            ),
        decreases 8 - bk,
    {
        post_regs[32 + bk] = AbsByte::PubExpr { node: irq.rsp_hint.node, byte_idx: bk as u8 };
        bk += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < 128 implies #[trigger] spec_abs_byte_wf(post_regs@[i], nodes@.len() as int) by {
            assert(spec_abs_byte_wf(orig_core.regs@[i], nodes@.len() as int));
        };
    }
    let res_core = SymCoreState {
        regs: post_regs,
        flags: SymFlags {
            cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
            zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
            df: AbsFlag::Const(false), if_flag: AbsFlag::Const(true),
        },
        rip: fallthrough,
    };
    *core = res_core;
    let post_ov_len = *ov_len;
    if !check_edge_cert(
        func, rdata_base, rdata, nodes, num_vars, steps,
        None, empty_hyps, &res_core, overrides, post_ov_len, &irq.resume_edge,
    ) {
        return false;
    }

    proof {
        reveal(spec_step_inst_ext_ct);
        reveal(spec_step_hlt_ext_ct);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let post_ovs = overrides@.subrange(0, post_ov_len as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, nodes@,
        );

        assert forall|env: PubEnv, ext: ExtStepInput|
            env.vars.len() == (num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(nodes@, block.assumptions@, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies (#[trigger] spec_step_inst_ext_ct(
                inst,
                inst_len,
                ext,
                spec_with_irq_rip(
                    spec_instantiate_rel(
                        nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env,
                    ),
                    func.expected_irq_rip,
                ),
            )).is_some()
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
            let rel_pre = SpecRelState { irq_handler_rip: func.expected_irq_rip, ..rel_base };
            if ext.irq_deliver {
                let _ = spec_instantiate_word(nodes@, aw_rsp, env);
                let old_rsp = spec_eval_node(nodes@, irq.rsp_hint.node as nat, env);
                assert(spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 4u8, Width::W64, true), Width::W64) == Some(old_rsp));
                let hb = spec_region_base(nodes@, func.regions@[hr as int], env);
                let hl = spec_region_len(nodes@, func.regions@[hr as int], env);
                assert((hb as int) + (hl as int) <= (u64::MAX as int) + 1);
                if fast_const_lt {
                    if let SymNode::Const(cl) = nodes@[h_reg.len_node as int] {
                        lemma_eval_const_node(nodes@, h_reg.len_node as nat, cl, env);
                    } else {
                        assert(false);
                    }
                    assert(sp_off_u64 < hl);
                    assert((hb as int) + (sp_off_u64 as int) <= (u64::MAX as int));
                } else {
                    lemma_eval_const_node(nodes@, irq.sp_bound_const_node as nat, sp_off_u64, env);
                    if let SymNode::Const(cl) = nodes@[h_reg.len_node as int] {
                        lemma_eval_const_node(nodes@, h_reg.len_node as nat, cl, env);
                    } else {
                        assert(spec_eval_constraint(nodes@, steps@[irq.sp_bound_ule_step.unwrap() as int].out, env));
                    }
                    assert(spec_eval_constraint(nodes@, steps@[irq.no_wrap_step.unwrap() as int].out, env));
                    assert((hb as int) + (sp_off_u64 as int) <= (u64::MAX as int));
                }
                assert(old_rsp >= 55u64);
                lemma_hlt_bitvec_helpers(old_rsp, 0u64, 0u64);
                let aligned_rsp = old_rsp & !0xfu64;
                let frame_rsp = sub(aligned_rsp, 40u64);
                assert forall|k: int| 0 <= k < 40 implies (
                    #[trigger] rel_pre.mem_writable[(frame_rsp + k) as u64]
                    && !rel_pre.mem_sink[(frame_rsp + k) as u64]
                ) by {
                    let a = (frame_rsp + k) as u64;
                    lemma_all_u64_contains(a);
                    assert(spec_region_contains(hb, hl, a));
                    assert(spec_region_contains(
                        spec_region_base(nodes@, func.regions@[hr as int], env),
                        spec_region_len(nodes@, func.regions@[hr as int], env),
                        a,
                    ));
                    if rel_pre.mem_sink[a] {
                        let hs = choose|hs: int| 0 <= hs < func.regions@.len()
                            && (#[trigger] func.regions@[hs]).is_sink
                            && spec_region_contains(
                                spec_region_base(nodes@, func.regions@[hs], env),
                                spec_region_len(nodes@, func.regions@[hs], env),
                                a,
                            );
                        assert(spec_region_wf(func.regions@[hs], nodes@.len() as int));
                        assert(hs != (hr as int));
                        assert(!spec_regions_may_overlap(func.regions@[hs].kind, func.regions@[hr as int].kind));
                        assert(spec_ranges_disjoint(
                            spec_region_base(nodes@, func.regions@[hs], env),
                            spec_region_len(nodes@, func.regions@[hs], env) as nat,
                            hb,
                            hl as nat,
                        ));
                        assert(false);
                    }
                };
                assert forall|k: int| 0 <= k < 40 implies !#[trigger] rel_pre.mem_sink[(frame_rsp + k) as u64] by {
                    assert(rel_pre.mem_writable[(frame_rsp + k) as u64] && !rel_pre.mem_sink[(frame_rsp + k) as u64]);
                };
            }
        };

        assert forall|entry_env: PubEnv, env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState|
            #![trigger
                spec_env_agrees_func_prefix(func.num_func_vars as nat, env, entry_env),
                rel_matches(spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env), param_env1, s1_pre),
                rel_matches(spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env), func.expected_irq_rip)).unwrap(), param_env1, s1_m),
                rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env), func.expected_irq_rip)).unwrap(), param_env2, s2_m)
            ]
            env.vars.len() == (num_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env, entry_env)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(nodes@, block.assumptions@, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
                    let rel_pre = spec_with_irq_rip(rel_base, func.expected_irq_rip);
                    let rel_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre).unwrap();
                    rel_matches(rel_base, param_env1, s1_pre)
                        && rel_matches(rel_base, param_env2, s2_pre)
                        && spec_expected_irq_matches(*func, s1_pre)
                        && spec_expected_irq_matches(*func, s2_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                        && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                            == Some((s1_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                        && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                            == Some((s2_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                        && rel_matches(rel_step, param_env1, s1_m)
                        && rel_matches(rel_step, param_env2, s2_m)
                        && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                })
            implies (
                (exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, entry_env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                    && #[trigger] rel_matches(spec_block_entry_rel(*func, func.blocks@[next_b], next_env), param_env1, s1_m)
                    && rel_matches(spec_block_entry_rel(*func, func.blocks@[next_b], next_env), param_env2, s2_m)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m))
                ||
                (func.isr_frame_region.is_none()
                    && exists|c_idx: int, env_isr: PubEnv|
                        (fn_idx as int) < c_idx
                        && c_idx < funcs@.len()
                        && #[trigger] spec_call_witness_valid(
                            *func, funcs@[c_idx], rdata_base, rdata@,
                            entry_env, param_env1, param_env2, s1_m, s2_m, env_isr,
                        ))
            )
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, env));
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
            let rel_pre = spec_with_irq_rip(rel_base, func.expected_irq_rip);
            if !ext.irq_deliver {
                reveal(eval_inst_ext_spec);
                reveal(eval_hlt_iret_spec);
                assert(s1_m == s1_pre && s2_m == s2_pre);
                let env_s = spec_sync_rw_pub_mem(env, rel_base.mem);
                let nb = hc.stay_edge.target_block as int;
                let nenv = spec_canonical_block_env(*func, func.blocks@[nb], spec_subst_env(nodes@, hc.stay_edge.var_subst@, env_s));
                assert(rel_subsumes(spec_block_entry_rel(*func, func.blocks@[nb], nenv), rel_base));
                lemma_rel_subsumes_matches(spec_block_entry_rel(*func, func.blocks@[nb], nenv), rel_base, param_env1, s1_m);
                lemma_rel_subsumes_matches(spec_block_entry_rel(*func, func.blocks@[nb], nenv), rel_base, param_env2, s2_m);
                assert(spec_block_header_wf(*func, func.blocks@[nb]));
                lemma_region_invs_prefix_env_invariant(
                    entry_fn, func.num_func_vars as nat, nodes@, func.blocks@[nb].nodes@,
                    func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, nenv, s1_m,
                );
                lemma_region_invs_prefix_env_invariant(
                    entry_fn, func.num_func_vars as nat, nodes@, func.blocks@[nb].nodes@,
                    func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, nenv, s2_m,
                );
                assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, nenv, entry_env));
                assert(rel_matches(spec_block_entry_rel(*func, func.blocks@[nb], nenv), param_env1, s1_m));
            } else {
                let _ = spec_instantiate_word(nodes@, aw_rsp, env);
                let old_rsp = spec_eval_node(nodes@, irq.rsp_hint.node as nat, env);
                assert(spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 4u8, Width::W64, true), Width::W64) == Some(old_rsp));
                let hb = spec_region_base(nodes@, func.regions@[hr as int], env);
                let hl = spec_region_len(nodes@, func.regions@[hr as int], env);
                if fast_const_lt {
                    if let SymNode::Const(cl) = nodes@[h_reg.len_node as int] {
                        lemma_eval_const_node(nodes@, h_reg.len_node as nat, cl, env);
                    } else {
                        assert(false);
                    }
                } else {
                    lemma_eval_const_node(nodes@, irq.sp_bound_const_node as nat, sp_off_u64, env);
                    if let SymNode::Const(cl) = nodes@[h_reg.len_node as int] {
                        lemma_eval_const_node(nodes@, h_reg.len_node as nat, cl, env);
                    } else {
                        assert(spec_eval_constraint(nodes@, steps@[irq.sp_bound_ule_step.unwrap() as int].out, env));
                    }
                    assert(spec_eval_constraint(nodes@, steps@[irq.no_wrap_step.unwrap() as int].out, env));
                }
                assert(rel_matches(rel_pre, param_env1, s1_pre));
                assert(rel_matches(rel_pre, param_env2, s2_pre));
                lemma_hlt_irq_entry_valid(
                    *func, *isr, nodes@, rdata_base, rdata@, orig_core, pre_ovs,
                    irq.stack_region_idx, irq.sp_off, irq.isr_scratch_bytes,
                    fallthrough, old_rsp, inst_len, ext, env, param_env1, param_env2,
                    s1_pre, s2_pre, s1_m, s2_m,
                );
                assert(spec_perm_substate(s1_pre, s1_pre));
                assert(spec_perm_substate(s2_pre, s2_pre));
                lemma_eval_inst_ext_perm_frame(inst, inst_len, ext, s1_pre, s1_pre);
                lemma_eval_inst_ext_perm_frame(inst, inst_len, ext, s2_pre, s2_pre);
                let frame_rsp = sub(old_rsp & !0xfu64, 40u64);
                let env_isr = PubEnv {
                    vars: seq![fallthrough, frame_rsp, old_rsp],
                    pub_mem: env.pub_mem,
                    rw_pub_mem: s1_m.mem,
                };
                assert(env_isr.pub_mem == entry_env.pub_mem);
                let rel_isr_in = spec_block_entry_rel(*isr, isr.blocks@[0], env_isr);
                assert forall|e_src: PubEnv|
                    e_src.vars.len() >= (func.num_func_vars as nat)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, e_src)
                        && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, e_src)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e_src)
                    implies ({
                        let dst = func.blocks@[irq.resume_edge.target_block as int];
                        let rel_src = #[trigger] spec_instantiate_rel(
                            nodes@, func.regions@, res_core.regs@, res_core.flags, res_core.rip, post_ovs, e_src,
                        );
                        let e_src_s = spec_sync_rw_pub_mem(e_src, rel_src.mem);
                        let e_dst = spec_canonical_block_env(*func, dst, spec_subst_env(nodes@, irq.resume_edge.var_subst@, e_src_s));
                        e_dst.vars.len() == (dst.num_vars as nat)
                            && spec_env_agrees_func_prefix(func.num_func_vars as nat, e_dst, e_src)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, e_dst)
                            && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, e_dst)
                            && spec_regions_env_valid(dst.nodes@, func.regions@, rdata_base, rdata@, e_dst)
                            && rel_subsumes(spec_block_entry_rel(*func, dst, e_dst), rel_src)
                    })
                by {
                    assert(spec_all_constraints_hold(nodes@, empty_hyps@, e_src));
                };
                assert forall|use_alt: bool, s1_cal_ret: SpecConcreteState, s2_cal_ret: SpecConcreteState, exit_cal_env: PubEnv|
                    #![trigger
                        rel_matches(spec_func_exit_rel_k(*isr, use_alt, exit_cal_env), s1_m.regs, s1_cal_ret),
                        rel_matches(spec_func_exit_rel_k(*isr, use_alt, exit_cal_env), s2_m.regs, s2_cal_ret)
                    ]
                    spec_func_exit_ok(*isr, use_alt)
                        && s1_cal_ret.rip == fallthrough
                        && s2_cal_ret.rip == fallthrough
                        && s1_cal_ret.mem_dma == s1_m.mem_dma
                        && s2_cal_ret.mem_dma == s2_m.mem_dma
                        && exit_cal_env.vars.len() >= (isr.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(isr.num_func_vars as nat, exit_cal_env, env_isr)
                        && spec_all_constraints_hold(isr.func_nodes@, spec_func_exit_postconditions(*isr, use_alt), exit_cal_env)
                        && rel_matches(spec_func_exit_rel_k(*isr, use_alt, exit_cal_env), s1_m.regs, s1_cal_ret)
                        && rel_matches(spec_func_exit_rel_k(*isr, use_alt, exit_cal_env), s2_m.regs, s2_cal_ret)
                        && spec_func_region_invs_hold(*isr, exit_cal_env, s1_cal_ret)
                        && spec_func_region_invs_hold(*isr, exit_cal_env, s2_cal_ret)
                        && (forall|a: u64| !#[trigger] rel_isr_in.mem_writable[a] && !s1_m.mem_dma[a] ==>
                            s1_cal_ret.mem[a] == s1_m.mem[a])
                        && (forall|a: u64| !#[trigger] rel_isr_in.mem_writable[a] && !s2_m.mem_dma[a] ==>
                            s2_cal_ret.mem[a] == s2_m.mem[a])
                        && (forall|a: u64|
                            !#[trigger] rel_isr_in.mem_writable[a]
                                && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                                && s1_m.mem[a] == s2_m.mem[a]
                            ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
                        && (s1_m == s2_m ==> s1_cal_ret == s2_cal_ret)
                    implies spec_call_return_continues(
                        *func, rdata_base, rdata@, entry_env, param_env1, param_env2, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
                    )
                by {
                    assert(!use_alt);
                    assert(spec_func_exit_rel(*isr, exit_cal_env) == spec_func_exit_rel_k(*isr, false, exit_cal_env));
                    lemma_hlt_irq_return_valid(
                        *func, *isr, nodes@, num_vars, steps@, rdata_base, rdata@,
                        orig_core, res_core, pre_ovs, post_ovs,
                        irq.stack_region_idx, irq.sp_off, irq.rsp_hint.node, irq.isr_scratch_bytes,
                        fallthrough, old_rsp, irq.resume_edge,
                        entry_env, env, param_env1, param_env2,
                        s1_pre, s2_pre, s1_m, s2_m, s1_cal_ret, s2_cal_ret, exit_cal_env,
                    );
                };
                assert(spec_call_witness_valid(
                    *func, funcs@[isr_idx as int], rdata_base, rdata@,
                    entry_env, param_env1, param_env2, s1_m, s2_m, env_isr,
                ));
            }
        };
    }
    true
}

/// `block.steps[uc.false_step]` (optionally paired with `uc.alt_step`) establishes `false`,
/// proving the `ud2` instruction is dynamically unreachable under `block.assumptions`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) fn check_term_ud2(
    block: &BlockCert<'_>,
    inst: X86Inst,
    uc: &Ud2Cert,
    Ghost(rdata_base): Ghost<u64>,
    Ghost(rdata): Ghost<Seq<u8>>,
) -> (ok: bool)
    requires
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
    ensures
        ok ==> (
            matches!(inst, X86Inst::Ud2)
            && forall|e: PubEnv|
                spec_env_rdata_ok(rdata_base, rdata, e)
                && #[trigger] spec_all_constraints_hold(block.nodes@, block.assumptions@, e) ==> false
        ),
{
    if !matches!(inst, X86Inst::Ud2) {
        return false;
    }
    let nodes = block.nodes;
    let steps = block.steps;
    let fs = uc.false_step as usize;
    if fs >= steps.len() {
        return false;
    }
    match steps[fs].out {
        Constraint::Ne { a, b } => {
            if a == b {
                proof {
                    assert forall|e: PubEnv| spec_env_rdata_ok(rdata_base, rdata, e) && #[trigger] spec_all_constraints_hold(nodes@, block.assumptions@, e) implies false by {
                        assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e));
                        assert(spec_eval_constraint(nodes@, steps@[fs as int].out, e));
                    };
                }
                return true;
            }
            if let Some(as_u16) = uc.alt_step {
                let as_i = as_u16 as usize;
                if as_i < steps.len() {
                    if let Constraint::Eq { a: a2, b: b2 } = steps[as_i].out {
                        if (a2 == a && b2 == b) || (a2 == b && b2 == a) {
                            proof {
                                assert forall|e: PubEnv| spec_env_rdata_ok(rdata_base, rdata, e) && #[trigger] spec_all_constraints_hold(nodes@, block.assumptions@, e) implies false by {
                                    assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e));
                                    assert(spec_eval_constraint(nodes@, steps@[fs as int].out, e));
                                    assert(spec_eval_constraint(nodes@, steps@[as_i as int].out, e));
                                };
                            }
                            return true;
                        }
                    }
                }
            }
            false
        }
        Constraint::Ult { a, b } => {
            if a == b {
                proof {
                    assert forall|e: PubEnv| spec_env_rdata_ok(rdata_base, rdata, e) && #[trigger] spec_all_constraints_hold(nodes@, block.assumptions@, e) implies false by {
                        assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e));
                        assert(spec_eval_constraint(nodes@, steps@[fs as int].out, e));
                    };
                }
                return true;
            }
            if (a as usize) < nodes.len() && (b as usize) < nodes.len() {
                if let (SymNode::Const(va), SymNode::Const(vb)) = (nodes[a as usize], nodes[b as usize]) {
                    if va >= vb {
                        proof {
                            assert forall|e: PubEnv| spec_env_rdata_ok(rdata_base, rdata, e) && #[trigger] spec_all_constraints_hold(nodes@, block.assumptions@, e) implies false by {
                                assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e));
                                assert(spec_eval_constraint(nodes@, steps@[fs as int].out, e));
                                lemma_eval_const_node(nodes@, a as nat, va, e);
                                lemma_eval_const_node(nodes@, b as nat, vb, e);
                            };
                        }
                        return true;
                    }
                }
            }
            if let Some(as_u16) = uc.alt_step {
                let as_i = as_u16 as usize;
                if as_i < steps.len()
                    && constraint_eq_exec(steps[as_i].out, Constraint::Ule { a: b, b: a })
                {
                    proof {
                        assert forall|e: PubEnv| spec_env_rdata_ok(rdata_base, rdata, e) && #[trigger] spec_all_constraints_hold(nodes@, block.assumptions@, e) implies false by {
                            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e));
                            assert(spec_eval_constraint(nodes@, steps@[fs as int].out, e));
                            assert(spec_eval_constraint(nodes@, steps@[as_i as int].out, e));
                        };
                    }
                    return true;
                }
            }
            false
        }
        Constraint::Ule { a, b } => {
            if (a as usize) < nodes.len() && (b as usize) < nodes.len() {
                if let (SymNode::Const(va), SymNode::Const(vb)) = (nodes[a as usize], nodes[b as usize]) {
                    if va > vb {
                        proof {
                            assert forall|e: PubEnv| spec_env_rdata_ok(rdata_base, rdata, e) && #[trigger] spec_all_constraints_hold(nodes@, block.assumptions@, e) implies false by {
                                assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e));
                                assert(spec_eval_constraint(nodes@, steps@[fs as int].out, e));
                                lemma_eval_const_node(nodes@, a as nat, va, e);
                                lemma_eval_const_node(nodes@, b as nat, vb, e);
                            };
                        }
                        return true;
                    }
                }
            }
            false
        }
        Constraint::Eq { a, b } => {
            if (a as usize) < nodes.len() && (b as usize) < nodes.len() {
                if let (SymNode::Const(va), SymNode::Const(vb)) = (nodes[a as usize], nodes[b as usize]) {
                    if va != vb {
                        proof {
                            assert forall|e: PubEnv| spec_env_rdata_ok(rdata_base, rdata, e) && #[trigger] spec_all_constraints_hold(nodes@, block.assumptions@, e) implies false by {
                                assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e));
                                assert(spec_eval_constraint(nodes@, steps@[fs as int].out, e));
                                lemma_eval_const_node(nodes@, a as nat, va, e);
                                lemma_eval_const_node(nodes@, b as nat, vb, e);
                            };
                        }
                        return true;
                    }
                }
            }
            false
        }
        Constraint::FlagEq { flag_node, val } => {
            if let Some(as_u16) = uc.alt_step {
                let as_i = as_u16 as usize;
                if as_i < steps.len()
                    && constraint_eq_exec(steps[as_i].out, Constraint::FlagEq { flag_node, val: !val })
                {
                    proof {
                        assert forall|e: PubEnv| spec_env_rdata_ok(rdata_base, rdata, e) && #[trigger] spec_all_constraints_hold(nodes@, block.assumptions@, e) implies false by {
                            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e));
                            assert(spec_eval_constraint(nodes@, steps@[fs as int].out, e));
                            assert(spec_eval_constraint(nodes@, steps@[as_i as int].out, e));
                        };
                    }
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}


// ============================================================================
// 3. All 8 Non-Call M3 Terminator Checkers
// ============================================================================

/// Shows `proxy_func` obtained by shrinking `func.blocks` to 3 existing blocks (preserving `blocks[0]`)
/// satisfies `spec_func_wf`.
pub(crate) proof fn lemma_proxy_func_wf(
    func: FuncCert<'_>,
    proxy_func: FuncCert<'_>,
    b1: int,
    b2: int,
    rdata_base: u64,
    rdata: Seq<u8>,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        0 <= b1 < func.blocks@.len(),
        0 <= b2 < func.blocks@.len(),
        proxy_func.entry_rip == func.entry_rip,
        proxy_func.expected_irq_rip == func.expected_irq_rip,
        proxy_func.isr_frame_region == func.isr_frame_region,
        proxy_func.num_func_vars == func.num_func_vars,
        proxy_func.num_exit_vars == func.num_exit_vars,
        proxy_func.entry_func_node_len == func.entry_func_node_len,
        proxy_func.ret_addr_node == func.ret_addr_node,
        proxy_func.func_nodes == func.func_nodes,
        proxy_func.preconditions == func.preconditions,
        proxy_func.precond_steps == func.precond_steps,
        proxy_func.postconditions == func.postconditions,
        proxy_func.regions == func.regions,
        proxy_func.region_invs == func.region_invs,
        proxy_func.entry_core == func.entry_core,
        proxy_func.entry_overrides == func.entry_overrides,
        proxy_func.exit_core == func.exit_core,
        proxy_func.exit_overrides == func.exit_overrides,
        !func.uses_simd,
        proxy_func.alt_exit == func.alt_exit,
        proxy_func.uses_simd == func.uses_simd,
        proxy_func.block_entry_ymms == func.block_entry_ymms,
        proxy_func.exit_ymm == func.exit_ymm,
        proxy_func.blocks@.len() == 3,
        proxy_func.blocks@[0] == func.blocks@[0],
        proxy_func.blocks@[1] == func.blocks@[b1],
        proxy_func.blocks@[2] == func.blocks@[b2],
    ensures
        spec_func_wf(proxy_func, rdata_base, rdata),
        forall|b: BlockCert<'_>|
            #[trigger] spec_block_header_wf(func, b) ==> spec_block_header_wf(proxy_func, b),
        forall|env: PubEnv, bi: int|
            0 <= bi < 3 ==> spec_block_entry_rel(proxy_func, proxy_func.blocks@[bi], env)
                == spec_block_entry_rel(
                    func,
                    func.blocks@[if bi == 0 { 0int } else if bi == 1 { b1 } else { b2 }],
                    env,
                ),
{
    assert forall|bi: int| 0 <= bi < proxy_func.blocks@.len() implies
        spec_block_header_wf(proxy_func, #[trigger] proxy_func.blocks@[bi])
    by {
        let orig_bi = if bi == 0 { 0int } else if bi == 1 { b1 } else { b2 };
        assert(spec_block_header_wf(func, func.blocks@[orig_bi]));
        assert(proxy_func.blocks@[bi] == func.blocks@[orig_bi]);
        let blk = proxy_func.blocks@[bi];
        lemma_proxy_fresh_vars_assumptions_eq(
            func, proxy_func, blk, 0, blk.num_entry_assumptions as nat,
        );
    };
    assert forall|b: BlockCert<'_>|
        #[trigger] spec_block_header_wf(func, b) implies spec_block_header_wf(proxy_func, b)
    by {
        lemma_proxy_fresh_vars_assumptions_eq(
            func, proxy_func, b, 0, b.num_entry_assumptions as nat,
        );
    };
}

pub(crate) proof fn lemma_unreadable_scan_secret_local(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        idx <= regions.len(),
        !spec_region_addr_readable(nodes, regions, env, a),
    ensures
        spec_scan_region_byte(nodes, regions, overrides, env, a, idx) == SecByte::Secret,
    decreases regions.len() - idx,
{
    if idx < regions.len() {
        let reg = regions[idx as int];
        let base = spec_region_base(nodes, reg, env);
        let len = spec_region_len(nodes, reg, env);
        assert(!spec_region_contains(base, len, a));
        lemma_unreadable_scan_secret_local(nodes, regions, overrides, env, a, idx + 1);
    }
}

pub(crate) proof fn lemma_proxy_fresh_vars_assumptions_eq(
    func: FuncCert<'_>,
    alt_func: FuncCert<'_>,
    b: BlockCert<'_>,
    fi: nat,
    ac: nat,
)
    requires
        alt_func.region_invs == func.region_invs,
        alt_func.regions == func.regions,
        fi <= b.fresh_vars@.len(),
    ensures
        spec_fresh_vars_assumptions_ok(alt_func, b, fi, ac)
            == spec_fresh_vars_assumptions_ok(func, b, fi, ac),
    decreases b.fresh_vars@.len() - fi,
{
    if fi < b.fresh_vars@.len() {
        assert(spec_fresh_var_decl_step(alt_func, b, fi, ac)
            == spec_fresh_var_decl_step(func, b, fi, ac));
        match spec_fresh_var_decl_step(func, b, fi, ac) {
            None => {},
            Some(next_ac) => lemma_proxy_fresh_vars_assumptions_eq(
                func, alt_func, b, fi + 1, next_ac,
            ),
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) proof fn lemma_subst_env_same_sym(
    nodes: Seq<SymNode>,
    var_subst: Seq<u16>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_subst_env(nodes, var_subst, env1).vars
            == spec_subst_env(nodes, var_subst, env2).vars,
        spec_subst_env(nodes, var_subst, env1).pub_mem
            == spec_subst_env(nodes, var_subst, env2).pub_mem,
{
    let s1 = spec_subst_env(nodes, var_subst, env1);
    let s2 = spec_subst_env(nodes, var_subst, env2);
    assert forall|i: int| 0 <= i < var_subst.len() implies #[trigger] s1.vars[i] == s2.vars[i] by {
        lemma_eval_node_same_sym(nodes, var_subst[i] as nat, env1, env2);
    };
    assert(s1.vars =~= s2.vars);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) proof fn lemma_canonical_block_env_same_sym(
    func: FuncCert<'_>,
    b: BlockCert<'_>,
    sub1: PubEnv,
    sub2: PubEnv,
)
    requires
        sub1.vars == sub2.vars,
        sub1.pub_mem == sub2.pub_mem,
    ensures
        spec_canonical_block_env(func, b, sub1).vars
            == spec_canonical_block_env(func, b, sub2).vars,
        spec_canonical_block_env(func, b, sub1).pub_mem
            == spec_canonical_block_env(func, b, sub2).pub_mem,
{
    let c1 = spec_canonical_block_env(func, b, sub1);
    let c2 = spec_canonical_block_env(func, b, sub2);
    let n = b.num_entry_vars as int;
    assert(sub1.vars.subrange(0, n) =~= sub2.vars.subrange(0, n));
    let tail1 = Seq::new(b.fresh_vars@.len(), |fi: int| spec_canonical_fresh_var_val(func, sub1, b.fresh_vars@[fi]));
    let tail2 = Seq::new(b.fresh_vars@.len(), |fi: int| spec_canonical_fresh_var_val(func, sub2, b.fresh_vars@[fi]));
    assert forall|fi: int| 0 <= fi < b.fresh_vars@.len() implies #[trigger] tail1[fi] == tail2[fi] by {
        match b.fresh_vars@[fi] {
            FreshVarDecl::Unconstrained => {},
            FreshVarDecl::RegionInv { inv_idx, .. } => {
                if (inv_idx as nat) < func.region_invs@.len() {
                    if let RegionValInvKind::PtrInRegion { target_region, .. } = func.region_invs@[inv_idx as int].kind {
                        if (target_region as nat) < func.regions@.len() {
                            lemma_eval_node_same_sym(
                                func.func_nodes@,
                                func.regions@[target_region as int].base_node as nat,
                                sub1,
                                sub2,
                            );
                        }
                    }
                }
            }
        }
    };
    assert(tail1 =~= tail2);
    assert(c1.vars =~= c2.vars);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) proof fn lemma_region_invs_hold_eq_mem_local(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env: PubEnv,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
)
    requires
        s1.mem == s2.mem,
    ensures
        spec_region_invs_hold(nodes, regions, region_invs, env, s1)
            == spec_region_invs_hold(nodes, regions, region_invs, env, s2),
{
    if spec_region_invs_hold(nodes, regions, region_invs, env, s1) {
        assert forall|i: int| 0 <= i < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env, s2)
        by {
            assert(spec_single_region_inv_holds(nodes, regions, region_invs[i], env, s1));
        };
    }
    if spec_region_invs_hold(nodes, regions, region_invs, env, s2) {
        assert forall|i: int| 0 <= i < region_invs.len() implies
            #[trigger] spec_single_region_inv_holds(nodes, regions, region_invs[i], env, s1)
        by {
            assert(spec_single_region_inv_holds(nodes, regions, region_invs[i], env, s2));
        };
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) proof fn lemma_m3_no_mem_write_invs_preserved(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    env: PubEnv,
    inst: X86Inst,
    inst_len: u64,
    ext: ExtStepInput,
    obs: SpecObs,
    s_pre: SpecConcreteState,
    s_post: SpecConcreteState,
)
    requires
        spec_region_invs_hold(nodes, regions, region_invs, env, s_pre),
        eval_inst_ext_spec(inst, inst_len, ext, s_pre) == Some((s_post, obs)),
        obs.mem_write.is_none(),
    ensures
        spec_region_invs_hold(nodes, regions, region_invs, env, s_post),
{
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s_pre);
    assert(s_post.mem == s_pre.mem);
    lemma_region_invs_hold_eq_mem_local(nodes, regions, region_invs, env, s_pre, s_post);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_with_pub_ranges_same_mem(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    prs: Seq<PubMemRange>,
    env: PubEnv,
    rel1: SpecRelState,
    rel2: SpecRelState,
)
    requires
        rel1.mem == rel2.mem,
    ensures
        spec_with_pub_ranges(nodes, regions, prs, env, rel1).mem
            == spec_with_pub_ranges(nodes, regions, prs, env, rel2).mem,
{
    let w1 = spec_with_pub_ranges(nodes, regions, prs, env, rel1);
    let w2 = spec_with_pub_ranges(nodes, regions, prs, env, rel2);
    if prs.len() > 0 {
        assert forall|a: u64| w1.mem.dom().contains(a) <==> w2.mem.dom().contains(a) by {};
        assert forall|a: u64| w1.mem.dom().contains(a) implies w1.mem[a] == w2.mem[a] by {
            lemma_all_u64_contains(a);
        };
        assert(w1.mem =~= w2.mem);
    }
}

/// Checks unconditional `Jmp` terminator with M3 `PubMemRange` edge transfer.
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
pub(crate) fn check_m3_term_jmp(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    term_pub_range_load: Option<PubRangeAccessCert>,
    edge: &EdgeCert<'_>,
    edge_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, nodes@.len() as int),
    ensures
        ok ==> (
            (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                    spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    ),
                )]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    );
                    spec_step_inst_ct(
                        inst,
                        inst_len,
                        spec_with_pub_ranges(
                            nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        ),
                    ).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                #![trigger
                    rel_matches(spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env))).unwrap(), param_env1, s1_post),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env))).unwrap(), param_env2, s2_post)
                ]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_base = spec_instantiate_rel(
                            nodes@, func.regions@, core.regs@, core.flags, core.rip,
                            overrides@.subrange(0, ov_len as int), env,
                        );
                        let rel_pre = spec_with_pub_ranges(
                            nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        );
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                    })
                ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && next_b == (edge.target_block as int)
                    && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), next_b)
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                    && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), cur_untouched)
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s1_pre, s1_post,
                    )
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s2_pre, s2_post,
                    )
                    && #[trigger] rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env1,
                        s1_post,
                    )
                    && rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env2,
                        s2_post,
                    )
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post))
        ),
{
    if term_pub_range_load.is_some() {
        return false;
    }
    let X86Inst::Jmp { target } = inst else { return false; };
    let jmp_core = SymCoreState { rip: target, ..*core };
    let empty_hyps: &[Constraint] = &[];
    if !check_m3_edge_cert(
        func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
        None, empty_hyps, &jmp_core, overrides, ov_len, pub_ranges, pr_len, edge, edge_ranges, &[],
    ) {
        return false;
    }
    if !check_mask_subset_exec(
        m3_block_or_empty(m3_func, edge.target_block as usize).entry_untouched_regions,
        cur_untouched,
    ) {
        return false;
    }
    proof {
        reveal(spec_step_inst_ct);
        reveal(spec_step_stack_branch_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_stack_branch_obs_ct);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, nodes@,
        );
        let ovs = overrides@.subrange(0, ov_len as int);
        let prs = pub_ranges@.subrange(0, pr_len as int);
        assert forall|env: PubEnv|
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies spec_step_inst_ct(
                inst,
                inst_len,
                #[trigger] spec_with_pub_ranges(
                    nodes@, func.regions@, prs, env,
                    spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env),
                ),
            ).is_some()
        by {};

        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_post: SpecConcreteState, s2_post: SpecConcreteState|
            #![trigger
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env))).unwrap(), param_env1, s1_post),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env))).unwrap(), param_env2, s2_post)
            ]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_base = spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env,
                    );
                    let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
                    let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                    rel_matches(rel_pre, param_env1, s1_pre)
                        && rel_matches(rel_pre, param_env2, s2_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                        && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                            == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                        && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                            == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                        && rel_matches(rel_step, param_env1, s1_post)
                        && rel_matches(rel_step, param_env2, s2_post)
                })
            implies exists|next_b: int, next_env: PubEnv|
                0 <= next_b < func.blocks@.len()
                && next_b == (edge.target_block as int)
                && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), next_b)
                && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                && spec_all_constraints_hold(
                    func.blocks@[next_b].nodes@,
                    func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                    next_env,
                )
                && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), cur_untouched)
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s1_pre, s1_post,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s2_pre, s2_post,
                )
                && #[trigger] rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                    param_env1,
                    s1_post,
                )
                && rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                    param_env2,
                    s2_post,
                )
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
        by {
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, env));
            let rel_pre_b = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_pre_b);
            let rel_jmp_b = spec_instantiate_rel(nodes@, func.regions@, jmp_core.regs@, jmp_core.flags, jmp_core.rip, ovs, env);
            let rel_jmp = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_jmp_b);
            assert(rel_jmp_b.mem == rel_pre_b.mem);
            assert(rel_jmp == SpecRelState { rip: target, ..rel_pre });
            assert(spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_jmp));
            let env_s = spec_sync_rw_pub_mem(env, rel_jmp_b.mem);
            let nb = edge.target_block as int;
            let nenv = spec_canonical_block_env(*func, func.blocks@[nb], spec_subst_env(nodes@, edge.var_subst@, env_s));
            lemma_rel_subsumes_matches(
                spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                rel_jmp, param_env1, s1_post,
            );
            lemma_rel_subsumes_matches(
                spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                rel_jmp, param_env2, s2_post,
            );
            reveal(spec_step_obs_ct);
            assert(spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none());
            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1_pre);
            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2_pre);
            assert(s1_post.mem == s1_pre.mem && s2_post.mem == s2_pre.mem);
            lemma_m3_no_mem_write_invs_preserved(
                nodes@, func.regions@, func.region_invs@, env, inst, inst_len, ext,
                spec_step_obs_ct(inst, inst_len, rel_pre), s1_pre, s1_post,
            );
            lemma_m3_no_mem_write_invs_preserved(
                nodes@, func.regions@, func.region_invs@, env, inst, inst_len, ext,
                spec_step_obs_ct(inst, inst_len, rel_pre), s2_pre, s2_post,
            );
            assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_post));
            assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_post));
            assert(spec_block_header_wf(*func, func.blocks@[nb]));
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, func.blocks@[nb].nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, nenv, s1_post,
            );
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, func.blocks@[nb].nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, nenv, s2_post,
            );
            assert(rel_matches(
                spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                param_env1, s1_post,
            ));
        };
    }
    true
}

/// Proves a single `Jcc` arm post-step existential witness from M3 edge subsumption and no-write invariant preservation.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m3_jcc_arm_step_sound(
    func: FuncCert<'_>,
    m3_func: Option<M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: Seq<u8>,
    nodes: Seq<SymNode>,
    num_vars: u16,
    ovs: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    rel_pre: SpecRelState,
    dst_core: SymCoreState,
    arm_edge: EdgeCert<'_>,
    ext: ExtStepInput,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    env: PubEnv,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_post: SpecConcreteState,
    s2_post: SpecConcreteState,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_m3_func_opt_wf(func, m3_func),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        (func.entry_func_node_len as nat) <= nodes.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes, num_vars as int),
        spec_regions_wf(func.regions@, nodes.len() as int),
        spec_region_invs_basic_wf(func.region_invs@, func.regions@, nodes),
        env.vars.len() >= (func.num_func_vars as nat),
        (arm_edge.target_block as int) < func.blocks@.len(),
        spec_m3_func_opt_block_lt(m3_func, arm_edge.target_block as int),
        spec_mask_subset(spec_eff_m3_untouched(m3_func, arm_edge.target_block as int), cur_untouched),
        ({
            let rel_dst_b = spec_instantiate_rel(nodes, func.regions@, dst_core.regs@, dst_core.flags, dst_core.rip, ovs, env);
            let rel_dst = spec_with_pub_ranges(nodes, func.regions@, prs, env, rel_dst_b);
            let env_s = spec_sync_rw_pub_mem(env, rel_dst_b.mem);
            let nb = arm_edge.target_block as int;
            let nenv = spec_canonical_block_env(func, func.blocks@[nb], spec_subst_env(nodes, arm_edge.var_subst@, env_s));
            nenv.vars.len() == (func.blocks@[nb].num_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, nenv, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, nenv)
                && spec_all_constraints_hold(func.blocks@[nb].nodes@, func.blocks@[nb].assumptions@, nenv)
                && spec_regions_env_valid(func.blocks@[nb].nodes@, func.regions@, rdata_base, rdata, nenv)
                && rel_subsumes(spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func, nb, nenv), rel_dst)
                && spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_dst)
                && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
                && rel_matches(rel_pre, param_env1, s1_pre)
                && rel_matches(rel_pre, param_env2, s2_pre)
                && spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env, s1_pre)
                && spec_region_invs_hold(nodes, func.regions@, func.region_invs@, env, s2_pre)
                && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                    == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                    == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                && rel_matches(rel_dst, param_env1, s1_post)
                && rel_matches(rel_dst, param_env2, s2_post)
        }),
    ensures
        exists|next_b: int, next_env: PubEnv|
            0 <= next_b < func.blocks@.len()
            && next_b == (arm_edge.target_block as int)
            && spec_m3_func_opt_block_lt(m3_func, next_b)
            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
            && spec_all_constraints_hold(
                func.blocks@[next_b].nodes@,
                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                next_env,
            )
            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
            && spec_mask_subset(spec_eff_m3_untouched(m3_func, next_b), cur_untouched)
            && spec_untouched_mem_holds(
                func.blocks@[next_b].nodes@, func.regions@,
                spec_eff_m3_untouched(m3_func, next_b), next_env, s1_pre, s1_post,
            )
            && spec_untouched_mem_holds(
                func.blocks@[next_b].nodes@, func.regions@,
                spec_eff_m3_untouched(m3_func, next_b), next_env, s2_pre, s2_post,
            )
            && #[trigger] rel_matches(
                spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func, next_b, next_env),
                param_env1, s1_post,
            )
            && rel_matches(
                spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func, next_b, next_env),
                param_env2, s2_post,
            )
            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post),
{
    let rel_dst_b = spec_instantiate_rel(nodes, func.regions@, dst_core.regs@, dst_core.flags, dst_core.rip, ovs, env);
    let rel_dst = spec_with_pub_ranges(nodes, func.regions@, prs, env, rel_dst_b);
    let env_s = spec_sync_rw_pub_mem(env, rel_dst_b.mem);
    let nb = arm_edge.target_block as int;
    let nenv = spec_canonical_block_env(func, func.blocks@[nb], spec_subst_env(nodes, arm_edge.var_subst@, env_s));
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1_pre);
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2_pre);
    assert(s1_post.mem == s1_pre.mem && s2_post.mem == s2_pre.mem);
    lemma_rel_subsumes_matches(
        spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func, nb, nenv),
        rel_dst, param_env1, s1_post,
    );
    lemma_rel_subsumes_matches(
        spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func, nb, nenv),
        rel_dst, param_env2, s2_post,
    );
    lemma_m3_no_mem_write_invs_preserved(
        nodes, func.regions@, func.region_invs@, env, inst, inst_len, ext,
        spec_step_obs_ct(inst, inst_len, rel_pre), s1_pre, s1_post,
    );
    lemma_m3_no_mem_write_invs_preserved(
        nodes, func.regions@, func.region_invs@, env, inst, inst_len, ext,
        spec_step_obs_ct(inst, inst_len, rel_pre), s2_pre, s2_post,
    );
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    assert(spec_block_header_wf(func, func.blocks@[nb]));
    lemma_region_invs_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, nodes, func.blocks@[nb].nodes@,
        func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env, nenv, s1_post,
    );
    lemma_region_invs_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, nodes, func.blocks@[nb].nodes@,
        func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env, nenv, s2_post,
    );
    assert(rel_matches(
        spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func, nb, nenv),
        param_env1, s1_post,
    ));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn check_m3_term_jcc_const_exec(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    cc: u8,
    target: u64,
    const_val: bool,
    edge: &EdgeCert<'_>,
    edge_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, nodes@.len() as int),
        inst == (X86Inst::Jcc { cc, target }),
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                spec_eval_cond_ct(#[trigger] spec_instantiate_flags(nodes@, core.flags, env), cc) == SecBit::Public(const_val),
    ensures
        ok ==> (
            (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                    spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    ),
                )]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    );
                    spec_step_inst_ct(
                        inst,
                        inst_len,
                        spec_with_pub_ranges(
                            nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        ),
                    ).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                #![trigger
                    rel_matches(spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env))).unwrap(), param_env1, s1_post),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env))).unwrap(), param_env2, s2_post)
                ]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_base = spec_instantiate_rel(
                            nodes@, func.regions@, core.regs@, core.flags, core.rip,
                            overrides@.subrange(0, ov_len as int), env,
                        );
                        let rel_pre = spec_with_pub_ranges(
                            nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        );
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                    })
                ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && next_b == (edge.target_block as int)
                    && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), next_b)
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                    && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), cur_untouched)
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s1_pre, s1_post,
                    )
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s2_pre, s2_post,
                    )
                    && #[trigger] rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env1,
                        s1_post,
                    )
                    && rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env2,
                        s2_post,
                    )
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    let dst_rip = if const_val { target } else { fallthrough };
    let dst_core = SymCoreState { rip: dst_rip, ..*core };
    let empty_hyps: &[Constraint] = &[];
    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost prs = pub_ranges@.subrange(0, pr_len as int);
    if !check_m3_edge_cert(
        func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
        None, empty_hyps, &dst_core, overrides, ov_len, pub_ranges, pr_len, edge, edge_ranges, &[],
    ) {
        return false;
    }
    if !check_mask_subset_exec(
        m3_block_or_empty(m3_func, edge.target_block as usize).entry_untouched_regions,
        cur_untouched,
    ) {
        return false;
    }
    proof {
        reveal(spec_step_inst_ct);
        reveal(spec_step_stack_branch_ct);
        reveal(spec_step_obs_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_stack_branch_obs_ct);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, nodes@,
        );
        assert forall|env: PubEnv|
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies spec_step_inst_ct(
                inst, inst_len,
                #[trigger] spec_with_pub_ranges(
                    nodes@, func.regions@, prs, env,
                    spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env),
                ),
            ).is_some()
        by {
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            assert(spec_eval_cond_ct(rel_base.flags, cc) == SecBit::Public(const_val));
        };

        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_post: SpecConcreteState, s2_post: SpecConcreteState|
            #![trigger
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env))).unwrap(), param_env1, s1_post),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env))).unwrap(), param_env2, s2_post)
            ]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                    let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
                    let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                    rel_matches(rel_pre, param_env1, s1_pre)
                        && rel_matches(rel_pre, param_env2, s2_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                        && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                            == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                        && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                            == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                        && rel_matches(rel_step, param_env1, s1_post)
                        && rel_matches(rel_step, param_env2, s2_post)
                })
            implies exists|next_b: int, next_env: PubEnv|
                0 <= next_b < func.blocks@.len()
                && next_b == (edge.target_block as int)
                && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), next_b)
                && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                && spec_all_constraints_hold(
                    func.blocks@[next_b].nodes@,
                    func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                    next_env,
                )
                && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), cur_untouched)
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s1_pre, s1_post,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s2_pre, s2_post,
                )
                && #[trigger] rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                    param_env1, s1_post,
                )
                && rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                    param_env2, s2_post,
                )
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
        by {
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, env));
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
            let rel_d_b = spec_instantiate_rel(nodes@, func.regions@, dst_core.regs@, dst_core.flags, dst_core.rip, ovs, env);
            let rel_d = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_d_b);
            assert(rel_d_b.mem == rel_base.mem);
            assert(rel_d == SpecRelState { rip: dst_rip, ..rel_pre });
            assert(spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_d));
            assert(spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none());
            lemma_m3_jcc_arm_step_sound(
                *func, spec_m3_func_opt_of_ref(m3_func), rdata_base, rdata@, nodes@, num_vars, ovs, prs, cur_untouched,
                inst, inst_len, rel_pre, dst_core, *edge,
                ext, param_env1, param_env2, env, s1_pre, s2_pre, s1_post, s2_post,
            );
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn check_m3_term_jcc_sym_exec(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    cc: u8,
    target: u64,
    cn: u16,
    te: &EdgeCert<'_>,
    fe: &EdgeCert<'_>,
    taken_ranges: &[M3EdgeRangeMap],
    not_taken_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, nodes@.len() as int),
        inst == (X86Inst::Jcc { cc, target }),
        (cn as nat) < nodes@.len(),
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                spec_eval_cond_ct(#[trigger] spec_instantiate_flags(nodes@, core.flags, env), cc)
                    == SecBit::Public(spec_eval_abs_flag_pub(nodes@, AbsFlagPub::Sym(cn), env)),
    ensures
        ok ==> (
            (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                    spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    ),
                )]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    );
                    spec_step_inst_ct(
                        inst,
                        inst_len,
                        spec_with_pub_ranges(
                            nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        ),
                    ).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                #![trigger
                    rel_matches(spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env))).unwrap(), param_env1, s1_post),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env))).unwrap(), param_env2, s2_post)
                ]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_base = spec_instantiate_rel(
                            nodes@, func.regions@, core.regs@, core.flags, core.rip,
                            overrides@.subrange(0, ov_len as int), env,
                        );
                        let rel_pre = spec_with_pub_ranges(
                            nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        );
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                    })
                ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && (next_b == (te.target_block as int) || next_b == (fe.target_block as int))
                    && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), next_b)
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                    && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), cur_untouched)
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s1_pre, s1_post,
                    )
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s2_pre, s2_post,
                    )
                    && #[trigger] rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env1,
                        s1_post,
                    )
                    && rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env2,
                        s2_post,
                    )
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    let taken_core = SymCoreState { rip: target, ..*core };
    let not_taken_core = SymCoreState { rip: fallthrough, ..*core };
    let empty_hyps: &[Constraint] = &[];
    let hyp_t = Constraint::FlagEq { flag_node: cn, val: true };
    let hyp_f = Constraint::FlagEq { flag_node: cn, val: false };
    if !check_m3_edge_cert(
        func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
        Some(hyp_t), empty_hyps, &taken_core, overrides, ov_len, pub_ranges, pr_len, te, taken_ranges, &[],
    ) {
        return false;
    }
    if !check_mask_subset_exec(
        m3_block_or_empty(m3_func, te.target_block as usize).entry_untouched_regions,
        cur_untouched,
    ) {
        return false;
    }
    if !check_m3_edge_cert(
        func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
        Some(hyp_f), empty_hyps, &not_taken_core, overrides, ov_len, pub_ranges, pr_len, fe, not_taken_ranges, &[],
    ) {
        return false;
    }
    if !check_mask_subset_exec(
        m3_block_or_empty(m3_func, fe.target_block as usize).entry_untouched_regions,
        cur_untouched,
    ) {
        return false;
    }
    proof {
        reveal(spec_step_inst_ct);
        reveal(spec_step_stack_branch_ct);
        reveal(spec_step_obs_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_stack_branch_obs_ct);
        let ghost ovs = overrides@.subrange(0, ov_len as int);
        let ghost prs = pub_ranges@.subrange(0, pr_len as int);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, nodes@,
        );
        assert forall|env: PubEnv|
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies spec_step_inst_ct(
                inst, inst_len,
                #[trigger] spec_with_pub_ranges(
                    nodes@, func.regions@, prs, env,
                    spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env),
                ),
            ).is_some()
        by {
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            let b = spec_eval_abs_flag_pub(nodes@, AbsFlagPub::Sym(cn), env);
            assert(spec_eval_cond_ct(rel_base.flags, cc) == SecBit::Public(b));
        };

        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_post: SpecConcreteState, s2_post: SpecConcreteState|
            #![trigger
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env))).unwrap(), param_env1, s1_post),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env))).unwrap(), param_env2, s2_post)
            ]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                    let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
                    let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                    rel_matches(rel_pre, param_env1, s1_pre)
                        && rel_matches(rel_pre, param_env2, s2_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                        && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                            == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                        && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                            == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                        && rel_matches(rel_step, param_env1, s1_post)
                        && rel_matches(rel_step, param_env2, s2_post)
                })
            implies exists|next_b: int, next_env: PubEnv|
                0 <= next_b < func.blocks@.len()
                && (next_b == (te.target_block as int) || next_b == (fe.target_block as int))
                && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), next_b)
                && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                && spec_all_constraints_hold(
                    func.blocks@[next_b].nodes@,
                    func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                    next_env,
                )
                && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), cur_untouched)
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s1_pre, s1_post,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s2_pre, s2_post,
                )
                && #[trigger] rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                    param_env1, s1_post,
                )
                && rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                    param_env2, s2_post,
                )
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
        by {
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, env));
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
            let b = spec_eval_abs_flag_pub(nodes@, AbsFlagPub::Sym(cn), env);
            assert(spec_eval_cond_ct(rel_pre.flags, cc) == SecBit::Public(b));
            if b {
                assert(spec_eval_constraint(nodes@, hyp_t, env));
                let rel_t_b = spec_instantiate_rel(nodes@, func.regions@, taken_core.regs@, taken_core.flags, taken_core.rip, ovs, env);
                let rel_t = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_t_b);
                assert(rel_t_b.mem == rel_base.mem);
                assert(rel_t == SpecRelState { rip: target, ..rel_pre });
                assert(spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_t));
                assert(spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none());
                lemma_m3_jcc_arm_step_sound(
                    *func, spec_m3_func_opt_of_ref(m3_func), rdata_base, rdata@, nodes@, num_vars, ovs, prs, cur_untouched,
                    inst, inst_len, rel_pre, taken_core, *te,
                    ext, param_env1, param_env2, env, s1_pre, s2_pre, s1_post, s2_post,
                );
            } else {
                assert(spec_eval_constraint(nodes@, hyp_f, env));
                let rel_f_b = spec_instantiate_rel(nodes@, func.regions@, not_taken_core.regs@, not_taken_core.flags, not_taken_core.rip, ovs, env);
                let rel_f = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_f_b);
                assert(rel_f_b.mem == rel_base.mem);
                assert(rel_f == SpecRelState { rip: fallthrough, ..rel_pre });
                assert(spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_f));
                assert(spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none());
                lemma_m3_jcc_arm_step_sound(
                    *func, spec_m3_func_opt_of_ref(m3_func), rdata_base, rdata@, nodes@, num_vars, ovs, prs, cur_untouched,
                    inst, inst_len, rel_pre, not_taken_core, *fe,
                    ext, param_env1, param_env2, env, s1_pre, s2_pre, s1_post, s2_post,
                );
            }
        };
    }
    true
}

/// Checks conditional `Jcc` terminator under strict M3 two-trace public-condition rules
/// (rejecting any secret branch condition).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn check_m3_term_jcc(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    term_pub_range_load: Option<PubRangeAccessCert>,
    cond_node: Option<u16>,
    flag_eq_step: Option<u16>,
    taken_edge: &Option<EdgeCert<'_>>,
    not_taken_edge: &Option<EdgeCert<'_>>,
    taken_ranges: &[M3EdgeRangeMap],
    not_taken_ranges: &[M3EdgeRangeMap],
    single_trace: bool,
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, nodes@.len() as int),
    ensures
        ok ==> (
            (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                    spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    ),
                )]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    );
                    spec_step_inst_ct(
                        inst,
                        inst_len,
                        spec_with_pub_ranges(
                            nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        ),
                    ).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                #![trigger
                    rel_matches(spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env))).unwrap(), param_env1, s1_post),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env))).unwrap(), param_env2, s2_post)
                ]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_base = spec_instantiate_rel(
                            nodes@, func.regions@, core.regs@, core.flags, core.rip,
                            overrides@.subrange(0, ov_len as int), env,
                        );
                        let rel_pre = spec_with_pub_ranges(
                            nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        );
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                            && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                    })
                ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && (match *taken_edge {
                            Some(te) => next_b == (te.target_block as int),
                            None => false,
                        }
                        || match *not_taken_edge {
                            Some(nte) => next_b == (nte.target_block as int),
                            None => false,
                        })
                    && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), next_b)
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                    && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), cur_untouched)
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s1_pre, s1_post,
                    )
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s2_pre, s2_post,
                    )
                    && #[trigger] rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env1,
                        s1_post,
                    )
                    && rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env2,
                        s2_post,
                    )
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post))
        ),
{
    if term_pub_range_load.is_some() {
        return false;
    }
    let X86Inst::Jcc { cc, target } = inst else { return false; };
    let Some(cp) = eval_sym_cond_pub(nodes, num_vars, steps, core.flags, cc, cond_node, flag_eq_step) else {
        return false;
    };
    match cp {
        AbsFlagPub::Const(true) => {
            let Some(ref te) = *taken_edge else { return false; };
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) implies
                        spec_eval_cond_ct(#[trigger] spec_instantiate_flags(nodes@, core.flags, env), cc) == SecBit::Public(true)
                by {
                    assert(spec_eval_abs_flag_pub(nodes@, cp, env) == true);
                };
            }
            check_m3_term_jcc_const_exec(
                func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
                core, overrides, ov_len, pub_ranges, pr_len, cur_untouched, inst, inst_len,
                cc, target, true, te, taken_ranges,
            )
        }
        AbsFlagPub::Const(false) => {
            let Some(ref fe) = *not_taken_edge else { return false; };
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) implies
                        spec_eval_cond_ct(#[trigger] spec_instantiate_flags(nodes@, core.flags, env), cc) == SecBit::Public(false)
                by {
                    assert(spec_eval_abs_flag_pub(nodes@, cp, env) == false);
                };
            }
            check_m3_term_jcc_const_exec(
                func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
                core, overrides, ov_len, pub_ranges, pr_len, cur_untouched, inst, inst_len,
                cc, target, false, fe, not_taken_ranges,
            )
        }
        AbsFlagPub::Sym(cn) => {
            let (Some(ref te), Some(ref fe)) = (*taken_edge, *not_taken_edge) else { return false; };
            check_m3_term_jcc_sym_exec(
                func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
                core, overrides, ov_len, pub_ranges, pr_len, cur_untouched, inst, inst_len,
                cc, target, cn, te, fe, taken_ranges, not_taken_ranges,
            )
        }
    }
}

/// Checks `Fallthrough` terminator: 1 straight-line M3 step (rejecting external nonterms and `st_promote`)
/// followed by `check_m3_edge_cert`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) fn check_m3_term_fallthrough(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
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
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    last_hint: &InstCertHint,
    term_pub_range_load: Option<PubRangeAccessCert>,
    term_pub_range_write: Option<PubRangeWriteCert>,
    edge: &EdgeCert<'_>,
    edge_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        num_vars >= func.num_func_vars,
        num_vars < 65535,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(nodes@, i as nat),
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(func.regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, func.regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), func.regions@, nodes@.len() as int),
        *old(bound_load) == None,
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            !spec_is_ext_nonterm_inst(inst)
            && *final(ov_len) <= final(overrides)@.len()
            && *final(pr_len) <= MAX_PUB_RANGES
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), func.regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(func.regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), func.regions@, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (*old(cur_var) as int) <= (*final(cur_var) as int)
            && ((*final(cur_var) > *old(cur_var)) ==> (
                (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
                && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
                && spec_state_var_bounds_ok(
                    nodes@, func.regions@, *old(core), old(overrides)@.subrange(0, *old(ov_len) as int), *old(cur_var),
                )
                && spec_pub_ranges_var_bounds_ok(
                    nodes@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), *old(cur_var),
                )
            ))
            && (match *final(used_pub_r_idx) {
                None => spec_load_bind_step_ok(
                    nodes@, func.regions@, rdata_base, rdata@, steps@,
                    old(overrides)@.subrange(0, *old(ov_len) as int),
                    bctx, *old(cur_var), *final(cur_var), None, *final(bound_load),
                ),
                Some(r_idx) => (r_idx as int) < func.regions@.len()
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
            })
            && (forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext, s1),
                    eval_inst_ext_spec(inst, inst_len, ext, s2),
                    spec_m3_post_env(
                        nodes@, func.regions@, *old(core),
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        param_env1,
                        s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                            spec_instantiate_rel(
                                nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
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
                    let post_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                    let post_prs = final(pub_ranges)@.subrange(0, *final(pr_len) as int);
                    let env_ext = spec_m3_post_env(
                        nodes@, func.regions@, *old(core), old_ovs,
                        *old(cur_var), *final(cur_var), *final(bound_load), *final(used_pub_r_idx),
                        inst, inst_len, ext, env,
                    );
                    let env_ld = match *final(used_pub_r_idx) {
                        Some(r_idx) => match *final(bound_load) {
                            None => env,
                            Some(flb) => spec_bind_fresh_load_env(
                                nodes@,
                                spec_m3_step_regions(func.regions@, r_idx),
                                spec_m3_strip_secret_ovs(old_ovs, r_idx),
                                flb,
                                env,
                            ),
                        },
                        None => match *final(bound_load) {
                            None => env,
                            Some(flb) => spec_bind_fresh_load_env(nodes@, func.regions@, old_ovs, flb, env),
                        },
                    };
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_ld)
                        && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                        && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env_ld)
                        && ((*final(cur_var) > *old(cur_var)) ==> env.vars.len() >= (*final(cur_var) as nat))
                        && ((*final(used_pub_r_idx) == None) ==> spec_fresh_load_env_ok(nodes@, func.regions@, old_ovs, *final(bound_load), env_ld))
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, func.regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env1,
                            s1,
                        )
                        && rel_matches(
                            spec_with_pub_ranges(
                                nodes@, func.regions@, old_prs, env,
                                spec_instantiate_rel(nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env),
                            ),
                            param_env2,
                            s2,
                        )
                        && spec_region_invs_hold(nodes@, func.regions@, bctx.region_invs@, env, s1)
                        && spec_region_invs_hold(nodes@, func.regions@, bctx.region_invs@, env, s2)
                    ==> ({
                        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                        let rel_post = spec_instantiate_rel(nodes@, func.regions@, final(core).regs@, final(core).flags, final(core).rip, post_ovs, env_ext);
                        let rel_w_post = spec_with_pub_ranges(nodes@, func.regions@, post_prs, env_ext, rel_post);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.rip == final(core).rip
                            && opt2.unwrap().0.rip == final(core).rip
                            && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                            && (if *final(used_pub_r_idx) == None {
                                spec_region_invs_hold(nodes@, func.regions@, bctx.region_invs@, env_ext, opt1.unwrap().0)
                                && spec_region_invs_hold(nodes@, func.regions@, bctx.region_invs@, env_ext, opt2.unwrap().0)
                            } else {
                                opt1.unwrap().0.mem == s1.mem && opt2.unwrap().0.mem == s2.mem
                            })
                            && (forall|r: int, a: u64|
                                #![trigger func.regions@[r], s1.mem[a]]
                                0 <= r < func.regions@.len()
                                    && func.regions@[r].kind == RegionKind::BufferRw
                                    && spec_m3_written_region(inst, *last_hint) != Some(r as u8)
                                    && spec_region_contains(
                                        spec_region_base(nodes@, func.regions@[r], env_ext),
                                        spec_region_len(nodes@, func.regions@[r], env_ext),
                                        a,
                                    )
                                ==> opt1.unwrap().0.mem[a] == s1.mem[a] && opt2.unwrap().0.mem[a] == s2.mem[a])
                    })
                }))
            && (edge.target_block as int) < func.blocks@.len()
            && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), edge.target_block as int)
            && ({
                let post_untouched = match spec_m3_written_region(inst, *last_hint) {
                    Some(r) => spec_clear_region_bit(cur_untouched, r as int),
                    None => cur_untouched,
                };
                spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), edge.target_block as int), post_untouched)
                    && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), edge.target_block as int), cur_untouched)
            })
            && (forall|env_src: PubEnv|
                env_src.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_src)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env_src)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env_src)
                ==> ({
                    let dst = func.blocks@[edge.target_block as int];
                                        let rel_src = #[trigger] spec_instantiate_rel(
                        nodes@,
                        func.regions@,
                        final(core).regs@,
                        final(core).flags,
                        final(core).rip,
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        env_src,
                    );
                    let rel_w_src = spec_with_pub_ranges(
                        nodes@,
                        func.regions@,
                        final(pub_ranges)@.subrange(0, *final(pr_len) as int),
                        env_src,
                        rel_src,
                    );
                    let env_src_s = spec_sync_rw_pub_mem(env_src, rel_src.mem);
                    let env_dst = spec_canonical_block_env(*func, dst, spec_subst_env(nodes@, edge.var_subst@, env_src_s));
                    env_dst.vars.len() == (dst.num_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_dst, env_src)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_dst)
                        && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, env_dst)
                        && spec_regions_env_valid(dst.nodes@, func.regions@, rdata_base, rdata@, env_dst)
                        && rel_subsumes(
                            spec_eff_m3_block_entry_rel(*func, dst, spec_m3_func_opt_of_ref(m3_func), edge.target_block as int, env_dst),
                            rel_w_src,
                        )
                }))
        ),
{
    if is_ext_nonterm_inst(inst) || last_hint.st_promote.is_some() || func.regions.len() > MAX_M3_REGIONS {
        return false;
    }
    let empty_rel: &[ReleaseWitness] = &[];
    let empty_surv: &[PubRangeSurviveCert] = &[];
    let m3_last = M3InstCert {
        releases: empty_rel,
        pub_range_load: term_pub_range_load,
        pub_range_write: term_pub_range_write,
        secret_store_survive: empty_surv,
    };
    if !step_m3_inst_exec(
        nodes, num_vars, func.regions, steps, rdata_base, rdata,
        core, overrides, ov_len, pub_ranges, pr_len,
        bctx, cur_var, var_bounds, bound_load, used_pub_r_idx,
        inst, inst_len, last_hint, &m3_last,
    ) {
        return false;
    }
    let empty_hyps: &[Constraint] = &[];
    if !check_m3_edge_cert(
        func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
        None, empty_hyps, core, overrides, *ov_len, pub_ranges, *pr_len, edge, edge_ranges, &[],
    ) {
        return false;
    }
    let written_r = m3_written_region_exec(inst, last_hint);
    let post_untouched = match written_r {
        Some(r) => clear_region_bit_exec(cur_untouched, r as usize),
        None => cur_untouched,
    };
    if !check_mask_subset_exec(
        m3_block_or_empty(m3_func, edge.target_block as usize).entry_untouched_regions,
        post_untouched,
    ) {
        return false;
    }
    proof {
        assert(forall|env_src: PubEnv| spec_all_constraints_hold(nodes@, empty_hyps@, env_src));
        if let Some(r) = written_r {
            lemma_mask_subset_clear(cur_untouched, r as int);
            lemma_mask_subset_trans(
                spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), edge.target_block as int),
                post_untouched,
                cur_untouched,
            );
        }
    }
    true
}


#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
fn check_m3_term_ret_fast_exec(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    post_regs: &[AbsByte; 128],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    inst: X86Inst,
    inst_len: u64,
    exit_postcond_proofs: &[u16],
    exit_reg_eq_steps: &[Option<u16>; 128],
    exit_flag_eq_steps: [Option<u16>; 8],
    exit_ov_eq_steps: &[Option<u16>],
    exit_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        matches!(inst, X86Inst::Ret),
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        func.num_exit_vars == func.num_func_vars,
        func.entry_func_node_len as usize == func.func_nodes@.len(),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        nodes@.len() <= 65535,
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_abs_regs_wf(post_regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, nodes@.len() as int),
        exit_ov_eq_steps@.len() == func.exit_overrides@.len(),
        exit_postcond_proofs@.len() == func.postconditions@.len(),
        forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                ),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            ==> ({
                let ovs = overrides@.subrange(0, ov_len as int);
                let sprs = pub_ranges@.subrange(0, pr_len as int);
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_base);
                let ret_v_fn = spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env);
                let rel_step_base = spec_instantiate_rel(nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env);
                let rel_step_w = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_step_base);
                spec_step_inst_ct(inst, inst_len, rel_base) == Some(rel_step_base)
                    && spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_step_w)
                    && rel_step_base.mem == rel_base.mem
                    && rel_step_w.rip == ret_v_fn
                    && spec_step_obs_ct(inst, inst_len, rel_pre) == spec_step_obs_ct(inst, inst_len, rel_base)
                    && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
            }),
    ensures
        ok ==> forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                ),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            ==> ({
                let rel_base = spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                );
                let rel_pre = spec_with_pub_ranges(
                    nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                );
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env), rel_step)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> spec_func_region_invs_hold(*func, exit_env, s_post))
                    })
            }),
{
    let fn_len = func.func_nodes.len();
    proof {
        lemma_regions_wf_monotone(func.regions@, fn_len as int, nodes@.len() as int);
    }
    if m3_func_or_empty(m3_func).exit_pub_ranges.is_empty() {
        if !exit_ranges.is_empty() {
            return false;
        }
    } else if !check_no_param_ov_on_pub_range_regions_exec(overrides, ov_len, pub_ranges, pr_len) {
        return false;
    }
    let mut pci: usize = 0;
    while pci < func.postconditions.len()
        invariant
            0 <= pci <= func.postconditions@.len(),
            exit_postcond_proofs@.len() == func.postconditions@.len(),
            forall|k: int| 0 <= k < pci ==> {
                let pidx = #[trigger] exit_postcond_proofs@[k] as int;
                0 <= pidx < steps@.len() && steps@[pidx].out == func.postconditions@[k]
            },
        decreases func.postconditions@.len() - pci,
    {
        let pidx = exit_postcond_proofs[pci] as usize;
        if pidx >= steps.len() || !constraint_eq_exec(steps[pidx].out, func.postconditions[pci]) {
            return false;
        }
        pci += 1;
    }
    if !check_exit_flags_prefix_subsumes(
        func.func_nodes, nodes, num_vars, steps, func.exit_core.flags, core.flags, exit_flag_eq_steps,
    ) || !check_exit_regs_prefix_subsumes(
        func.func_nodes, nodes, num_vars, steps, &func.exit_core.regs, post_regs, exit_reg_eq_steps,
    ) || !check_exit_ovs_prefix_subsumes(
        func.func_nodes, nodes, num_vars, steps, func.regions.len(),
        func.exit_overrides, overrides, ov_len, exit_ov_eq_steps,
    ) {
        return false;
    }
    if !m3_func_or_empty(m3_func).exit_pub_ranges.is_empty() {
        proof {
            lemma_pub_ranges_wf_monotone(spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)), func.regions@, fn_len as int, nodes@.len() as int);
        }
        if !check_m3_prefix_ranges_exec(
            nodes, num_vars, func.regions, steps, pub_ranges, pr_len, m3_func_or_empty(m3_func).exit_pub_ranges, exit_ranges,
        ) {
            return false;
        }
    }
    proof {
        let ovs = overrides@.subrange(0, ov_len as int);
        let sprs = pub_ranges@.subrange(0, pr_len as int);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        assert(entry_fn =~= func.func_nodes@);
        assert forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, sprs, env,
                spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_base);
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env), rel_step)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> spec_func_region_invs_hold(*func, exit_env, s_post))
                    })
            })
        by {
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_base);
            let ret_v_fn = spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env);
            let rel_step_base = spec_instantiate_rel(nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env);
            let rel_step_w = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_step_base);
            let env_s_m1 = spec_sync_rw_pub_mem(env, rel_step_base.mem);
            let env_s_m3 = spec_sync_rw_pub_mem(env, rel_step_base.mem);
            lemma_sync_rw_pub_mem_unchanged(
                nodes@, func.regions@, post_regs@, core.flags, ret_v_fn,
                post_regs@, core.flags, ret_v_fn, ovs, env,
            );
            lemma_constraints_and_steps_same_sym(nodes@, Seq::empty(), steps@, env_s_m1, env);
            lemma_regions_prefix_env_invariant(
                func.func_nodes@, func.num_func_vars as nat, nodes@, nodes@,
                func.regions@, rdata_base, rdata@, env_s_m1, env,
            );
            assert forall|ci: int| 0 <= ci < func.postconditions@.len() implies
                #[trigger] spec_eval_constraint(func.func_nodes@, func.postconditions@[ci], env_s_m1)
            by {
                let pidx = exit_postcond_proofs@[ci] as int;
                assert(spec_eval_constraint(nodes@, steps@[pidx].out, env_s_m1));
                assert(spec_constraint_wf(func.postconditions@[ci], fn_len as int));
                let cs_one = seq![func.postconditions@[ci]];
                assert(cs_one[0] == func.postconditions@[ci]);
                assert(spec_all_constraints_hold(nodes@, cs_one, env_s_m1));
                lemma_constraints_prefix_env_invariant(
                    func.func_nodes@, func.num_exit_vars as nat, nodes@, func.func_nodes@,
                    cs_one, env_s_m1, env_s_m1,
                );
                assert(spec_all_constraints_hold(func.func_nodes@, cs_one, env_s_m1));
            };
            assert forall|a: u64| match spec_instantiate_rel(
                nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env_s_m1,
            ).mem[a] {
                SecByte::Public(v) => #[trigger] env_s_m1.rw_pub_mem[a] == v,
                _ => true,
            } by {
                lemma_all_u64_contains(a);
            };
            lemma_shared_func_rel_subsumes(
                func.func_nodes@, func.num_func_vars as nat, func.func_nodes@, nodes@,
                func.regions@, rdata_base, rdata@,
                func.exit_core.regs@, func.exit_core.flags,
                post_regs@, core.flags, ret_v_fn,
                func.exit_overrides@, ovs, env_s_m1, env_s_m1,
            );
            lemma_eval_node_same_sym(func.func_nodes@, func.ret_addr_node as nat, env_s_m1, env);
            assert(spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env_s_m1) == ret_v_fn);
            assert(spec_instantiate_rel(nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env_s_m1) == rel_step_base);
            assert(rel_subsumes(spec_func_exit_rel(*func, env_s_m1), rel_step_base));

            lemma_constraints_and_steps_same_sym(func.func_nodes@, func.postconditions@, Seq::empty(), env_s_m3, env_s_m1);
            lemma_eval_node_same_sym(func.func_nodes@, func.ret_addr_node as nat, env_s_m3, env_s_m1);
            if spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)).len() > 0 {
                assert(func.func_nodes@.subrange(0, fn_len as int) =~= func.func_nodes@);
                assert(nodes@.subrange(0, fn_len as int) =~= func.func_nodes@);
                assert forall|a: u64|
                    #[trigger] spec_addr_in_pub_ranges(func.func_nodes@, func.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)), env_s_m3, a)
                    implies spec_addr_in_pub_ranges(nodes@, func.regions@, sprs, env, a)
                by {
                    lemma_pub_ranges_prefix_env_eq(
                        func.func_nodes@, func.num_func_vars as nat,
                        func.func_nodes@, nodes@, func.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)), env_s_m3, env, a,
                    );
                };
            }
            let post_core = SymCoreState { regs: *post_regs, flags: core.flags, rip: ret_v_fn };
            lemma_m3_edge_rel_matches(
                nodes@, func.func_nodes@, func.regions@, rdata_base, rdata@,
                post_core, ovs, sprs,
                func.exit_core.regs@, func.exit_core.flags, ret_v_fn,
                func.exit_overrides@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)),
                env, env_s_m1, env_s_m3,
            );
            assert(spec_instantiate_rel(nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env) == rel_step_base);
            assert(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, env_s_m3)
                == spec_with_pub_ranges(
                    func.func_nodes@, func.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)), env_s_m3,
                    spec_func_exit_rel(*func, env_s_m3),
                ));
            assert(rel_subsumes(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, env_s_m3), rel_step_w));

            assert forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step_w, param_env, s_post)]
                spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                    && rel_matches(rel_pre, param_env, s_pre)
                    && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                        == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                    && rel_matches(rel_step_w, param_env, s_post)
                implies spec_func_region_invs_hold(*func, env_s_m3, s_post)
            by {
                lemma_m3_no_mem_write_invs_preserved(
                    nodes@, func.regions@, func.region_invs@, env, inst, inst_len, ext,
                    spec_step_obs_ct(inst, inst_len, rel_pre), s_pre, s_post,
                );
                lemma_region_invs_prefix_env_invariant(
                    entry_fn, func.num_func_vars as nat, nodes@, func.func_nodes@,
                    func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, env_s_m3, s_post,
                );
            };
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(140)]
fn check_m3_term_ret_general_exec(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    post_regs: &[AbsByte; 128],
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    inst: X86Inst,
    inst_len: u64,
    exit_extra_var_subst: &[u16],
    exit_extra_node_map: &[u16],
    exit_postcond_proofs: &[u16],
    exit_reg_eq_steps: &[Option<u16>; 128],
    exit_flag_eq_steps: [Option<u16>; 8],
    exit_ov_eq_steps: &[Option<u16>],
    exit_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        matches!(inst, X86Inst::Ret),
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        nodes@.len() <= 65535,
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_abs_regs_wf(post_regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, nodes@.len() as int),
        exit_ov_eq_steps@.len() == func.exit_overrides@.len(),
        exit_postcond_proofs@.len() == func.postconditions@.len(),
        forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                ),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            ==> ({
                let ovs = overrides@.subrange(0, ov_len as int);
                let sprs = pub_ranges@.subrange(0, pr_len as int);
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_base);
                let ret_v_fn = spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env);
                let rel_step_base = spec_instantiate_rel(nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env);
                let rel_step_w = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_step_base);
                spec_step_inst_ct(inst, inst_len, rel_base) == Some(rel_step_base)
                    && spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_step_w)
                    && rel_step_base.mem == rel_base.mem
                    && rel_step_w.rip == ret_v_fn
                    && spec_step_obs_ct(inst, inst_len, rel_pre) == spec_step_obs_ct(inst, inst_len, rel_base)
                    && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
            }),
    ensures
        ok ==> forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                ),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            ==> ({
                let rel_base = spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                );
                let rel_pre = spec_with_pub_ranges(
                    nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                );
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env), rel_step)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> spec_func_region_invs_hold(*func, exit_env, s_post))
                    })
            }),
{
    let efn_len = func.entry_func_node_len as usize;
    let fn_len = func.func_nodes.len();
    let extra_vars = (func.num_exit_vars - func.num_func_vars) as usize;
    let extra_nodes = fn_len - efn_len;
    if fn_len > MAX_BLOCK_NODES
        || exit_extra_var_subst.len() != extra_vars
        || exit_extra_node_map.len() != extra_nodes
    {
        return false;
    }
    if m3_func_or_empty(m3_func).exit_pub_ranges.is_empty() {
        if !exit_ranges.is_empty() {
            return false;
        }
    } else if !check_no_param_ov_on_pub_range_regions_exec(overrides, ov_len, pub_ranges, pr_len) {
        return false;
    }
    let mut full_vs = [0u16; 1024];
    let mut fv: usize = 0;
    while fv < (func.num_func_vars as usize)
        invariant
            0 <= fv <= (func.num_func_vars as usize),
            (func.num_func_vars as usize) <= (func.num_exit_vars as usize) <= 1024,
            efn_len <= nodes@.len(),
            efn_len <= 65535,
            forall|k: int| 0 <= k < fv ==>
                (#[trigger] full_vs@[k] as nat) < nodes@.len()
                && nodes@[full_vs@[k] as int] == (SymNode::Var(k as u16)),
        decreases (func.num_func_vars as usize) - fv,
    {
        let mut found: Option<u16> = None;
        let mut s_i: usize = 0;
        while s_i < efn_len
            invariant
                0 <= s_i <= efn_len,
                fv < 1024,
                efn_len <= nodes@.len(),
                efn_len <= 65535,
                match found {
                    None => true,
                    Some(ni) => (ni as nat) < nodes@.len() && nodes@[ni as int] == (SymNode::Var(fv as u16)),
                },
            decreases efn_len - s_i,
        {
            if sym_node_eq(nodes[s_i], SymNode::Var(fv as u16)) {
                found = Some(s_i as u16);
            }
            s_i += 1;
        }
        let Some(ni) = found else { return false; };
        full_vs[fv] = ni;
        fv += 1;
    }
    let mut ev: usize = 0;
    while ev < extra_vars
        invariant
            0 <= ev <= extra_vars,
            func.num_func_vars <= func.num_exit_vars,
            extra_vars == (func.num_exit_vars as usize) - (func.num_func_vars as usize),
            (func.num_exit_vars as usize) <= 1024,
            exit_extra_var_subst@.len() == extra_vars,
            forall|k: int| 0 <= k < (func.num_func_vars as int) ==>
                (#[trigger] full_vs@[k] as nat) < nodes@.len()
                && nodes@[full_vs@[k] as int] == (SymNode::Var(k as u16)),
            forall|k: int| (func.num_func_vars as int) <= k < (func.num_func_vars as int) + (ev as int) ==>
                #[trigger] full_vs@[k] == exit_extra_var_subst@[k - (func.num_func_vars as int)],
        decreases extra_vars - ev,
    {
        full_vs[(func.num_func_vars as usize) + ev] = exit_extra_var_subst[ev];
        ev += 1;
    }

    let mut full_nm = [0u16; MAX_BLOCK_NODES];
    let mut ni: usize = 0;
    while ni < efn_len
        invariant
            0 <= ni <= efn_len,
            efn_len <= fn_len <= MAX_BLOCK_NODES,
            efn_len <= 65535,
            forall|k: int| 0 <= k < ni ==> #[trigger] full_nm@[k] == (k as u16),
        decreases efn_len - ni,
    {
        full_nm[ni] = ni as u16;
        ni += 1;
    }
    let mut eni: usize = 0;
    while eni < extra_nodes
        invariant
            0 <= eni <= extra_nodes,
            extra_nodes == fn_len - efn_len,
            efn_len <= fn_len <= MAX_BLOCK_NODES,
            exit_extra_node_map@.len() == extra_nodes,
            forall|k: int| 0 <= k < efn_len ==> #[trigger] full_nm@[k] == (k as u16),
            forall|k: int| (efn_len as int) <= k < (efn_len as int) + (eni as int) ==>
                #[trigger] full_nm@[k] == exit_extra_node_map@[k - (efn_len as int)],
        decreases extra_nodes - eni,
    {
        full_nm[efn_len + eni] = exit_extra_node_map[eni];
        eni += 1;
    }

    proof {
        assert(func.func_nodes@.subrange(0, fn_len as int) =~= func.func_nodes@);
        lemma_regions_wf_monotone(func.regions@, efn_len as int, fn_len as int);
        lemma_regions_wf_monotone(func.regions@, efn_len as int, nodes@.len() as int);
    }
    let vs_slice = &full_vs[..func.num_exit_vars as usize];
    let nm_slice = &full_nm[..fn_len];
    if !check_node_prefix_embedding(
        func.func_nodes, fn_len, func.num_exit_vars, nodes, num_vars, vs_slice, nm_slice,
    ) {
        return false;
    }
    proof {
        assert(vs_slice@.subrange(0, func.num_exit_vars as int) =~= vs_slice@);
        assert(nm_slice@.subrange(0, fn_len as int) =~= nm_slice@);
    }
    if !check_mapped_constraints_prefix_proven(
        func.postconditions, func.postconditions.len(), fn_len, nm_slice, steps, exit_postcond_proofs,
    ) || !check_sym_flags_embed_subsumes(
        func.func_nodes, fn_len, func.num_exit_vars, nodes, num_vars,
        vs_slice, nm_slice, steps, func.exit_core.flags, core.flags, exit_flag_eq_steps,
    ) || !check_regs_embed_subsumes(
        func.func_nodes, fn_len, func.num_exit_vars, nodes, num_vars,
        vs_slice, nm_slice, steps, &func.exit_core.regs, post_regs, exit_reg_eq_steps,
    ) || !check_overrides_embed_subsumes(
        func.func_nodes, fn_len, func.num_exit_vars, nodes, num_vars,
        vs_slice, nm_slice, steps, func.regions.len(),
        func.exit_overrides, overrides, ov_len, exit_ov_eq_steps,
    ) {
        return false;
    }
    if !m3_func_or_empty(m3_func).exit_pub_ranges.is_empty() {
        if !check_m3_edge_ranges_exec(
            nodes, num_vars, func.regions, steps, pub_ranges, pr_len,
            func.func_nodes, fn_len, func.num_exit_vars, vs_slice, nm_slice,
            m3_func_or_empty(m3_func).exit_pub_ranges, exit_ranges,
        ) {
            return false;
        }
    }

    proof {
        let ovs = overrides@.subrange(0, ov_len as int);
        let sprs = pub_ranges@.subrange(0, pr_len as int);
        let entry_fn = func.func_nodes@.subrange(0, efn_len as int);
        assert forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, sprs, env,
                spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_base);
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env), rel_step)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> spec_func_region_invs_hold(*func, exit_env, s_post))
                    })
            })
        by {
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_base);
            let ret_v_fn = spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env);
            let rel_step_base = spec_instantiate_rel(nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env);
            let rel_step_w = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_step_base);
            let env_s_m1 = spec_sync_rw_pub_mem(env, rel_step_base.mem);
            let env_s_m3 = spec_sync_rw_pub_mem(env, rel_step_base.mem);
            lemma_sync_rw_pub_mem_unchanged(
                nodes@, func.regions@, post_regs@, core.flags, ret_v_fn,
                post_regs@, core.flags, ret_v_fn, ovs, env,
            );
            lemma_subst_env_same_sym(nodes@, vs_slice@, env_s_m1, env_s_m3);
            let exit_env_m1 = spec_subst_env(nodes@, vs_slice@, env_s_m1);
            let exit_env_m3 = spec_subst_env(nodes@, vs_slice@, env_s_m3);
            assert(exit_env_m1.vars == exit_env_m3.vars);
            assert(exit_env_m1.pub_mem == exit_env_m3.pub_mem);
            assert forall|k: int| 0 <= k < (func.num_func_vars as int) implies
                #[trigger] exit_env_m3.vars[k] == env.vars[k]
            by {
                reveal(spec_eval_node);
                assert(vs_slice@[k] == full_vs@[k]);
                assert(nodes@[vs_slice@[k] as int] == SymNode::Var(k as u16));
                assert(exit_env_m3.vars[k] == spec_eval_node(nodes@, vs_slice@[k] as nat, env_s_m3));
            };
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env_m3, env));
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env_m1, env));
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env_m1, env_s_m1));

            assert forall|j: int| 0 <= j < (fn_len as int) implies
                (#[trigger] nm_slice@[j] as nat) < nodes@.len()
                && spec_node_embed_step_ok(func.func_nodes@[j], j, nodes@, vs_slice@, nm_slice@)
            by {
                assert(nm_slice@[j] == full_nm@[j]);
            };

            lemma_constraints_and_steps_same_sym(nodes@, Seq::empty(), steps@, env_s_m1, env);
            lemma_regions_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, nodes@,
                func.regions@, rdata_base, rdata@, env_s_m1, env,
            );
            lemma_regions_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, func.func_nodes@,
                func.regions@, rdata_base, rdata@, env, exit_env_m1,
            );
            assert forall|ci: int| 0 <= ci < func.postconditions@.len() implies
                #[trigger] spec_eval_constraint(func.func_nodes@, func.postconditions@[ci], exit_env_m1)
            by {
                assert(spec_map_constraint(func.postconditions@[ci], nm_slice@)
                    == steps@[exit_postcond_proofs@[ci] as int].out);
                lemma_mapped_constraint_sound(
                    func.func_nodes@, fn_len as nat, func.num_exit_vars as nat,
                    nodes@, num_vars as nat, vs_slice@, nm_slice@,
                    env_s_m1, func.postconditions@[ci],
                );
            };
            lemma_constraints_and_steps_same_sym(func.func_nodes@, func.postconditions@, Seq::empty(), exit_env_m3, exit_env_m1);
            lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, exit_env_m1);
            lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, env);
            lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, func.ret_addr_node as nat, exit_env_m1, env);
            assert(spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, exit_env_m1) == ret_v_fn);
            lemma_eval_node_same_sym(func.func_nodes@, func.ret_addr_node as nat, exit_env_m3, exit_env_m1);

            assert forall|a: u64| match spec_instantiate_rel(
                nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env_s_m1,
            ).mem[a] {
                SecByte::Public(v) => #[trigger] exit_env_m1.rw_pub_mem[a] == v,
                _ => true,
            } by {
                lemma_all_u64_contains(a);
            };
            lemma_shared_func_rel_subsumes(
                entry_fn,
                func.num_func_vars as nat,
                func.func_nodes@,
                nodes@,
                func.regions@,
                rdata_base,
                rdata@,
                func.exit_core.regs@,
                func.exit_core.flags,
                post_regs@,
                core.flags,
                ret_v_fn,
                func.exit_overrides@,
                ovs,
                exit_env_m1,
                env_s_m1,
            );
            let rel_base_s = spec_instantiate_rel(nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env_s_m1);
            let rel_exit_m1 = spec_func_exit_rel(*func, exit_env_m1);
            assert(rel_subsumes(rel_exit_m1, rel_base_s));

            if spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)).len() > 0 {
                lemma_subst_env_same_sym(nodes@, vs_slice@, env_s_m3, env);
                let exit_env_env = spec_subst_env(nodes@, vs_slice@, env);
                assert forall|a: u64|
                    #[trigger] spec_addr_in_pub_ranges(func.func_nodes@, func.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)), exit_env_m3, a)
                    implies spec_addr_in_pub_ranges(nodes@, func.regions@, sprs, env, a)
                by {
                    lemma_addr_in_pub_ranges_same_sym(
                        func.func_nodes@, func.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)),
                        exit_env_m3, exit_env_env, a,
                    );
                };
            }
            let post_core = SymCoreState { regs: *post_regs, flags: core.flags, rip: ret_v_fn };
            lemma_m3_edge_rel_matches(
                nodes@, func.func_nodes@, func.regions@, rdata_base, rdata@,
                post_core, ovs, sprs,
                func.exit_core.regs@, func.exit_core.flags, ret_v_fn,
                func.exit_overrides@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)),
                env, exit_env_m1, exit_env_m3,
            );
            assert(spec_instantiate_rel(nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env) == rel_step_base);
            assert(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env_m3)
                == spec_with_pub_ranges(
                    func.func_nodes@, func.regions@, spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(m3_func)), exit_env_m3,
                    spec_func_exit_rel(*func, exit_env_m3),
                ));
            assert(rel_subsumes(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env_m3), rel_step_w));

            assert forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step_w, param_env, s_post)]
                spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                    && rel_matches(rel_pre, param_env, s_pre)
                    && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                        == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                    && rel_matches(rel_step_w, param_env, s_post)
                implies spec_func_region_invs_hold(*func, exit_env_m3, s_post)
            by {
                lemma_m3_no_mem_write_invs_preserved(
                    nodes@, func.regions@, func.region_invs@, env, inst, inst_len, ext,
                    spec_step_obs_ct(inst, inst_len, rel_pre), s_pre, s_post,
                );
                lemma_region_invs_prefix_env_invariant(
                    entry_fn, func.num_func_vars as nat, nodes@, func.func_nodes@,
                    func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, exit_env_m3, s_post,
                );
            };
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
fn check_m3_term_ret_primary(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    inst: X86Inst,
    inst_len: u64,
    rsp_hint: PubOpHint,
    ret_mem: &MemAccessCert,
    ret_val_eq_step: Option<u16>,
    new_rsp_raw_node: u16,
    new_rsp_node: u16,
    new_rsp_eq_step: Option<u16>,
    exit_extra_var_subst: &[u16],
    exit_extra_node_map: &[u16],
    exit_postcond_proofs: &[u16],
    exit_reg_eq_steps: &[Option<u16>; 128],
    exit_flag_eq_steps: [Option<u16>; 8],
    exit_ov_eq_steps: &[Option<u16>],
    exit_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        nodes@.len() <= 65535,
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                ),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            ==> ({
                let rel_base = spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                );
                let rel_pre = spec_with_pub_ranges(
                    nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                );
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env), rel_step)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> spec_func_region_invs_hold(*func, exit_env, s_post))
                    })
            }),
{
    if !matches!(inst, X86Inst::Ret) {
        return false;
    }
    let efn_len = func.entry_func_node_len as usize;
    let fn_len = func.func_nodes.len();
    proof {
        lemma_regions_wf_monotone(func.regions@, efn_len as int, nodes@.len() as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@,
            func.regions@,
            func.func_nodes@.subrange(0, efn_len as int),
            func.precond_steps@,
            nodes@,
        );
    }
    let aw_rsp = read_reg_abs_exec(&core.regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, rsp_hint) {
        return false;
    }
    if (ret_mem.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(steps, ret_mem.addr_eq_step, rsp_hint.node, ret_mem.addr_node)
    {
        return false;
    }
    if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, steps, Width::W64, ret_mem) {
        return false;
    }
    let empty_fv: &[FreshVarDecl] = &[];
    let dummy_bctx = StepBlockCtx {
        num_entry_vars: num_vars,
        fresh_vars: empty_fv,
        region_invs: func.region_invs,
    };
    let mut dummy_cv: u16 = num_vars;
    let mut ret_bound: Option<FreshLoadBind> = None;
    let Some(aw_ret_popped) = read_mem_abs_exec(
        nodes, num_vars, func.regions, steps, rdata_base, rdata, overrides, ov_len,
        dummy_bctx, &mut dummy_cv, &mut ret_bound, Width::W64, ret_mem,
    ) else { return false; };
    if ret_bound.is_some() {
        return false;
    }
    if !check_word_pub_masked(
        nodes, num_vars, steps, aw_ret_popped, Width::W64,
        PubOpHint { node: func.ret_addr_node, eq_step: ret_val_eq_step },
    ) {
        return false;
    }
    if !check_node_is_offset64(
        nodes, num_vars, steps, rsp_hint.node, 8u64, new_rsp_raw_node, new_rsp_node, new_rsp_eq_step,
    ) {
        return false;
    }
    let mut post_regs = core.regs;
    let new_rsp_aw = word_from_node_abs(new_rsp_node, nodes.len());
    write_reg_abs_exec(&mut post_regs, 4, Width::W64, true, new_rsp_aw, Ghost(nodes@.len() as int));

    if exit_ov_eq_steps.len() != func.exit_overrides.len()
        || exit_postcond_proofs.len() != func.postconditions.len()
    {
        return false;
    }
    if m3_func_or_empty(m3_func).exit_pub_ranges.is_empty() {
        if !exit_ranges.is_empty() {
            return false;
        }
    } else if !check_no_param_ov_on_pub_range_regions_exec(overrides, ov_len, pub_ranges, pr_len) {
        return false;
    }

    let ghost ovs = overrides@.subrange(0, ov_len as int);
    let ghost sprs = pub_ranges@.subrange(0, pr_len as int);

    proof {
        let entry_fn = func.func_nodes@.subrange(0, efn_len as int);
        assert forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, sprs, env,
                spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_base);
                let ret_v_fn = spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env);
                let rel_step_base = spec_instantiate_rel(nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env);
                let rel_step_w = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_step_base);
                spec_step_inst_ct(inst, inst_len, rel_base) == Some(rel_step_base)
                    && spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_step_w)
                    && rel_step_base.mem == rel_base.mem
                    && rel_step_w.rip == ret_v_fn
                    && spec_step_obs_ct(inst, inst_len, rel_pre) == spec_step_obs_ct(inst, inst_len, rel_base)
                    && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
            })
        by {
            reveal(spec_step_inst_ct);
            reveal(spec_step_stack_branch_ct);
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_stack_branch_obs_ct);
            reveal(spec_read_mem_rel);
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_base);
            let _ = spec_instantiate_word(nodes@, aw_rsp, env);
            let vrsp = spec_eval_node(nodes@, rsp_hint.node as nat, env);
            if rsp_hint.node != ret_mem.addr_node {
                assert(spec_eval_constraint(nodes@, steps@[ret_mem.addr_eq_step.unwrap() as int].out, env));
            }
            let ea = spec_eval_node(nodes@, ret_mem.addr_node as nat, env);
            assert(ea == vrsp);
            let sw_pop_ex = spec_read_mem_rel(rel_base, vrsp, Width::W64).unwrap();
            let sw_pop_abs = spec_instantiate_word(nodes@, aw_ret_popped, env);
            let ret_v = spec_eval_node(nodes@, func.ret_addr_node as nat, env);
            assert(spec_word_to_public(sw_pop_abs, Width::W64) == Some(ret_v));
            reveal(spec_word_to_public);
            assert forall|k: int| 0 <= k < 8 implies sw_pop_ex.bytes@[k] == sw_pop_abs.bytes@[k] by {
                assert(sec_byte_subsumes(sw_pop_abs.bytes@[k], sw_pop_ex.bytes@[k]));
                assert(sw_pop_abs.bytes@[k] != SecByte::Secret);
            };
            assert(sw_pop_ex.bytes@ =~= sw_pop_abs.bytes@);
            assert(sw_pop_ex.bytes == sw_pop_abs.bytes);
            assert(sw_pop_ex == sw_pop_abs);
            assert(spec_read_mem_rel(rel_pre, vrsp, Width::W64).is_some());
            let sw_pop_w = spec_read_mem_rel(rel_pre, vrsp, Width::W64).unwrap();
            assert forall|k: int| 0 <= k < 8 implies sw_pop_w.bytes@[k] == sw_pop_ex.bytes@[k] by {
                lemma_all_u64_contains((vrsp + k) as u64);
                assert(sw_pop_ex.bytes@[k] != SecByte::Secret);
            };
            assert(sw_pop_w.bytes@ =~= sw_pop_ex.bytes@);
            assert(sw_pop_w.bytes == sw_pop_ex.bytes);
            assert(sw_pop_w == sw_pop_ex);
            assert(spec_word_to_public(sw_pop_w, Width::W64) == Some(ret_v));

            lemma_eval_node_prefix(entry_fn, nodes@, func.ret_addr_node as nat, env);
            lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, env);
            let ret_v_fn = spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env);
            assert(ret_v == ret_v_fn);
            let new_rsp = spec_eval_node(nodes@, new_rsp_node as nat, env);
            let _ = spec_instantiate_word(nodes@, new_rsp_aw, env);

            let rel_step_base = spec_step_inst_ct(inst, inst_len, rel_base).unwrap();
            assert(spec_step_inst_ct(inst, inst_len, rel_pre).is_some());
            let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
            let rel_post_sym = spec_instantiate_rel(nodes@, func.regions@, post_regs@, core.flags, ret_v_fn, ovs, env);
            assert(rel_post_sym == rel_step_base);
            assert(rel_step_base.mem == rel_base.mem);
            let rel_step_w_exp = spec_with_pub_ranges(nodes@, func.regions@, sprs, env, rel_step_base);
            lemma_with_pub_ranges_same_mem(nodes@, func.regions@, sprs, env, rel_base, rel_step_base);
            assert(rel_step_w.mem == rel_step_w_exp.mem);
            assert(rel_step_w.regs =~= rel_step_w_exp.regs);
            assert(rel_step_w == rel_step_w_exp);
            assert(rel_step_w.rip == ret_v_fn);
            assert(spec_step_obs_ct(inst, inst_len, rel_pre) == spec_step_obs_ct(inst, inst_len, rel_base));
            assert(spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none());
        };
    }

    if func.num_exit_vars == func.num_func_vars
        && efn_len == fn_len
        && exit_extra_var_subst.is_empty()
        && exit_extra_node_map.is_empty()
    {
        check_m3_term_ret_fast_exec(
            func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
            core, &post_regs, overrides, ov_len, pub_ranges, pr_len, inst, inst_len,
            exit_postcond_proofs, exit_reg_eq_steps, exit_flag_eq_steps, exit_ov_eq_steps, exit_ranges,
        )
    } else {
        check_m3_term_ret_general_exec(
            func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
            core, &post_regs, overrides, ov_len, pub_ranges, pr_len, inst, inst_len,
            exit_extra_var_subst, exit_extra_node_map,
            exit_postcond_proofs, exit_reg_eq_steps, exit_flag_eq_steps, exit_ov_eq_steps, exit_ranges,
        )
    }
}

/// Checks `Ret` terminator (`use_alt_exit` selects primary vs alternate exit contract) in M3.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) fn check_m3_term_ret(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    term_pub_range_load: Option<PubRangeAccessCert>,
    use_alt_exit: bool,
    rsp_hint: PubOpHint,
    ret_mem: &MemAccessCert,
    ret_val_eq_step: Option<u16>,
    new_rsp_raw_node: u16,
    new_rsp_node: u16,
    new_rsp_eq_step: Option<u16>,
    exit_extra_var_subst: &[u16],
    exit_extra_node_map: &[u16],
    exit_postcond_proofs: &[u16],
    exit_reg_eq_steps: &[Option<u16>; 128],
    exit_flag_eq_steps: [Option<u16>; 8],
    exit_ov_eq_steps: &[Option<u16>],
    exit_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        nodes@.len() <= 65535,
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, nodes@.len() as int),
    ensures
        ok ==> (
            spec_func_exit_ok(*func, use_alt_exit)
            && (use_alt_exit ==> spec_mask_subset(spec_eff_m3_func_alt_exit_untouched(spec_m3_func_opt_of_ref(m3_func)), cur_untouched))
            && (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                    spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    ),
                )]
                env.vars.len() >= (func.num_func_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        nodes@, func.regions@, core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    );
                    let rel_pre = spec_with_pub_ranges(
                        nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                    );
                    spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                        && ({
                            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                            rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                                && spec_step_obs_ct(inst, inst_len, rel_pre).mem_write.is_none()
                                && exists|exit_env: PubEnv|
                                    exit_env.vars.len() >= (func.num_exit_vars as nat)
                                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                    && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(*func, use_alt_exit), exit_env)
                                    && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), use_alt_exit, exit_env), rel_step)
                                    && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                        #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                        spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                            && rel_matches(rel_pre, param_env, s_pre)
                                            && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                                == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                            && rel_matches(rel_step, param_env, s_post)
                                        ==> spec_func_region_invs_hold(*func, exit_env, s_post))
                        })
                }))
        ),
{
    if term_pub_range_load.is_some() {
        return false;
    }
    if use_alt_exit && !check_mask_subset_exec(m3_func_or_empty(m3_func).alt_exit_untouched_regions, cur_untouched) {
        return false;
    }
    if !use_alt_exit {
        check_m3_term_ret_primary(
            func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
            core, overrides, ov_len, pub_ranges, pr_len, inst, inst_len,
            rsp_hint, ret_mem, ret_val_eq_step,
            new_rsp_raw_node, new_rsp_node, new_rsp_eq_step,
            exit_extra_var_subst, exit_extra_node_map, exit_postcond_proofs,
            exit_reg_eq_steps, exit_flag_eq_steps, exit_ov_eq_steps, exit_ranges,
        )
    } else {
        let Some(ref alt) = func.alt_exit else { return false; };
        let alt_func = FuncCert {
            postconditions: alt.postconditions,
            exit_core: alt.exit_core,
            exit_overrides: alt.exit_overrides,
            alt_exit: None,
            ..*func
        };
        let empty_prs: &[PubMemRange] = &[];
        let alt_m3_func_val;
        let alt_m3_func: Option<&M3FuncCert<'_>> = match m3_func {
            Some(mf) => {
                alt_m3_func_val = M3FuncCert {
                    exit_pub_ranges: mf.alt_exit_pub_ranges,
                    alt_exit_pub_ranges: empty_prs,
                    alt_exit_untouched_regions: 0u64,
                    ..*mf
                };
                Some(&alt_m3_func_val)
            }
            None => None,
        };
        proof {
            lemma_alt_func_wf(*func, *alt, rdata_base, rdata@);
            assert(spec_m3_func_opt_wf(alt_func, spec_m3_func_opt_of_ref(alt_m3_func)));
        }
        let ok = check_m3_term_ret_primary(
            &alt_func, alt_m3_func, rdata_base, rdata, nodes, num_vars, steps,
            core, overrides, ov_len, pub_ranges, pr_len, inst, inst_len,
            rsp_hint, ret_mem, ret_val_eq_step,
            new_rsp_raw_node, new_rsp_node, new_rsp_eq_step,
            exit_extra_var_subst, exit_extra_node_map, exit_postcond_proofs,
            exit_reg_eq_steps, exit_flag_eq_steps, exit_ov_eq_steps, exit_ranges,
        );
        if ok {
            proof {
                        assert(spec_eff_m3_func_alt_exit_prs(spec_m3_func_opt_of_ref(m3_func))
                            == spec_eff_m3_func_exit_prs(spec_m3_func_opt_of_ref(alt_m3_func)));
                assert forall|env: PubEnv|
                    env.vars.len() >= (func.num_exit_vars as nat)
                    implies spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), true, env)
                        == #[trigger] spec_eff_m3_func_exit_rel_k(alt_func, spec_m3_func_opt_of_ref(alt_m3_func), false, env)
                by {
                    assert(spec_func_exit_rel_k(*func, true, env) == spec_func_exit_rel_k(alt_func, false, env));
                };
            }
        }
        ok
    }
}

/// Checks `Iretq` terminator for ISR handlers in M3 (requires empty exit/alt-exit `PubMemRange`s).
#[verifier::spinoff_prover]
#[verifier::rlimit(180)]
pub(crate) fn check_m3_term_iretq(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: &[u8],
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    inst: X86Inst,
    inst_len: u64,
    term_pub_range_load: Option<PubRangeAccessCert>,
    ic: &IretqCert<'_>,
    exit_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        num_vars >= func.num_func_vars,
        (func.entry_func_node_len as nat) <= nodes@.len(),
        nodes@.len() <= 65535,
        forall|i: int| 0 <= i < (func.entry_func_node_len as int) ==> #[trigger] nodes@[i] == func.func_nodes@[i],
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(core.regs@, nodes@.len() as int),
        spec_sym_flags_wf(core.flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, nodes@.len() as int),
    ensures
        ok ==> forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env,
                spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                ),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            ==> ({
                let rel_base = spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, ov_len as int), env,
                );
                let rel_pre = spec_with_pub_ranges(
                    nodes@, func.regions@, pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                );
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && #[trigger] spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && spec_isr_frame_inv_holds(*func, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> rel_matches(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env), param_env, s_post)
                                        && spec_func_region_invs_hold(*func, exit_env, s_post))
                    })
            }),
{
    if !matches!(inst, X86Inst::Iretq) {
        return false;
    }
    if term_pub_range_load.is_some()
        || !m3_func_or_empty(m3_func).exit_pub_ranges.is_empty()
        || !m3_func_or_empty(m3_func).alt_exit_pub_ranges.is_empty()
        || m3_func_or_empty(m3_func).alt_exit_untouched_regions != 0u64
        || !exit_ranges.is_empty()
    {
        return false;
    }
    if !check_term_iretq(
        func, rdata_base, rdata, nodes, num_vars, steps,
        core, overrides, ov_len, inst, inst_len, ic,
    ) {
        return false;
    }
    proof {
        let ovs = overrides@.subrange(0, ov_len as int);
        let prs = pub_ranges@.subrange(0, pr_len as int);
        assert forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, prs, env,
                spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env),
            )]
            env.vars.len() >= (func.num_func_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
                let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (func.num_exit_vars as nat)
                                && #[trigger] spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                                        && spec_isr_frame_inv_holds(*func, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> rel_matches(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env), param_env, s_post)
                                        && spec_func_region_invs_hold(*func, exit_env, s_post))
                    })
            })
        by {
            reveal(spec_step_inst_ct);
            reveal(spec_step_iret_ct);
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_iret_obs_ct);
            reveal(spec_read_mem_rel);
            reveal(spec_write_reg_rel);
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env);
            let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
            lemma_with_pub_ranges_subsumes_base(nodes@, func.regions@, prs, env, rel_base);
            assert(spec_step_inst_ct(inst, inst_len, rel_base).is_some());
            assert(spec_step_iret_ct(rel_base).is_some());
            assert(spec_word_to_public(spec_read_reg_rel(rel_base.regs, 4u8, Width::W64, true), Width::W64).is_some());
            let rsp = spec_word_to_public(spec_read_reg_rel(rel_base.regs, 4u8, Width::W64, true), Width::W64).unwrap();
            assert(spec_read_mem_rel(rel_base, rsp, Width::W64).is_some());
            assert(spec_read_mem_rel(rel_base, (rsp + 8) as u64, Width::W64).is_some());
            assert(spec_read_mem_rel(rel_base, (rsp + 16) as u64, Width::W64).is_some());
            assert(spec_read_mem_rel(rel_base, (rsp + 24) as u64, Width::W64).is_some());
            assert(spec_read_mem_rel(rel_base, (rsp + 32) as u64, Width::W64).is_some());
            let b_rip = spec_read_mem_rel(rel_base, rsp, Width::W64).unwrap();
            let b_cs = spec_read_mem_rel(rel_base, (rsp + 8) as u64, Width::W64).unwrap();
            let b_rflags = spec_read_mem_rel(rel_base, (rsp + 16) as u64, Width::W64).unwrap();
            let b_rsp = spec_read_mem_rel(rel_base, (rsp + 24) as u64, Width::W64).unwrap();
            let b_ss = spec_read_mem_rel(rel_base, (rsp + 32) as u64, Width::W64).unwrap();
            assert(spec_read_mem_rel(rel_pre, rsp, Width::W64).is_some());
            assert(spec_read_mem_rel(rel_pre, (rsp + 8) as u64, Width::W64).is_some());
            assert(spec_read_mem_rel(rel_pre, (rsp + 16) as u64, Width::W64).is_some());
            assert(spec_read_mem_rel(rel_pre, (rsp + 24) as u64, Width::W64).is_some());
            assert(spec_read_mem_rel(rel_pre, (rsp + 32) as u64, Width::W64).is_some());
            let w_rip = spec_read_mem_rel(rel_pre, rsp, Width::W64).unwrap();
            let w_cs = spec_read_mem_rel(rel_pre, (rsp + 8) as u64, Width::W64).unwrap();
            let w_rflags = spec_read_mem_rel(rel_pre, (rsp + 16) as u64, Width::W64).unwrap();
            let w_rsp = spec_read_mem_rel(rel_pre, (rsp + 24) as u64, Width::W64).unwrap();
            let w_ss = spec_read_mem_rel(rel_pre, (rsp + 32) as u64, Width::W64).unwrap();
            reveal(spec_word_to_public);
            assert forall|k: int| 0 <= k < 8 implies (
                w_rip.bytes@[k] == b_rip.bytes@[k]
                && w_cs.bytes@[k] == b_cs.bytes@[k]
                && w_rsp.bytes@[k] == b_rsp.bytes@[k]
                && w_ss.bytes@[k] == b_ss.bytes@[k]
            ) by {
                lemma_all_u64_contains((rsp + k) as u64);
                lemma_all_u64_contains(((rsp + 8) + k) as u64);
                lemma_all_u64_contains(((rsp + 24) + k) as u64);
                lemma_all_u64_contains(((rsp + 32) + k) as u64);
                assert(b_rip.bytes@[k] != SecByte::Secret);
                assert(b_cs.bytes@[k] != SecByte::Secret);
                assert(b_rsp.bytes@[k] != SecByte::Secret);
                assert(b_ss.bytes@[k] != SecByte::Secret);
            };
            assert(w_rip.bytes@ =~= b_rip.bytes@ && w_rip.bytes == b_rip.bytes && w_rip == b_rip);
            assert(w_cs.bytes@ =~= b_cs.bytes@ && w_cs.bytes == b_cs.bytes && w_cs == b_cs);
            assert(w_rsp.bytes@ =~= b_rsp.bytes@ && w_rsp.bytes == b_rsp.bytes && w_rsp == b_rsp);
            assert(w_ss.bytes@ =~= b_ss.bytes@ && w_ss.bytes == b_ss.bytes && w_ss == b_ss);
            if spec_word_to_public(b_rflags, Width::W64).is_some() {
                assert forall|k: int| 0 <= k < 8 implies w_rflags.bytes@[k] == b_rflags.bytes@[k] by {
                    lemma_all_u64_contains(((rsp + 16) + k) as u64);
                    assert(b_rflags.bytes@[k] != SecByte::Secret);
                };
                assert(w_rflags.bytes@ =~= b_rflags.bytes@ && w_rflags.bytes == b_rflags.bytes && w_rflags == b_rflags);
            }

            let rel_step_base = spec_step_inst_ct(inst, inst_len, rel_base).unwrap();
            assert(spec_step_iret_ct(rel_pre).is_some());
            let rel_step_w = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
            assert(rel_step_base.mem == rel_base.mem);
            assert(rel_step_w.mem == rel_pre.mem);
            assert(rel_step_w.mem_readable == rel_pre.mem_readable);
            assert(rel_step_base.regs.len() == 128);
            assert(rel_step_base.regs == rel_step_w.regs);
            assert(forall|i: int| 0 <= i < 128 ==> sec_byte_subsumes(#[trigger] rel_step_base.regs[i], rel_step_w.regs[i]));
            assert(rel_flags_subsumes(rel_step_base.flags, rel_step_w.flags));
            assert(sec_bit_subsumes(rel_step_base.if_flag, rel_step_w.if_flag));
            assert(rel_subsumes(rel_step_base, rel_step_w));
            assert(spec_step_obs_ct(inst, inst_len, rel_pre) == spec_step_obs_ct(inst, inst_len, rel_base));

            let exit_env = choose|exit_env: PubEnv|
                exit_env.vars.len() >= (func.num_exit_vars as nat)
                && #[trigger] spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                    #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step_base, param_env, s_post)]
                    spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                        && spec_isr_frame_inv_holds(*func, env, s_pre)
                        && rel_matches(rel_base, param_env, s_pre)
                        && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                            == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_base)))
                        && rel_matches(rel_step_base, param_env, s_post)
                    ==> rel_matches(spec_func_exit_rel(*func, exit_env), param_env, s_post)
                        && spec_func_region_invs_hold(*func, exit_env, s_post));

            assert forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                #![trigger eval_inst_ext_spec(inst, inst_len, ext, s_pre), rel_matches(rel_step_w, param_env, s_post)]
                spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s_pre)
                    && spec_isr_frame_inv_holds(*func, env, s_pre)
                    && rel_matches(rel_pre, param_env, s_pre)
                    && eval_inst_ext_spec(inst, inst_len, ext, s_pre)
                        == Some((s_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                    && rel_matches(rel_step_w, param_env, s_post)
                implies rel_matches(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env), param_env, s_post)
                    && spec_func_region_invs_hold(*func, exit_env, s_post)
            by {
                lemma_with_pub_ranges_subsumes_base(nodes@, func.regions@, prs, env, rel_base);
                lemma_rel_subsumes_matches(rel_base, rel_pre, param_env, s_pre);
                lemma_rel_subsumes_matches(rel_step_base, rel_step_w, param_env, s_post);
                assert(spec_eff_m3_func_exit_rel_k(*func, spec_m3_func_opt_of_ref(m3_func), false, exit_env) == spec_func_exit_rel(*func, exit_env));
            };
        };
    }
    true
}

/// Isolates post-store memory byte preservation across surviving `PubMemRange`s for `check_m3_term_rep_nonzero_exec`.
#[verifier::spinoff_prover]

/// No-IRQ (`hc.irq.is_none()`, `IF == 0`) arm helper for `check_m3_term_hlt`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn check_m3_term_hlt_no_irq_exec(
    funcs: &[FuncCert<'_>],
    m3_funcs: Option<&[M3FuncCert<'_>]>,
    fn_idx: usize,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    core: &SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    hc: &HltCert<'_>,
    edge_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        fn_idx < funcs@.len(),
        spec_m3_funcs_opt_len_eq(funcs@, spec_m3_funcs_opt_of_ref(m3_funcs)),
        forall|fi: int| 0 <= fi < funcs@.len() ==> spec_func_wf(#[trigger] funcs@[fi], rdata_base, rdata@),
        forall|fi: int| 0 <= fi < funcs@.len() ==> spec_m3_func_opt_wf(#[trigger] funcs@[fi], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fi)),
        spec_untouched_mask_wf(cur_untouched, funcs@[fn_idx as int].regions@),
        spec_block_header_wf(funcs@[fn_idx as int], *block),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_abs_regs_wf(core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(core.flags, block.nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), funcs@[fn_idx as int].regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(funcs@[fn_idx as int].regions@, overrides@.subrange(0, ov_len as int)),
        pr_len == 0,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), funcs@[fn_idx as int].regions@, block.nodes@.len() as int),
        matches!(inst, X86Inst::Hlt),
        edge_ranges@.len() == 0,
        hc.irq.is_none(),
        spec_m3_func_opt_block_lt(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), hc.stay_edge.target_block as int),
        spec_eff_m3_entry_prs(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), hc.stay_edge.target_block as int).len() == 0,
    ensures
        ok ==> (
            (forall|env: PubEnv, ext: ExtStepInput|
                #![trigger spec_step_inst_ext_ct(
                    inst,
                    inst_len,
                    ext,
                    spec_with_irq_rip(
                        spec_with_pub_ranges(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            pub_ranges@.subrange(0, pr_len as int), env,
                            spec_instantiate_rel(
                                block.nodes@, funcs@[fn_idx as int].regions@,
                                core.regs@, core.flags, core.rip,
                                overrides@.subrange(0, ov_len as int), env,
                            ),
                        ),
                        funcs@[fn_idx as int].expected_irq_rip,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, funcs@[fn_idx as int].regions@,
                        core.regs@, core.flags, core.rip,
                        overrides@.subrange(0, ov_len as int), env,
                    );
                    let rel_w = spec_with_pub_ranges(
                        block.nodes@, funcs@[fn_idx as int].regions@,
                        pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                    );
                    spec_step_inst_ext_ct(
                        inst,
                        inst_len,
                        ext,
                        spec_with_irq_rip(rel_w, funcs@[fn_idx as int].expected_irq_rip),
                    ).is_some()
                }))
            && (forall|entry_env: PubEnv, env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_m: SpecConcreteState, s2_m: SpecConcreteState|
                #![trigger
                    spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, env, entry_env),
                    rel_matches(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), funcs@[fn_idx as int].expected_irq_rip)).unwrap(), param_env1, s1_m),
                    rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, core.regs@, core.flags, core.rip, overrides@.subrange(0, ov_len as int), env)), funcs@[fn_idx as int].expected_irq_rip)).unwrap(), param_env2, s2_m)
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, env, entry_env)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_base = spec_instantiate_rel(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            core.regs@, core.flags, core.rip,
                            overrides@.subrange(0, ov_len as int), env,
                        );
                        let rel_w = spec_with_pub_ranges(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        );
                        let rel_pre = spec_with_irq_rip(rel_w, funcs@[fn_idx as int].expected_irq_rip);
                        let rel_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre).unwrap();
                        rel_matches(rel_w, param_env1, s1_pre)
                            && rel_matches(rel_w, param_env2, s2_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s1_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s2_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_m)
                            && rel_matches(rel_step, param_env2, s2_m)
                    })
                ==> (
                    (exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < funcs@[fn_idx as int].blocks@.len()
                        && spec_m3_func_opt_block_lt(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b)
                        && next_env.vars.len() >= (funcs@[fn_idx as int].blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, next_env, entry_env)
                        && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, next_env)
                        && spec_all_constraints_hold(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].blocks@[next_b].assumptions@.subrange(0, funcs@[fn_idx as int].blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, next_env)
                        && spec_mask_subset(spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b), cur_untouched)
                        && spec_untouched_mem_holds(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].regions@,
                            spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b),
                            next_env,
                            s1_pre,
                            s1_m,
                        )
                        && spec_untouched_mem_holds(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].regions@,
                            spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b),
                            next_env,
                            s2_pre,
                            s2_m,
                        )
                        && #[trigger] rel_matches(
                            spec_eff_m3_block_entry_rel(funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b, next_env),
                            param_env1, s1_m,
                        )
                        && rel_matches(
                            spec_eff_m3_block_entry_rel(funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b, next_env),
                            param_env2, s2_m,
                        )
                        && spec_region_invs_hold(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, next_env, s1_m)
                        && spec_region_invs_hold(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, next_env, s2_m))
                    ||
                    (funcs@[fn_idx as int].isr_frame_region.is_none()
                        && exists|isr_idx: int, pre_call_untouched: u64, env_isr: PubEnv|
                            (fn_idx as int) < isr_idx
                            && isr_idx < funcs@.len()
                                                        && spec_mask_subset(pre_call_untouched, cur_untouched)
                            && spec_untouched_mem_holds(block.nodes@, funcs@[fn_idx as int].regions@, pre_call_untouched, env, s1_pre, s1_m)
                            && spec_untouched_mem_holds(block.nodes@, funcs@[fn_idx as int].regions@, pre_call_untouched, env, s2_pre, s2_m)
                            && #[trigger] spec_m3_call_witness_valid(
                                funcs@[fn_idx as int], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int),
                                funcs@[isr_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), isr_idx), rdata_base, rdata@,
                                entry_env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_isr,
                            ))
                ))
        ),
{
    let func = &funcs[fn_idx];
    if func.uses_simd { return false; }
    let m3_func = m3_func_opt_at(m3_funcs, fn_idx);
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let ghost pre_ovs = overrides@.subrange(0, ov_len as int);
    let ghost prs = pub_ranges@.subrange(0, pr_len as int);
    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
    }
    if !abs_flag_eq_exec(core.flags.if_flag, AbsFlag::Const(false)) {
        return false;
    }
    let empty_hyps: &[Constraint] = &[];
    if !check_m3_edge_cert(
        func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
        None, empty_hyps, core, overrides, ov_len, pub_ranges, pr_len, &hc.stay_edge, edge_ranges, &[],
    ) {
        return false;
    }
    if !check_mask_subset_exec(
        m3_block_or_empty(m3_func, hc.stay_edge.target_block as usize).entry_untouched_regions,
        cur_untouched,
    ) {
        return false;
    }
    proof {
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, nodes@,
        );
        assert forall|env: PubEnv, ext: ExtStepInput|
            #![trigger spec_step_inst_ext_ct(
                inst, inst_len, ext,
                spec_with_irq_rip(
                    spec_with_pub_ranges(
                        nodes@, func.regions@, prs, env,
                        spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env),
                    ),
                    func.expected_irq_rip,
                ),
            )]
            env.vars.len() == (block.num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(nodes@, block.assumptions@, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env);
                let rel_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
                spec_step_inst_ext_ct(
                    inst, inst_len, ext, spec_with_irq_rip(rel_w, func.expected_irq_rip),
                ).is_some()
            })
        by {
            reveal(spec_step_inst_ext_ct);
            reveal(spec_step_hlt_ext_ct);
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env);
            assert(spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base) == rel_base);
        };

        assert forall|entry_env: PubEnv, env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState|
            #![trigger
                spec_env_agrees_func_prefix(func.num_func_vars as nat, env, entry_env),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env)), func.expected_irq_rip)).unwrap(), param_env1, s1_m),
                rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env)), func.expected_irq_rip)).unwrap(), param_env2, s2_m)
            ]
            env.vars.len() == (num_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env, entry_env)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(nodes@, block.assumptions@, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env);
                    let rel_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
                    let rel_pre = spec_with_irq_rip(rel_w, func.expected_irq_rip);
                    let rel_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre).unwrap();
                    rel_matches(rel_w, param_env1, s1_pre)
                        && rel_matches(rel_w, param_env2, s2_pre)
                        && spec_expected_irq_matches(*func, s1_pre)
                        && spec_expected_irq_matches(*func, s2_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                        && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                            == Some((s1_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                        && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                            == Some((s2_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                        && rel_matches(rel_step, param_env1, s1_m)
                        && rel_matches(rel_step, param_env2, s2_m)
                })
            implies exists|next_b: int, next_env: PubEnv|
                0 <= next_b < func.blocks@.len()
                && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), next_b)
                && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, entry_env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                && spec_all_constraints_hold(
                    func.blocks@[next_b].nodes@,
                    func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                    next_env,
                )
                && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), cur_untouched)
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s1_pre, s1_m,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s2_pre, s2_m,
                )
                && #[trigger] rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                    param_env1, s1_m,
                )
                && rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                    param_env2, s2_m,
                )
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
        by {
            reveal(spec_step_inst_ext_ct);
            reveal(spec_step_hlt_ext_ct);
            reveal(eval_inst_ext_spec);
            reveal(eval_hlt_iret_spec);
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            assert(empty_hyps@ =~= Seq::empty());
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, env));
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env);
            assert(spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base) == rel_base);
            assert(!s1_pre.if_flag && !s2_pre.if_flag);
            assert(s1_m == s1_pre && s2_m == s2_pre);
            let env_s = spec_sync_rw_pub_mem(env, rel_base.mem);
            let nb = hc.stay_edge.target_block as int;
            let nenv = spec_canonical_block_env(*func, func.blocks@[nb], spec_subst_env(nodes@, hc.stay_edge.var_subst@, env_s));
            lemma_rel_subsumes_matches(
                spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                rel_base, param_env1, s1_m,
            );
            lemma_rel_subsumes_matches(
                spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                rel_base, param_env2, s2_m,
            );
            assert(spec_block_header_wf(*func, func.blocks@[nb]));
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, func.blocks@[nb].nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, nenv, s1_m,
            );
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, func.blocks@[nb].nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, nenv, s2_m,
            );
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, nenv, entry_env));
            assert(rel_matches(
                spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                param_env1, s1_m,
            ));
        };
    }
    true
}

/// Interrupt-enabled (`hc.irq.is_some()`) arm helper for `check_m3_term_hlt` using 3-block proxy delegation.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn check_m3_term_hlt_irq_exec(
    funcs: &[FuncCert<'_>],
    m3_funcs: Option<&[M3FuncCert<'_>]>,
    fn_idx: usize,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    hc: &HltCert<'_>,
    single_trace: bool,
) -> (ok: bool)
    requires
        fn_idx < funcs@.len(),
        spec_m3_funcs_opt_len_eq(funcs@, spec_m3_funcs_opt_of_ref(m3_funcs)),
        forall|fi: int| 0 <= fi < funcs@.len() ==> spec_func_wf(#[trigger] funcs@[fi], rdata_base, rdata@),
        forall|fi: int| 0 <= fi < funcs@.len() ==> spec_m3_func_opt_wf(#[trigger] funcs@[fi], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fi)),
        spec_untouched_mask_wf(cur_untouched, funcs@[fn_idx as int].regions@),
        spec_block_header_wf(funcs@[fn_idx as int], *block),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), funcs@[fn_idx as int].regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(funcs@[fn_idx as int].regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        pr_len == 0,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), funcs@[fn_idx as int].regions@, block.nodes@.len() as int),
        matches!(inst, X86Inst::Hlt),
        hc.irq.is_some(),
        spec_m3_func_opt_block_lt(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), hc.stay_edge.target_block as int),
        spec_eff_m3_entry_prs(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), hc.stay_edge.target_block as int).len() == 0,
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            (forall|env: PubEnv, ext: ExtStepInput|
                #![trigger spec_step_inst_ext_ct(
                    inst,
                    inst_len,
                    ext,
                    spec_with_irq_rip(
                        spec_with_pub_ranges(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            pub_ranges@.subrange(0, pr_len as int), env,
                            spec_instantiate_rel(
                                block.nodes@, funcs@[fn_idx as int].regions@,
                                old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        funcs@[fn_idx as int].expected_irq_rip,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, funcs@[fn_idx as int].regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    let rel_w = spec_with_pub_ranges(
                        block.nodes@, funcs@[fn_idx as int].regions@,
                        pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                    );
                    spec_step_inst_ext_ct(
                        inst,
                        inst_len,
                        ext,
                        spec_with_irq_rip(rel_w, funcs@[fn_idx as int].expected_irq_rip),
                    ).is_some()
                }))
            && (forall|entry_env: PubEnv, env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_m: SpecConcreteState, s2_m: SpecConcreteState|
                #![trigger
                    spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, env, entry_env),
                    rel_matches(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), funcs@[fn_idx as int].expected_irq_rip)).unwrap(), param_env1, s1_m),
                    rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), funcs@[fn_idx as int].expected_irq_rip)).unwrap(), param_env2, s2_m)
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, env, entry_env)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_base = spec_instantiate_rel(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_w = spec_with_pub_ranges(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        );
                        let rel_pre = spec_with_irq_rip(rel_w, funcs@[fn_idx as int].expected_irq_rip);
                        let rel_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre).unwrap();
                        rel_matches(rel_w, param_env1, s1_pre)
                            && rel_matches(rel_w, param_env2, s2_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s1_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s2_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_m)
                            && rel_matches(rel_step, param_env2, s2_m)
                            && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                    })
                ==> (
                    (exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < funcs@[fn_idx as int].blocks@.len()
                        && spec_m3_func_opt_block_lt(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b)
                        && next_env.vars.len() >= (funcs@[fn_idx as int].blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, next_env, entry_env)
                        && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, next_env)
                        && spec_all_constraints_hold(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].blocks@[next_b].assumptions@.subrange(0, funcs@[fn_idx as int].blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, next_env)
                        && spec_mask_subset(spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b), cur_untouched)
                        && spec_untouched_mem_holds(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].regions@,
                            spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b),
                            next_env,
                            s1_pre,
                            s1_m,
                        )
                        && spec_untouched_mem_holds(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].regions@,
                            spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b),
                            next_env,
                            s2_pre,
                            s2_m,
                        )
                        && #[trigger] rel_matches(
                            spec_eff_m3_block_entry_rel(funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b, next_env),
                            param_env1, s1_m,
                        )
                        && rel_matches(
                            spec_eff_m3_block_entry_rel(funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b, next_env),
                            param_env2, s2_m,
                        )
                        && spec_region_invs_hold(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, next_env, s1_m)
                        && spec_region_invs_hold(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, next_env, s2_m))
                    ||
                    (funcs@[fn_idx as int].isr_frame_region.is_none()
                        && exists|isr_idx: int, pre_call_untouched: u64, env_isr: PubEnv|
                            (fn_idx as int) < isr_idx
                            && isr_idx < funcs@.len()
                                                        && spec_mask_subset(pre_call_untouched, cur_untouched)
                            && spec_untouched_mem_holds(block.nodes@, funcs@[fn_idx as int].regions@, pre_call_untouched, env, s1_pre, s1_m)
                            && spec_untouched_mem_holds(block.nodes@, funcs@[fn_idx as int].regions@, pre_call_untouched, env, s2_pre, s2_m)
                            && #[trigger] spec_m3_call_witness_valid(
                                funcs@[fn_idx as int], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int),
                                funcs@[isr_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), isr_idx), rdata_base, rdata@,
                                entry_env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_isr,
                            ))
                ))
        ),
{
    let func = &funcs[fn_idx];
    if func.uses_simd { return false; }
    let m3_func = m3_func_opt_at(m3_funcs, fn_idx);
    let stay_tb = hc.stay_edge.target_block as usize;
    let nodes = block.nodes;
    let orig_core = *core;
    let ghost pre_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
    let ghost prs = pub_ranges@.subrange(0, pr_len as int);
    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
    }

    let Some(ref irq) = hc.irq else { return false; };
    let isr_idx = irq.isr_idx as usize;
    let resume_tb = irq.resume_edge.target_block as usize;
    if isr_idx <= fn_idx || isr_idx >= funcs.len() || funcs[isr_idx].uses_simd || false
        || stay_tb >= func.blocks.len() || resume_tb >= func.blocks.len() || match m3_func { Some(mf) => resume_tb >= mf.blocks.len(), None => false }
    {
        return false;
    }
    let m3_isr_opt = m3_func_opt_at(m3_funcs, isr_idx);
    let m3_isr = &m3_func_or_empty(m3_isr_opt);
    if !m3_block_or_empty(m3_func, resume_tb).entry_pub_ranges.is_empty()
        || !m3_block_or_empty(m3_isr_opt, 0).entry_pub_ranges.is_empty()
        || !m3_isr.entry_pub_ranges.is_empty()
        || !m3_isr.exit_pub_ranges.is_empty()
        || !m3_isr.alt_exit_pub_ranges.is_empty()
    {
        return false;
    }
    if !m3_block_or_empty(m3_func, 0).entry_pub_ranges.is_empty() {
        return false;
    }
    if m3_block_or_empty(m3_func, 0).entry_untouched_regions != 0u64
        || m3_block_or_empty(m3_func, stay_tb).entry_untouched_regions != 0u64
        || m3_block_or_empty(m3_func, resume_tb).entry_untouched_regions != 0u64
        || m3_isr.alt_exit_untouched_regions != 0u64
    {
        return false;
    }

    let proxy_blocks: [BlockCert<'_>; 3] = [func.blocks[0], func.blocks[stay_tb], func.blocks[resume_tb]];
    let proxy_func = FuncCert { blocks: &proxy_blocks, ..*func };
    let proxy_funcs: [FuncCert<'_>; 2] = [proxy_func, funcs[isr_idx]];
    let proxy_hc = HltCert {
        stay_edge: EdgeCert { target_block: 1, ..hc.stay_edge },
        irq: Some(HltIrqCert {
            isr_idx: 1,
            resume_edge: EdgeCert { target_block: 2, ..irq.resume_edge },
            ..*irq
        }),
    };
    proof {
        lemma_proxy_func_wf(*func, proxy_func, stay_tb as int, resume_tb as int, rdata_base, rdata@);
        assert(forall|fi: int| 0 <= fi < proxy_funcs@.len() ==>
            spec_func_wf(#[trigger] proxy_funcs@[fi], rdata_base, rdata@));
        assert(proxy_funcs@[0].blocks@[0] == func.blocks@[0]);
    }
    if !check_term_hlt_irq_only_base(
        &proxy_funcs, 0, block, rdata_base, rdata, core, overrides, ov_len,
        inst, inst_len, &proxy_hc, single_trace,
    ) {
        return false;
    }
    proof {
        let isr = funcs@[isr_idx as int];
        assert forall|env: PubEnv, ext: ExtStepInput|
            #![trigger spec_step_inst_ext_ct(
                inst, inst_len, ext,
                spec_with_irq_rip(
                    spec_with_pub_ranges(
                        nodes@, func.regions@, prs, env,
                        spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env),
                    ),
                    func.expected_irq_rip,
                ),
            )]
            env.vars.len() == (block.num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(nodes@, block.assumptions@, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
                let rel_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
                spec_step_inst_ext_ct(
                    inst, inst_len, ext, spec_with_irq_rip(rel_w, func.expected_irq_rip),
                ).is_some()
            })
        by {
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
            assert(spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base) == rel_base);
        };

        assert forall|entry_env: PubEnv, env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState|
            #![trigger
                spec_env_agrees_func_prefix(func.num_func_vars as nat, env, entry_env),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env)), func.expected_irq_rip)).unwrap(), param_env1, s1_m),
                rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(nodes@, func.regions@, prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env)), func.expected_irq_rip)).unwrap(), param_env2, s2_m)
            ]
            env.vars.len() == (block.num_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, env, entry_env)
                && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(nodes@, block.assumptions@, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
                    let rel_w = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
                    let rel_pre = spec_with_irq_rip(rel_w, func.expected_irq_rip);
                    let rel_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre).unwrap();
                    rel_matches(rel_w, param_env1, s1_pre)
                        && rel_matches(rel_w, param_env2, s2_pre)
                        && spec_expected_irq_matches(*func, s1_pre)
                        && spec_expected_irq_matches(*func, s2_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s1_pre)
                        && spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, env, s2_pre)
                        && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                            == Some((s1_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                        && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                            == Some((s2_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                        && rel_matches(rel_step, param_env1, s1_m)
                        && rel_matches(rel_step, param_env2, s2_m)
                        && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                })
            implies (
                (exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && spec_m3_func_opt_block_lt(spec_m3_func_opt_of_ref(m3_func), next_b)
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, entry_env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                    && spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), cur_untouched)
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s1_pre, s1_m,
                    )
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b), next_env, s2_pre, s2_m,
                    )
                    && #[trigger] rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env1, s1_m,
                    )
                    && rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env2, s2_m,
                    )
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m))
                ||
                (func.isr_frame_region.is_none()
                    && exists|isr_i: int, pre_call_untouched: u64, env_isr: PubEnv|
                        (fn_idx as int) < isr_i
                        && isr_i < funcs@.len()
                                                && spec_mask_subset(pre_call_untouched, cur_untouched)
                        && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s1_pre, s1_m)
                        && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s2_pre, s2_m)
                        && #[trigger] spec_m3_call_witness_valid(
                            *func, spec_m3_func_opt_of_ref(m3_func), funcs@[isr_i], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), isr_i), rdata_base, rdata@,
                            entry_env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_isr,
                        ))
            )
        by {
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, pre_ovs, env);
            assert(spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base) == rel_base);
            if exists|pnb: int, next_env: PubEnv|
                0 <= pnb < proxy_func.blocks@.len()
                && next_env.vars.len() >= (proxy_func.blocks@[pnb].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(proxy_func.num_func_vars as nat, next_env, entry_env)
                && spec_all_constraints_hold(proxy_func.func_nodes@, proxy_func.preconditions@, next_env)
                && spec_all_constraints_hold(
                    proxy_func.blocks@[pnb].nodes@,
                    proxy_func.blocks@[pnb].assumptions@.subrange(0, proxy_func.blocks@[pnb].num_entry_assumptions as int),
                    next_env,
                )
                && spec_regions_env_valid(proxy_func.blocks@[pnb].nodes@, proxy_func.regions@, rdata_base, rdata@, next_env)
                && #[trigger] rel_matches(spec_block_entry_rel(proxy_func, proxy_func.blocks@[pnb], next_env), param_env1, s1_m)
                && rel_matches(spec_block_entry_rel(proxy_func, proxy_func.blocks@[pnb], next_env), param_env2, s2_m)
                && spec_region_invs_hold(proxy_func.blocks@[pnb].nodes@, proxy_func.regions@, proxy_func.region_invs@, next_env, s1_m)
                && spec_region_invs_hold(proxy_func.blocks@[pnb].nodes@, proxy_func.regions@, proxy_func.region_invs@, next_env, s2_m)
            {
                let (pnb, next_env) = choose|pnb: int, next_env: PubEnv|
                    0 <= pnb < proxy_func.blocks@.len()
                    && next_env.vars.len() >= (proxy_func.blocks@[pnb].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(proxy_func.num_func_vars as nat, next_env, entry_env)
                    && spec_all_constraints_hold(proxy_func.func_nodes@, proxy_func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        proxy_func.blocks@[pnb].nodes@,
                        proxy_func.blocks@[pnb].assumptions@.subrange(0, proxy_func.blocks@[pnb].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(proxy_func.blocks@[pnb].nodes@, proxy_func.regions@, rdata_base, rdata@, next_env)
                    && #[trigger] rel_matches(spec_block_entry_rel(proxy_func, proxy_func.blocks@[pnb], next_env), param_env1, s1_m)
                    && rel_matches(spec_block_entry_rel(proxy_func, proxy_func.blocks@[pnb], next_env), param_env2, s2_m)
                    && spec_region_invs_hold(proxy_func.blocks@[pnb].nodes@, proxy_func.regions@, proxy_func.region_invs@, next_env, s1_m)
                    && spec_region_invs_hold(proxy_func.blocks@[pnb].nodes@, proxy_func.regions@, proxy_func.region_invs@, next_env, s2_m);
                let next_b = if pnb == 0 { 0int } else if pnb == 1 { stay_tb as int } else { resume_tb as int };
                assert(proxy_func.blocks@[pnb] == func.blocks@[next_b]);
                assert(spec_block_entry_rel(proxy_func, proxy_func.blocks@[pnb], next_env)
                    == spec_block_entry_rel(*func, func.blocks@[next_b], next_env));
                assert(spec_eff_m3_entry_prs(spec_m3_func_opt_of_ref(m3_func), next_b).len() == 0);
                assert(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b) == 0u64);
                lemma_mask_subset_zero(cur_untouched);
                lemma_untouched_mem_holds_zero(
                    func.blocks@[next_b].nodes@, func.regions@, next_env, s1_pre, s1_m,
                );
                lemma_untouched_mem_holds_zero(
                    func.blocks@[next_b].nodes@, func.regions@, next_env, s2_pre, s2_m,
                );
                assert(spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env)
                    == spec_block_entry_rel(*func, func.blocks@[next_b], next_env));
                assert(rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                    param_env1, s1_m,
                ));
            } else {
                let (pisr, env_isr) = choose|pisr: int, env_isr: PubEnv|
                    0 < pisr && pisr < proxy_funcs@.len()
                    && #[trigger] spec_call_witness_valid(
                        proxy_func, proxy_funcs@[pisr], rdata_base, rdata@,
                        entry_env, param_env1, param_env2, s1_m, s2_m, env_isr,
                    );
                assert(pisr == 1);
                assert(proxy_funcs@[pisr] == isr);
                let ghost m3_isr_opt_spec = spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), isr_idx as int);
                assert(!isr.uses_simd);
                assert(spec_eff_m3_entry_prs(m3_isr_opt_spec, 0).len() == 0);
                lemma_with_pub_ranges_empty(isr.blocks@[0].nodes@, isr.regions@, env_isr, spec_block_entry_rel(isr, isr.blocks@[0], env_isr));
                assert(spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr)
                    == spec_block_entry_rel(isr, isr.blocks@[0], env_isr));
                assert(spec_eff_m3_func_alt_exit_untouched(m3_isr_opt_spec) == 0u64);
                assert(spec_eff_m3_func_exit_prs(m3_isr_opt_spec).len() == 0);
                assert(spec_eff_m3_func_alt_exit_prs(m3_isr_opt_spec).len() == 0);

                assert forall|use_alt: bool, s1_cal_ret: SpecConcreteState, s2_cal_ret: SpecConcreteState, exit_cal_env: PubEnv|
                    #![trigger
                        rel_matches(spec_eff_m3_func_exit_rel_k(isr, m3_isr_opt_spec, use_alt, exit_cal_env), s1_m.regs, s1_cal_ret),
                        rel_matches(spec_eff_m3_func_exit_rel_k(isr, m3_isr_opt_spec, use_alt, exit_cal_env), s2_m.regs, s2_cal_ret)
                    ]
                    spec_func_exit_ok(isr, use_alt)
                        && s1_cal_ret.rip == spec_eval_node(isr.func_nodes@, isr.ret_addr_node as nat, env_isr)
                        && s2_cal_ret.rip == spec_eval_node(isr.func_nodes@, isr.ret_addr_node as nat, env_isr)
                        && s1_cal_ret.mem_dma == s1_m.mem_dma
                        && s2_cal_ret.mem_dma == s2_m.mem_dma
                        && exit_cal_env.vars.len() >= (isr.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(isr.num_func_vars as nat, exit_cal_env, env_isr)
                        && spec_all_constraints_hold(isr.func_nodes@, spec_func_exit_postconditions(isr, use_alt), exit_cal_env)
                        && rel_matches(spec_eff_m3_func_exit_rel_k(isr, m3_isr_opt_spec, use_alt, exit_cal_env), s1_m.regs, s1_cal_ret)
                        && rel_matches(spec_eff_m3_func_exit_rel_k(isr, m3_isr_opt_spec, use_alt, exit_cal_env), s2_m.regs, s2_cal_ret)
                        && spec_func_region_invs_hold(isr, exit_cal_env, s1_cal_ret)
                        && spec_func_region_invs_hold(isr, exit_cal_env, s2_cal_ret)
                        && (forall|a: u64| !#[trigger] spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr).mem_writable[a] && !s1_m.mem_dma[a] ==>
                            s1_cal_ret.mem[a] == s1_m.mem[a])
                        && (forall|a: u64| !#[trigger] spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr).mem_writable[a] && !s2_m.mem_dma[a] ==>
                            s2_cal_ret.mem[a] == s2_m.mem[a])
                        && (forall|a: u64|
                            !#[trigger] spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr).mem_writable[a]
                                && s1_m.mem_dma[a] == s2_m.mem_dma[a]
                                && s1_m.mem[a] == s2_m.mem[a]
                            ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
                        && (s1_m == s2_m ==> s1_cal_ret == s2_cal_ret)
                        && (use_alt ==> (
                            spec_untouched_mem_holds(
                                isr.func_nodes@,
                                isr.regions@,
                                spec_eff_m3_func_alt_exit_untouched(m3_isr_opt_spec),
                                exit_cal_env,
                                SpecConcreteState {
                                    mem_readable: spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr).mem_readable,
                                    mem_writable: spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr).mem_writable,
                                    mem_sink: spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr).mem_sink,
                                    ..s1_m
                                },
                                s1_cal_ret,
                            )
                            && spec_untouched_mem_holds(
                                isr.func_nodes@,
                                isr.regions@,
                                spec_eff_m3_func_alt_exit_untouched(m3_isr_opt_spec),
                                exit_cal_env,
                                SpecConcreteState {
                                    mem_readable: spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr).mem_readable,
                                    mem_writable: spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr).mem_writable,
                                    mem_sink: spec_eff_m3_block_entry_rel(isr, isr.blocks@[0], m3_isr_opt_spec, 0, env_isr).mem_sink,
                                    ..s2_m
                                },
                                s2_cal_ret,
                            )
                        ))
                    implies spec_m3_call_return_continues(
                        *func, spec_m3_func_opt_of_ref(m3_func), rdata_base, rdata@, entry_env, param_env1, param_env2,
                        0u64, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
                    )
                by {
                    lemma_with_pub_ranges_empty(
                        isr.func_nodes@, isr.regions@, exit_cal_env, spec_func_exit_rel_k(isr, use_alt, exit_cal_env),
                    );
                    assert(spec_eff_m3_func_exit_rel_k(isr, m3_isr_opt_spec, use_alt, exit_cal_env)
                        == spec_func_exit_rel_k(isr, use_alt, exit_cal_env));
                    assert(rel_matches(spec_func_exit_rel_k(isr, use_alt, exit_cal_env), s1_m.regs, s1_cal_ret));
                    assert(rel_matches(spec_func_exit_rel_k(isr, use_alt, exit_cal_env), s2_m.regs, s2_cal_ret));
                    assert(spec_call_return_continues(
                        proxy_func, rdata_base, rdata@, entry_env, param_env1, param_env2, s1_m, s2_m, s1_cal_ret, s2_cal_ret,
                    ));
                    let s1_res = SpecConcreteState { mem_readable: s1_m.mem_readable, mem_writable: s1_m.mem_writable, mem_sink: s1_m.mem_sink, ..s1_cal_ret };
                    let s2_res = SpecConcreteState { mem_readable: s2_m.mem_readable, mem_writable: s2_m.mem_writable, mem_sink: s2_m.mem_sink, ..s2_cal_ret };
                    let (pnb, next_env) = choose|pnb: int, next_env: PubEnv|
                        0 <= pnb < proxy_func.blocks@.len()
                        && next_env.vars.len() >= (proxy_func.blocks@[pnb].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(proxy_func.num_func_vars as nat, next_env, entry_env)
                        && spec_all_constraints_hold(proxy_func.func_nodes@, proxy_func.preconditions@, next_env)
                        && spec_all_constraints_hold(
                            proxy_func.blocks@[pnb].nodes@,
                            proxy_func.blocks@[pnb].assumptions@.subrange(0, proxy_func.blocks@[pnb].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(proxy_func.blocks@[pnb].nodes@, proxy_func.regions@, rdata_base, rdata@, next_env)
                        && #[trigger] rel_matches(spec_block_entry_rel(proxy_func, proxy_func.blocks@[pnb], next_env), param_env1, s1_res)
                        && rel_matches(spec_block_entry_rel(proxy_func, proxy_func.blocks@[pnb], next_env), param_env2, s2_res)
                        && spec_region_invs_hold(proxy_func.blocks@[pnb].nodes@, proxy_func.regions@, proxy_func.region_invs@, next_env, s1_res)
                        && spec_region_invs_hold(proxy_func.blocks@[pnb].nodes@, proxy_func.regions@, proxy_func.region_invs@, next_env, s2_res);
                    let next_b = if pnb == 0 { 0int } else if pnb == 1 { stay_tb as int } else { resume_tb as int };
                    assert(proxy_func.blocks@[pnb] == func.blocks@[next_b]);
                    assert(spec_block_entry_rel(proxy_func, proxy_func.blocks@[pnb], next_env)
                        == spec_block_entry_rel(*func, func.blocks@[next_b], next_env));
                    assert(spec_eff_m3_entry_prs(spec_m3_func_opt_of_ref(m3_func), next_b).len() == 0);
                    assert(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), next_b) == 0u64);
                    lemma_mask_subset_zero(0u64);
                    lemma_untouched_mem_holds_zero(
                        func.blocks@[next_b].nodes@, func.regions@, next_env, s1_m, s1_res,
                    );
                    lemma_untouched_mem_holds_zero(
                        func.blocks@[next_b].nodes@, func.regions@, next_env, s2_m, s2_res,
                    );
                    assert(spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env)
                        == spec_block_entry_rel(*func, func.blocks@[next_b], next_env));
                    assert(rel_matches(
                        spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], spec_m3_func_opt_of_ref(m3_func), next_b, next_env),
                        param_env1, s1_res,
                    ));
                };
                lemma_mask_subset_zero(cur_untouched);
                lemma_untouched_mem_holds_zero(block.nodes@, func.regions@, env, s1_pre, s1_m);
                lemma_untouched_mem_holds_zero(block.nodes@, func.regions@, env, s2_pre, s2_m);
                assert(spec_m3_call_witness_valid(
                    *func, spec_m3_func_opt_of_ref(m3_func), funcs@[isr_idx as int], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), isr_idx as int), rdata_base, rdata@,
                    entry_env, param_env1, param_env2, 0u64, s1_m, s2_m, env_isr,
                ));
            }
        };
    }
    true
}

/// Checks `Hlt` (`0xf4`) terminator in M3 (requires empty active/outgoing/ISR `PubMemRange`s).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn check_m3_term_hlt(
    funcs: &[FuncCert<'_>],
    m3_funcs: Option<&[M3FuncCert<'_>]>,
    fn_idx: usize,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    term_pub_range_load: Option<PubRangeAccessCert>,
    hc: &HltCert<'_>,
    edge_ranges: &[M3EdgeRangeMap],
    edge2_ranges: &[M3EdgeRangeMap],
    single_trace: bool,
) -> (ok: bool)
    requires
        fn_idx < funcs@.len(),
        spec_m3_funcs_opt_len_eq(funcs@, spec_m3_funcs_opt_of_ref(m3_funcs)),
        forall|fi: int| 0 <= fi < funcs@.len() ==> spec_func_wf(#[trigger] funcs@[fi], rdata_base, rdata@),
        forall|fi: int| 0 <= fi < funcs@.len() ==> spec_m3_func_opt_wf(#[trigger] funcs@[fi], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fi)),
        spec_untouched_mask_wf(cur_untouched, funcs@[fn_idx as int].regions@),
        spec_block_header_wf(funcs@[fn_idx as int], *block),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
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
            (forall|env: PubEnv, ext: ExtStepInput|
                #![trigger spec_step_inst_ext_ct(
                    inst,
                    inst_len,
                    ext,
                    spec_with_irq_rip(
                        spec_with_pub_ranges(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            pub_ranges@.subrange(0, pr_len as int), env,
                            spec_instantiate_rel(
                                block.nodes@, funcs@[fn_idx as int].regions@,
                                old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            ),
                        ),
                        funcs@[fn_idx as int].expected_irq_rip,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, funcs@[fn_idx as int].regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    let rel_w = spec_with_pub_ranges(
                        block.nodes@, funcs@[fn_idx as int].regions@,
                        pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                    );
                    spec_step_inst_ext_ct(
                        inst,
                        inst_len,
                        ext,
                        spec_with_irq_rip(rel_w, funcs@[fn_idx as int].expected_irq_rip),
                    ).is_some()
                }))
            && (forall|entry_env: PubEnv, env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_m: SpecConcreteState, s2_m: SpecConcreteState|
                #![trigger
                    spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, env, entry_env),
                    rel_matches(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), funcs@[fn_idx as int].expected_irq_rip)).unwrap(), param_env1, s1_m),
                    rel_matches(spec_step_inst_ext_ct(inst, inst_len, ext, spec_with_irq_rip(spec_with_pub_ranges(block.nodes@, funcs@[fn_idx as int].regions@, pub_ranges@.subrange(0, pr_len as int), env, spec_instantiate_rel(block.nodes@, funcs@[fn_idx as int].regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), funcs@[fn_idx as int].expected_irq_rip)).unwrap(), param_env2, s2_m)
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, env, entry_env)
                    && spec_pub_mem_matches_rdata(rdata_base, rdata@, env.pub_mem)
                    && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_base = spec_instantiate_rel(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_w = spec_with_pub_ranges(
                            block.nodes@, funcs@[fn_idx as int].regions@,
                            pub_ranges@.subrange(0, pr_len as int), env, rel_base,
                        );
                        let rel_pre = spec_with_irq_rip(rel_w, funcs@[fn_idx as int].expected_irq_rip);
                        let rel_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre).unwrap();
                        rel_matches(rel_w, param_env1, s1_pre)
                            && rel_matches(rel_w, param_env2, s2_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s1_pre)
                            && spec_expected_irq_matches(funcs@[fn_idx as int], s2_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_m, spec_step_obs_ext_ct(inst, inst_len, ext, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_m)
                            && rel_matches(rel_step, param_env2, s2_m)
                            && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                    })
                ==> (
                    (exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < funcs@[fn_idx as int].blocks@.len()
                        && spec_m3_func_opt_block_lt(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b)
                        && next_env.vars.len() >= (funcs@[fn_idx as int].blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(funcs@[fn_idx as int].num_func_vars as nat, next_env, entry_env)
                        && spec_all_constraints_hold(funcs@[fn_idx as int].func_nodes@, funcs@[fn_idx as int].preconditions@, next_env)
                        && spec_all_constraints_hold(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].blocks@[next_b].assumptions@.subrange(0, funcs@[fn_idx as int].blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, rdata_base, rdata@, next_env)
                        && spec_mask_subset(spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b), cur_untouched)
                        && spec_untouched_mem_holds(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].regions@,
                            spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b),
                            next_env,
                            s1_pre,
                            s1_m,
                        )
                        && spec_untouched_mem_holds(
                            funcs@[fn_idx as int].blocks@[next_b].nodes@,
                            funcs@[fn_idx as int].regions@,
                            spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b),
                            next_env,
                            s2_pre,
                            s2_m,
                        )
                        && #[trigger] rel_matches(
                            spec_eff_m3_block_entry_rel(funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b, next_env),
                            param_env1, s1_m,
                        )
                        && rel_matches(
                            spec_eff_m3_block_entry_rel(funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[next_b], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), next_b, next_env),
                            param_env2, s2_m,
                        )
                        && spec_region_invs_hold(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, next_env, s1_m)
                        && spec_region_invs_hold(funcs@[fn_idx as int].blocks@[next_b].nodes@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].region_invs@, next_env, s2_m))
                    ||
                    (funcs@[fn_idx as int].isr_frame_region.is_none()
                        && exists|isr_idx: int, pre_call_untouched: u64, env_isr: PubEnv|
                            (fn_idx as int) < isr_idx
                            && isr_idx < funcs@.len()
                                                        && spec_mask_subset(pre_call_untouched, cur_untouched)
                            && spec_untouched_mem_holds(block.nodes@, funcs@[fn_idx as int].regions@, pre_call_untouched, env, s1_pre, s1_m)
                            && spec_untouched_mem_holds(block.nodes@, funcs@[fn_idx as int].regions@, pre_call_untouched, env, s2_pre, s2_m)
                            && #[trigger] spec_m3_call_witness_valid(
                                funcs@[fn_idx as int], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int),
                                funcs@[isr_idx], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), isr_idx), rdata_base, rdata@,
                                entry_env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_isr,
                            ))
                ))
        ),
{
    if !matches!(inst, X86Inst::Hlt)
        || term_pub_range_load.is_some()
        || pr_len != 0
        || !edge_ranges.is_empty()
        || !edge2_ranges.is_empty()
    {
        return false;
    }
    let m3_func = m3_func_opt_at(m3_funcs, fn_idx);
    let stay_tb = hc.stay_edge.target_block as usize;
    if match m3_func { Some(mf) => stay_tb >= mf.blocks.len(), None => false } || !m3_block_or_empty(m3_func, stay_tb).entry_pub_ranges.is_empty() {
        return false;
    }
    if hc.irq.is_none() {
        check_m3_term_hlt_no_irq_exec(
            funcs, m3_funcs, fn_idx, block, rdata_base, rdata,
            core, overrides, *ov_len, pub_ranges, pr_len, cur_untouched, inst, inst_len, hc, edge_ranges,
        )
    } else {
        check_m3_term_hlt_irq_exec(
            funcs, m3_funcs, fn_idx, block, rdata_base, rdata,
            core, overrides, ov_len, pub_ranges, pr_len, cur_untouched, inst, inst_len, hc, single_trace,
        )
    }
}

/// Checks `Ud2` trap unreachability terminator in M3.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(crate) fn check_m3_term_ud2(
    block: &BlockCert<'_>,
    inst: X86Inst,
    term_pub_range_load: Option<PubRangeAccessCert>,
    uc: &Ud2Cert,
    Ghost(rdata_base): Ghost<u64>,
    Ghost(rdata): Ghost<Seq<u8>>,
) -> (ok: bool)
    requires
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
    ensures
        ok ==> (
            matches!(inst, X86Inst::Ud2)
            && forall|e: PubEnv|
                spec_env_rdata_ok(rdata_base, rdata, e)
                && #[trigger] spec_all_constraints_hold(block.nodes@, block.assumptions@, e) ==> false
        ),
{
    if term_pub_range_load.is_some() {
        return false;
    }
    check_term_ud2(block, inst, uc, Ghost(rdata_base), Ghost(rdata))
}


} // verus!
