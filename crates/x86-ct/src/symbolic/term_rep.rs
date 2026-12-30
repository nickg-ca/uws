//! Unified `rep movs*` / `rep stos*` terminator verification isolating all 4 handlers
//! (`done`, `std`, `pub_src`, and Rule B5 `strided_copy`) as separate `spinoff_prover` helpers.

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

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(crate) fn step_rep_body_exec(
    func: &FuncCert<'_>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    inst: X86Inst,
    inst_len: u64,
    is_movs: bool,
    width: Width,
    df_b: bool,
    rc: &RepCert<'_>,
) -> (res: (bool, Option<FreshLoadBind>))
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        spec_block_header_wf(*func, *block),
        block.num_vars < 65535,
        block.nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        old(core).flags.df == AbsFlag::Const(df_b),
        (is_movs && inst == (X86Inst::RepMovs { width })) || (!is_movs && inst == (X86Inst::RepStos { width })),
        (rc.zero_node as nat) < block.nodes@.len(),
        block.nodes@[rc.zero_node as int] == SymNode::Const(0),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        res.0 ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, block.nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, block.nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int)
            && spec_overrides_default_compat(func.regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && (match res.1 {
                None => true,
                Some(flb) =>
                    spec_load_bind_step_ok(
                        block.nodes@,
                        func.regions@,
                        rdata_base,
                        rdata@,
                        rc.body_steps@,
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        StepBlockCtx {
                            num_entry_vars: block.num_entry_vars,
                            fresh_vars: block.fresh_vars,
                            region_invs: func.region_invs,
                        },
                        *old(cur_var),
                        *final(cur_var),
                        None,
                        Some(flb),
                    )
                    && (rc.rcx_hint.node as nat) < block.nodes@.len()
                    && spec_node_var_bound(block.nodes@, flb.addr_node as nat) <= *old(cur_var)
                    && spec_node_var_bound(block.nodes@, rc.rcx_hint.node as nat) <= *old(cur_var)
                    && spec_state_var_bounds_ok(
                        block.nodes@,
                        func.regions@,
                        *old(core),
                        old(overrides)@.subrange(0, *old(ov_len) as int),
                        *old(cur_var),
                    ),
            })
            && (forall|env: PubEnv|
                env.vars.len() == (block.num_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                ==> spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, env)
                    && spec_step_inst_ct(
                        inst,
                        inst_len,
                        #[trigger] spec_instantiate_rel(
                            block.nodes@,
                            func.regions@,
                            old(core).regs@,
                            old(core).flags,
                            old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int),
                            env,
                        ),
                    ).is_some())
            && (forall|e_body: PubEnv|
                e_body.vars.len() == (block.num_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, e_body)
                    && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e_body)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, e_body)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, e_body) != 0u64
                    && spec_fresh_load_env_ok(block.nodes@, func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int), res.1, e_body)
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), e_body,
                    );
                    spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                        && ({
                            let rel_stepped = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                            let e_post = spec_sync_rw_pub_mem(e_body, rel_stepped.mem);
                            let rel_body = spec_instantiate_rel(
                                block.nodes@, func.regions@, final(core).regs@, final(core).flags, final(core).rip,
                                final(overrides)@.subrange(0, *final(ov_len) as int), e_post,
                            );
                            rel_subsumes(rel_body, rel_stepped)
                                && spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_post)
                                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, e_post)
                                && spec_rel_step_preserves_invs(
                                    block.nodes@, func.regions@, func.region_invs@, e_body, e_post, rel_pre, rel_stepped, inst, inst_len,
                                )
                        })
                }))
        ),
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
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
    let aw_rcx = read_reg_abs_exec(&core.regs, 1, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rcx, Width::W64, rc.rcx_hint) {
        return (false, None);
    }
    let curr_rip = core.rip;
    let ghost orig_core = *core;
    let ghost orig_ovs = overrides@.subrange(0, *old(ov_len) as int);
    let pre_cur_var = *cur_var;
    let mut rep_bound_load: Option<FreshLoadBind> = None;
    let arm_ne = Constraint::Ne { a: rc.rcx_hint.node, b: rc.zero_node };
    let empty_hyps: &[Constraint] = &[];

    if !check_hyp_list_valid(
        nodes,
        num_vars,
        steps,
        Some(arm_ne),
        empty_hyps,
        rc.body_hyps,
        rc.body_hyp_sources,
        rc.body_steps,
    ) {
        return (false, None);
    }
    let wb_u64 = width.byte_len() as u64;
    let step_u64 = if df_b { 0u64.wrapping_sub(wb_u64) } else { wb_u64 };

    let (Some(h_rdi), Some(mc_dst)) = (rc.rdi_hint, rc.dst_mem) else { return (false, None); };
    let aw_rdi = read_reg_abs_exec(&core.regs, 7, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, rc.body_steps, aw_rdi, Width::W64, h_rdi) {
        return (false, None);
    }
    if (mc_dst.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(rc.body_steps, mc_dst.addr_eq_step, h_rdi.node, mc_dst.addr_node)
    {
        return (false, None);
    }
    if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps, width, &mc_dst) {
        return (false, None);
    }
    if !check_node_is_offset64(
        nodes, num_vars, rc.body_steps, h_rdi.node, step_u64,
        rc.new_rdi_raw_node, rc.new_rdi_node, rc.new_rdi_eq_step,
    ) {
        return (false, None);
    }
    if !check_node_is_offset64(
        nodes, num_vars, rc.body_steps, rc.rcx_hint.node, 0u64.wrapping_sub(1u64),
        rc.new_rcx_raw_node, rc.new_rcx_node, rc.new_rcx_eq_step,
    ) {
        return (false, None);
    }

    let bctx = StepBlockCtx {
        num_entry_vars: block.num_entry_vars,
        fresh_vars: block.fresh_vars,
        region_invs: func.region_invs,
    };
    let mut aw_rsi_saved = word_secret_abs();
    let aw_val = if is_movs {
        let (Some(h_rsi), Some(mc_src)) = (rc.rsi_hint, rc.src_mem) else { return (false, None); };
        let aw_rsi = read_reg_abs_exec(&core.regs, 6, Width::W64, true, Ghost(nodes@.len() as int));
        if !check_word_pub_masked(nodes, num_vars, rc.body_steps, aw_rsi, Width::W64, h_rsi) {
            return (false, None);
        }
        aw_rsi_saved = aw_rsi;
        if (mc_src.addr_node as usize) >= nodes.len()
            || !check_step_proves_eq(rc.body_steps, mc_src.addr_eq_step, h_rsi.node, mc_src.addr_node)
        {
            return (false, None);
        }
        if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps, width, &mc_src) {
            return (false, None);
        }
        if !check_node_is_offset64(
            nodes, num_vars, rc.body_steps, h_rsi.node, step_u64,
            rc.new_rsi_raw_node, rc.new_rsi_node, rc.new_rsi_eq_step,
        ) {
            return (false, None);
        }
        let Some(v) = read_mem_abs_exec(
            nodes,
            num_vars,
            func.regions,
            rc.body_steps,
            rdata_base,
            rdata,
            overrides,
            *ov_len,
            bctx,
            cur_var,
            &mut rep_bound_load,
            width,
            &mc_src,
        ) else {
            return (false, None);
        };
        if let Some(flb) = rep_bound_load {
            if flb.addr_node != mc_src.addr_node
                || !width_eq_exec(flb.width, width)
                || var_bounds[flb.addr_node as usize] > pre_cur_var
                || var_bounds[rc.rcx_hint.node as usize] > pre_cur_var
                || !check_state_var_bounds_exec(nodes, func.regions, core, overrides, *ov_len, var_bounds, pre_cur_var)
            {
                return (false, None);
            }
        }
        v
    } else {
        read_reg_abs_exec(&core.regs, 0, width, true, Ghost(nodes@.len() as int))
    };

    if !region_is_writable_exec(func.regions[mc_dst.region_idx as usize].kind)
        || !write_mem_abs_exec(
            nodes,
            num_vars,
            func.regions,
            func.region_invs,
            rc.body_steps,
            rdata_base,
            rdata,
            overrides,
            ov_len,
            width,
            aw_val,
            &mc_dst,
        )
    {
        return (false, None);
    }
    let aw_new_rsi_opt: Option<AbsWord> = if is_movs {
        let aw_new_rsi = word_from_node_abs(rc.new_rsi_node, nodes.len());
        write_reg_abs_exec(&mut core.regs, 6, Width::W64, true, aw_new_rsi, Ghost(nodes@.len() as int));
        Some(aw_new_rsi)
    } else {
        None
    };
    let aw_new_rdi = word_from_node_abs(rc.new_rdi_node, nodes.len());
    write_reg_abs_exec(&mut core.regs, 7, Width::W64, true, aw_new_rdi, Ghost(nodes@.len() as int));
    let aw_new_rcx = word_from_node_abs(rc.new_rcx_node, nodes.len());
    write_reg_abs_exec(&mut core.regs, 1, Width::W64, true, aw_new_rcx, Ghost(nodes@.len() as int));
    core.rip = curr_rip;

    proof {
        reveal(spec_step_inst_ct);
        reveal(spec_step_rep_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_rep_obs_ct);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);

        assert forall|e_body: PubEnv|
            e_body.vars.len() == (block.num_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, e_body)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e_body)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, e_body)
                && spec_eval_node(nodes@, rc.rcx_hint.node as nat, e_body) != 0u64
                && spec_fresh_load_env_ok(nodes@, func.regions@, orig_ovs, rep_bound_load, e_body)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body,
                );
                spec_step_inst_ct(inst, inst_len, rel_pre).is_some()
                    && ({
                        let rel_stepped = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        let e_post = spec_sync_rw_pub_mem(e_body, rel_stepped.mem);
                        let rel_body = spec_instantiate_rel(
                            nodes@, func.regions@, core.regs@, core.flags, core.rip,
                            overrides@.subrange(0, *ov_len as int), e_post,
                        );
                        rel_subsumes(rel_body, rel_stepped)
                            && spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_post)
                            && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, e_post)
                            && spec_rel_step_preserves_invs(
                                nodes@, func.regions@, func.region_invs@, e_body, e_post, rel_pre, rel_stepped, inst, inst_len,
                            )
                    })
            })
        by {
            lemma_eval_const_node(nodes@, rc.zero_node as nat, 0u64, e_body);
            assert(spec_eval_constraint(nodes@, arm_ne, e_body));
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, e_body));
            assert(spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_body));
            let rel_pre = spec_instantiate_rel(
                nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body,
            );
            let _ = spec_instantiate_word(nodes@, aw_rcx, e_body);
            let vrcx = spec_eval_node(nodes@, rc.rcx_hint.node as nat, e_body);
            let h_rdi = rc.rdi_hint.unwrap();
            let mc_dst = rc.dst_mem.unwrap();
            let _ = spec_instantiate_word(nodes@, aw_rdi, e_body);
            let vrdi = spec_eval_node(nodes@, h_rdi.node as nat, e_body);
            if h_rdi.node != mc_dst.addr_node {
                assert(spec_eval_constraint(nodes@, rc.body_steps@[mc_dst.addr_eq_step.unwrap() as int].out, e_body));
            }
            assert(spec_eval_node(nodes@, mc_dst.addr_node as nat, e_body) == vrdi);
            assert(spec_mem_access_valid(nodes@, func.regions@, width, mc_dst, e_body));
            let new_rdi = spec_eval_node(nodes@, rc.new_rdi_node as nat, e_body);
            let new_rcx = spec_eval_node(nodes@, rc.new_rcx_node as nat, e_body);
            assert(vrcx.wrapping_add(0u64.wrapping_sub(1u64)) == vrcx.wrapping_sub(1u64)) by (bit_vector);

            if is_movs {
                let h_rsi = rc.rsi_hint.unwrap();
                let mc_src = rc.src_mem.unwrap();
                let _ = spec_instantiate_word(nodes@, aw_rsi_saved, e_body);
                let vrsi = spec_eval_node(nodes@, h_rsi.node as nat, e_body);
                if h_rsi.node != mc_src.addr_node {
                    assert(spec_eval_constraint(nodes@, rc.body_steps@[mc_src.addr_eq_step.unwrap() as int].out, e_body));
                }
                assert(spec_eval_node(nodes@, mc_src.addr_node as nat, e_body) == vrsi);
                let sw_ex = spec_read_mem_rel(rel_pre, vrsi, width).unwrap();
                assert forall|k: int| 0 <= k < width.spec_bytes() implies
                    #[trigger] sec_byte_subsumes(spec_instantiate_word(nodes@, aw_val, e_body).bytes[k], sw_ex.bytes[k])
                by {};
                assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_val, e_body), sw_ex, width));
                let m_ex = spec_write_mem_rel(rel_pre, vrdi, width, sw_ex).unwrap();
                let e_post = spec_sync_rw_pub_mem(e_body, m_ex);
                lemma_eval_node_same_sym(nodes@, rc.new_rsi_node as nat, e_post, e_body);
                lemma_eval_node_same_sym(nodes@, rc.new_rdi_node as nat, e_post, e_body);
                lemma_eval_node_same_sym(nodes@, rc.new_rcx_node as nat, e_post, e_body);
                let new_rsi = spec_eval_node(nodes@, rc.new_rsi_node as nat, e_body);
                let _ = spec_instantiate_word(nodes@, aw_new_rsi_opt.unwrap(), e_post);
                let _ = spec_instantiate_word(nodes@, aw_new_rdi, e_post);
                let _ = spec_instantiate_word(nodes@, aw_new_rcx, e_post);
                lemma_instantiate_rel_sync_core_and_perms(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    orig_core.regs@, orig_core.flags, orig_core.rip,
                    orig_ovs, overrides@.subrange(0, *ov_len as int), e_body, m_ex,
                );
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, 6u8, Width::W64, true,
                    spec_word_from_public(new_rsi), spec_word_from_public(new_rsi),
                );
                let r1 = spec_write_reg_rel(rel_pre.regs, 6u8, Width::W64, true, spec_word_from_public(new_rsi));
                lemma_write_reg_rel_subsumes(
                    r1, r1, 7u8, Width::W64, true,
                    spec_word_from_public(new_rdi), spec_word_from_public(new_rdi),
                );
                let r2 = spec_write_reg_rel(r1, 7u8, Width::W64, true, spec_word_from_public(new_rdi));
                lemma_write_reg_rel_subsumes(
                    r2, r2, 1u8, Width::W64, true,
                    spec_word_from_public(new_rcx), spec_word_from_public(new_rcx),
                );
                let rel_stepped = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                assert(rel_stepped.mem == m_ex);
                lemma_constraints_and_steps_same_sym(nodes@, Seq::empty(), rc.body_steps@, e_post, e_body);
                lemma_regions_prefix_env_invariant(
                    entry_fn, func.num_func_vars as nat, nodes@, nodes@, func.regions@, rdata_base, rdata@, e_post, e_body,
                );
                lemma_mem_write_preserves_invs(
                    nodes@, func.regions@, func.region_invs@, e_body, e_post, rel_pre, rel_stepped, inst, inst_len, vrdi, width,
                );
            } else {
                let sw_rax = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
                assert(spec_instantiate_word(nodes@, aw_val, e_body) == sw_rax);
                assert forall|k: int| 0 <= k < width.spec_bytes() implies
                    #[trigger] sec_byte_subsumes(sw_rax.bytes[k], sw_rax.bytes[k])
                by {};
                assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_val, e_body), sw_rax, width));
                let m_ex = spec_write_mem_rel(rel_pre, vrdi, width, sw_rax).unwrap();
                let e_post = spec_sync_rw_pub_mem(e_body, m_ex);
                lemma_eval_node_same_sym(nodes@, rc.new_rdi_node as nat, e_post, e_body);
                lemma_eval_node_same_sym(nodes@, rc.new_rcx_node as nat, e_post, e_body);
                let _ = spec_instantiate_word(nodes@, aw_new_rdi, e_post);
                let _ = spec_instantiate_word(nodes@, aw_new_rcx, e_post);
                lemma_instantiate_rel_sync_core_and_perms(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    orig_core.regs@, orig_core.flags, orig_core.rip,
                    orig_ovs, overrides@.subrange(0, *ov_len as int), e_body, m_ex,
                );
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, 7u8, Width::W64, true,
                    spec_word_from_public(new_rdi), spec_word_from_public(new_rdi),
                );
                let r1 = spec_write_reg_rel(rel_pre.regs, 7u8, Width::W64, true, spec_word_from_public(new_rdi));
                lemma_write_reg_rel_subsumes(
                    r1, r1, 1u8, Width::W64, true,
                    spec_word_from_public(new_rcx), spec_word_from_public(new_rcx),
                );
                let rel_stepped = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                assert(rel_stepped.mem == m_ex);
                lemma_constraints_and_steps_same_sym(nodes@, Seq::empty(), rc.body_steps@, e_post, e_body);
                lemma_regions_prefix_env_invariant(
                    entry_fn, func.num_func_vars as nat, nodes@, nodes@, func.regions@, rdata_base, rdata@, e_post, e_body,
                );
                lemma_mem_write_preserves_invs(
                    nodes@, func.regions@, func.region_invs@, e_body, e_post, rel_pre, rel_stepped, inst, inst_len, vrdi, width,
                );
            }
        };

        assert forall|env: PubEnv|
            env.vars.len() == (block.num_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && spec_eval_node(nodes@, rc.rcx_hint.node as nat, env) != 0u64
            implies spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, env)
                && spec_step_inst_ct(
                    inst,
                    inst_len,
                    #[trigger] spec_instantiate_rel(
                        nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env,
                    ),
                ).is_some()
        by {
            lemma_eval_const_node(nodes@, rc.zero_node as nat, 0u64, env);
            assert(spec_eval_constraint(nodes@, arm_ne, env));
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, env));
            assert(spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, env));
            let rel_pre = spec_instantiate_rel(
                nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env,
            );
            if let Some(flb) = rep_bound_load {
                let _ = spec_instantiate_word(nodes@, aw_rcx, env);
                let h_rdi = rc.rdi_hint.unwrap();
                let mc_dst = rc.dst_mem.unwrap();
                let _ = spec_instantiate_word(nodes@, aw_rdi, env);
                let vrdi = spec_eval_node(nodes@, h_rdi.node as nat, env);
                if h_rdi.node != mc_dst.addr_node {
                    assert(spec_eval_constraint(nodes@, rc.body_steps@[mc_dst.addr_eq_step.unwrap() as int].out, env));
                }
                assert(spec_eval_node(nodes@, mc_dst.addr_node as nat, env) == vrdi);
                assert(spec_mem_access_valid(nodes@, func.regions@, width, mc_dst, env));
                let h_rsi = rc.rsi_hint.unwrap();
                let mc_src = rc.src_mem.unwrap();
                let _ = spec_instantiate_word(nodes@, aw_rsi_saved, env);
                let vrsi = spec_eval_node(nodes@, h_rsi.node as nat, env);
                if h_rsi.node != mc_src.addr_node {
                    assert(spec_eval_constraint(nodes@, rc.body_steps@[mc_src.addr_eq_step.unwrap() as int].out, env));
                }
                assert(spec_eval_node(nodes@, mc_src.addr_node as nat, env) == vrsi);
                assert(spec_eval_node(nodes@, flb.addr_node as nat, env) == vrsi);
                lemma_rep_flb_rw_some(
                    nodes@, func.regions@, orig_ovs, orig_core, env, flb, mc_dst, vrsi, vrdi, width,
                );
            } else {
                assert(spec_fresh_load_env_ok(nodes@, func.regions@, orig_ovs, rep_bound_load, env));
            }
        };
    }

    (true, rep_bound_load)
}


#[verifier::rlimit(60)]
proof fn lemma_m3_rep_nonzero_post_mem_matches(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    orig_regs: Seq<AbsByte>,
    orig_flags: SymFlags,
    orig_rip: u64,
    orig_ovs: Seq<TrackedMemByte>,
    orig_prs: Seq<PubMemRange>,
    post_prs: Seq<PubMemRange>,
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    rdi_ea: u64,
    ext: ExtStepInput,
    e_body: PubEnv,
    e_post_m3: PubEnv,
    rel_pre: SpecRelState,
    rel_w_pre: SpecRelState,
    rel_stepped: SpecRelState,
    rel_body_m3: SpecRelState,
    rel_w_body_m3: SpecRelState,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_post: SpecConcreteState,
    s2_post: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, e_body),
        spec_overrides_default_compat(regions, orig_ovs),
        spec_pub_ranges_wf(orig_prs, regions, nodes.len() as int),
        spec_pub_ranges_wf(post_prs, regions, nodes.len() as int),
        forall|j: int| 0 <= j < post_prs.len() ==> spec_pub_range_in_seq(#[trigger] post_prs[j], orig_prs),
        forall|oi: int, pi: int|
            0 <= oi < orig_ovs.len() && 0 <= pi < orig_prs.len()
                && (#[trigger] orig_ovs[oi]).region_idx == (#[trigger] orig_prs[pi]).region_idx
            ==> (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
        (rdi_ea as int) + width.spec_bytes() <= (u64::MAX as int) + 1,
        forall|k: int| 0 <= k < width.spec_bytes() ==>
            !#[trigger] spec_addr_in_pub_ranges(nodes, regions, post_prs, e_body, ((rdi_ea + k) as u64)),
        e_post_m3 == spec_sync_rw_pub_mem(e_body, rel_stepped.mem),
        rel_pre == spec_instantiate_rel(nodes, regions, orig_regs, orig_flags, orig_rip, orig_ovs, e_body),
        rel_w_pre == spec_with_pub_ranges(nodes, regions, orig_prs, e_body, rel_pre),
        rel_w_body_m3 == spec_with_pub_ranges(nodes, regions, post_prs, e_post_m3, rel_body_m3),
        rel_w_pre.mem_readable == rel_stepped.mem_readable,
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_stepped),
        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write == Some((rdi_ea, spec_width_u8(width))),
        eval_inst_ext_spec(inst, inst_len, ext, s1_pre) == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre))),
        eval_inst_ext_spec(inst, inst_len, ext, s2_pre) == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre))),
        rel_matches(rel_w_pre, param_env1, s1_pre) && rel_matches(rel_w_pre, param_env2, s2_pre),
        rel_matches(rel_stepped, param_env1, s1_post) && rel_matches(rel_stepped, param_env2, s2_post),
        rel_subsumes(rel_body_m3, rel_stepped),
        rel_matches(rel_body_m3, param_env1, s1_post) && rel_matches(rel_body_m3, param_env2, s2_post),
    ensures
        rel_matches(rel_w_body_m3, param_env1, s1_post),
        rel_matches(rel_w_body_m3, param_env2, s2_post),
{
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1_pre);
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2_pre);
    lemma_step_ct_mem_write_frame(inst, inst_len, rel_pre);
    assert(spec_step_obs_ct(inst, inst_len, rel_pre).mem_write == Some((rdi_ea, spec_width_u8(width))));
    let (s1_n, o1) = eval_inst_ext_spec(inst, inst_len, ext, s1_pre).unwrap();
    let (s2_n, o2) = eval_inst_ext_spec(inst, inst_len, ext, s2_pre).unwrap();
    assert(s1_n == s1_post && o1 == spec_step_obs_ct(inst, inst_len, rel_pre));
    assert(s2_n == s2_post && o2 == spec_step_obs_ct(inst, inst_len, rel_pre));
    assert(o1.mem_write == Some((rdi_ea, spec_width_u8(width))));
    assert(o2.mem_write == Some((rdi_ea, spec_width_u8(width))));
    assert((spec_width_u8(width) as int) == width.spec_bytes());
    assert forall|a: u64|
        rel_w_body_m3.mem_readable.dom().contains(a) && #[trigger] rel_w_body_m3.mem_readable[a]
    implies (
        sec_byte_matches(rel_w_body_m3.mem[a], param_env1, s1_post.mem[a])
        && sec_byte_matches(rel_w_body_m3.mem[a], param_env2, s2_post.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        reveal(spec_addr_in_pub_ranges);
        if post_prs.len() > 0
            && rel_body_m3.mem[a] == SecByte::Secret
            && spec_addr_in_pub_ranges(nodes, regions, post_prs, e_post_m3, a)
        {
            assert(sec_byte_subsumes(rel_body_m3.mem[a], rel_stepped.mem[a]));
            match rel_stepped.mem[a] {
                SecByte::Public(v) => {
                    assert(e_post_m3.rw_pub_mem[a] == v);
                    assert(rel_stepped.mem_readable[a]);
                }
                _ => {
                    let j = choose|j: int| 0 <= j < post_prs.len()
                        && spec_addr_in_pub_range(nodes, regions, #[trigger] post_prs[j], e_post_m3, a);
                    let pr_j = post_prs[j];
                    let r = pr_j.region_idx as int;
                    assert(spec_pub_range_wf(pr_j, regions, nodes.len() as int));
                    assert(spec_region_wf(regions[r], nodes.len() as int));
                    lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, e_post_m3, e_body);
                    lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, e_post_m3, e_body);
                    lemma_eval_node_same_sym(nodes, pr_j.off_node as nat, e_post_m3, e_body);
                    lemma_eval_node_same_sym(nodes, pr_j.len_node as nat, e_post_m3, e_body);
                    assert(spec_addr_in_pub_range(nodes, regions, pr_j, e_body, a));
                    if (rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes() {
                        let k = (a as int) - (rdi_ea as int);
                        assert(((rdi_ea + k) as u64) == a);
                        assert(spec_addr_in_pub_ranges(nodes, regions, post_prs, e_body, ((rdi_ea + k) as u64)));
                        assert(false);
                    }
                    assert(rel_stepped.mem[a] == rel_pre.mem[a]);
                    assert(s1_n.mem[a] == s1_pre.mem[a]);
                    assert(s2_n.mem[a] == s2_pre.mem[a]);
                    assert(s1_post.mem[a] == s1_pre.mem[a] && s2_post.mem[a] == s2_pre.mem[a]);
                    lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, orig_ovs, e_body, r, a, 0);
                    let off = (a as int) - (spec_region_base(nodes, regions[r], e_body) as int);
                    if let Some(ab) = spec_lookup_override_opt(orig_ovs, r as u8, off) {
                        lemma_lookup_override_some_in_seq(orig_ovs, r as u8, off, ab);
                        let oi = choose|oi: int| 0 <= oi < orig_ovs.len()
                            && (#[trigger] orig_ovs[oi]).region_idx == (r as u8)
                            && (orig_ovs[oi].off as int) == off
                            && orig_ovs[oi].val == ab;
                        assert(spec_pub_range_in_seq(post_prs[j], orig_prs));
                        let m_i = choose|m_i: int| 0 <= m_i < orig_prs.len() && #[trigger] orig_prs[m_i] == post_prs[j];
                        assert(orig_ovs[oi].region_idx == orig_prs[m_i].region_idx);
                        assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
                    }
                    assert(rel_pre.mem[a] == SecByte::Secret);
                    assert(spec_pub_range_in_seq(post_prs[j], orig_prs));
                    let m_i = choose|m_i: int| 0 <= m_i < orig_prs.len() && #[trigger] orig_prs[m_i] == post_prs[j];
                    lemma_addr_in_pub_range_implies_in_ranges(nodes, regions, orig_prs, e_body, a, m_i);
                    assert(rel_w_pre.mem_readable[a]);
                    assert(rel_w_pre.mem[a] == SecByte::Public(e_body.rw_pub_mem[a]));
                    assert(s1_pre.mem[a] == e_body.rw_pub_mem[a] && s2_pre.mem[a] == e_body.rw_pub_mem[a]);
                    assert(e_post_m3.rw_pub_mem[a] == e_body.rw_pub_mem[a]);
                }
            }
        }
    };
    assert forall|a: u64| #[trigger] rel_w_body_m3.mem_readable[a] implies (
        sec_byte_matches(rel_w_body_m3.mem[a], param_env1, s1_post.mem[a])
        && sec_byte_matches(rel_w_body_m3.mem[a], param_env2, s2_post.mem[a])
    ) by {
        lemma_all_u64_contains(a);
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_m3_rep_nonzero_step_is_some(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    orig_prs: Seq<PubMemRange>,
    inst: X86Inst,
    inst_len: u64,
    is_movs: bool,
    width: Width,
    env: PubEnv,
    rel_base: SpecRelState,
)
    requires
        (is_movs && inst == (X86Inst::RepMovs { width }))
            || (!is_movs && inst == (X86Inst::RepStos { width })),
        rel_base.regs.len() == 128,
        match rel_base.ymm { None => true, Some(ry) => ry.len() == 512 },
        spec_step_inst_ct(inst, inst_len, rel_base).is_some(),
    ensures
        spec_step_inst_ct(
            inst, inst_len, spec_with_pub_ranges(nodes, regions, orig_prs, env, rel_base),
        ).is_some(),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_rep_ct);
    reveal(spec_read_mem_rel);
    reveal(spec_write_mem_rel);
    let rel_pre = spec_with_pub_ranges(nodes, regions, orig_prs, env, rel_base);
    lemma_with_pub_ranges_subsumes_base(nodes, regions, orig_prs, env, rel_base);
    let rcx = spec_word_to_public(spec_read_reg_rel(rel_base.regs, 1u8, Width::W64, true), Width::W64).unwrap();
    if rcx != 0u64 {
        if is_movs {
            let rsi = spec_word_to_public(spec_read_reg_rel(rel_base.regs, 6u8, Width::W64, true), Width::W64).unwrap();
            let rdi = spec_word_to_public(spec_read_reg_rel(rel_base.regs, 7u8, Width::W64, true), Width::W64).unwrap();
            let sw_b = spec_read_mem_rel(rel_base, rsi, width).unwrap();
            assert(spec_read_mem_rel(rel_pre, rsi, width).is_some());
            let sw_w = spec_read_mem_rel(rel_pre, rsi, width).unwrap();
            assert forall|k: int| 0 <= k < width.spec_bytes() implies
                sec_byte_subsumes(sw_b.bytes@[k], #[trigger] sw_w.bytes@[k])
            by {
                lemma_all_u64_contains((rsi + k) as u64);
            };
            assert(spec_write_mem_rel(rel_pre, rdi, width, sw_w).is_some());
        } else {
            let rdi = spec_word_to_public(spec_read_reg_rel(rel_base.regs, 7u8, Width::W64, true), Width::W64).unwrap();
            let sw_rax = spec_read_reg_rel(rel_base.regs, 0u8, width, true);
            assert(spec_write_mem_rel(rel_pre, rdi, width, sw_rax).is_some());
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_m3_rep_nonzero_step_meta(
    inst: X86Inst,
    inst_len: u64,
    is_movs: bool,
    width: Width,
    rel_pre: SpecRelState,
    rel_stepped: SpecRelState,
    rcx_v: u64,
    rdi_ea: u64,
)
    requires
        (is_movs && inst == (X86Inst::RepMovs { width }))
            || (!is_movs && inst == (X86Inst::RepStos { width })),
        rcx_v != 0u64,
        spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 1u8, Width::W64, true), Width::W64) == Some(rcx_v),
        spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 7u8, Width::W64, true), Width::W64) == Some(rdi_ea),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_stepped),
    ensures
        spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write == Some((rdi_ea, spec_width_u8(width))),
        rel_stepped.mem_readable == rel_pre.mem_readable,
        (rdi_ea as int) + width.spec_bytes() <= (u64::MAX as int) + 1,
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_rep_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_rep_obs_ct);
    lemma_step_ct_mem_write_frame(inst, inst_len, rel_pre);
    assert((spec_width_u8(width) as int) == width.spec_bytes());
}

/// Companion post-memory-matching lemma for `check_m3_term_rep_nonzero_exec` when
/// every written byte `[rdi_ea, rdi_ea + width)` in `rel_stepped.mem` is `SecByte::Public`
/// (from all-public `RepStos` or all-public/`PubMemRange` `RepMovs`), allowing `post_prs`
/// created/extended via `apply_pub_range_write_exec`.
#[verifier::spinoff_prover]
#[verifier::rlimit(75)]
proof fn lemma_m3_rep_nonzero_pub_write_post_mem_matches(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    orig_regs: Seq<AbsByte>,
    orig_flags: SymFlags,
    orig_rip: u64,
    orig_ovs: Seq<TrackedMemByte>,
    orig_prs: Seq<PubMemRange>,
    post_prs: Seq<PubMemRange>,
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    rdi_ea: u64,
    ext: ExtStepInput,
    e_body: PubEnv,
    e_post_m3: PubEnv,
    rel_src_base: SpecRelState,
    rel_w_pre: SpecRelState,
    rel_stepped: SpecRelState,
    rel_body_m3: SpecRelState,
    rel_w_body_m3: SpecRelState,
    use_w_pre: bool,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_post: SpecConcreteState,
    s2_post: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_overrides_wf(orig_ovs, regions.len() as int, nodes.len() as int),
        spec_pub_ranges_wf(orig_prs, regions, nodes.len() as int),
        spec_pub_ranges_wf(post_prs, regions, nodes.len() as int),
        forall|oi: int, pi: int|
            0 <= oi < orig_ovs.len() && 0 <= pi < post_prs.len()
                && (#[trigger] orig_ovs[oi]).region_idx == (#[trigger] post_prs[pi]).region_idx
            ==> (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
        forall|oi: int, pi: int|
            0 <= oi < orig_ovs.len() && 0 <= pi < orig_prs.len()
                && (#[trigger] orig_ovs[oi]).region_idx == (#[trigger] orig_prs[pi]).region_idx
            ==> (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, e_body),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, e_post_m3),
        rel_src_base == spec_instantiate_rel(nodes, regions, orig_regs, orig_flags, orig_rip, orig_ovs, e_body),
        rel_w_pre == spec_with_pub_ranges(nodes, regions, orig_prs, e_body, rel_src_base),
        rel_w_body_m3 == spec_with_pub_ranges(nodes, regions, post_prs, e_post_m3, rel_body_m3),
        e_post_m3 == spec_sync_rw_pub_mem(e_body, rel_stepped.mem),
        rel_w_pre.mem_readable == rel_stepped.mem_readable,
        !use_w_pre ==> (
            spec_step_inst_ct(inst, inst_len, rel_src_base) == Some(rel_stepped)
            && spec_step_obs_raw_ct(inst, inst_len, rel_src_base).mem_write == Some((rdi_ea, spec_width_u8(width)))
            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre) == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_src_base)))
            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre) == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_src_base)))
        ),
        use_w_pre ==> (
            spec_step_inst_ct(inst, inst_len, rel_w_pre) == Some(rel_stepped)
            && spec_step_obs_raw_ct(inst, inst_len, rel_w_pre).mem_write == Some((rdi_ea, spec_width_u8(width)))
            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre) == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_w_pre)))
            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre) == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_w_pre)))
        ),
        forall|k: int| 0 <= k < width.spec_bytes() ==>
            match #[trigger] rel_stepped.mem[((rdi_ea + k) as u64)] {
                SecByte::Public(_) => true,
                _ => false,
            },
        forall|a: u64|
            spec_addr_in_pub_ranges(nodes, regions, post_prs, e_body, a) ==> (
                spec_addr_in_pub_ranges(nodes, regions, orig_prs, e_body, a)
                || ((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
            ),
        rel_matches(rel_w_pre, param_env1, s1_pre) && rel_matches(rel_w_pre, param_env2, s2_pre),
        rel_matches(rel_stepped, param_env1, s1_post) && rel_matches(rel_stepped, param_env2, s2_post),
        rel_subsumes(rel_body_m3, rel_stepped),
        rel_matches(rel_body_m3, param_env1, s1_post) && rel_matches(rel_body_m3, param_env2, s2_post),
    ensures
        rel_matches(rel_w_body_m3, param_env1, s1_post),
        rel_matches(rel_w_body_m3, param_env2, s2_post),
        forall|a: u64|
            !((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
            ==> #[trigger] s1_post.mem[a] == s1_pre.mem[a],
        forall|a: u64|
            !((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
            ==> #[trigger] s2_post.mem[a] == s2_pre.mem[a],
{
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1_pre);
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2_pre);
    if !use_w_pre {
        lemma_step_ct_mem_write_frame(inst, inst_len, rel_src_base);
    } else {
        lemma_step_ct_mem_write_frame(inst, inst_len, rel_w_pre);
    }
    let (s1_n, o1) = eval_inst_ext_spec(inst, inst_len, ext, s1_pre).unwrap();
    let (s2_n, o2) = eval_inst_ext_spec(inst, inst_len, ext, s2_pre).unwrap();
    assert((spec_width_u8(width) as int) == width.spec_bytes());
    if !use_w_pre {
        assert(spec_step_obs_ct(inst, inst_len, rel_src_base).mem_write == Some((rdi_ea, spec_width_u8(width))));
    } else {
        assert(spec_step_obs_ct(inst, inst_len, rel_w_pre).mem_write == Some((rdi_ea, spec_width_u8(width))));
    }
    assert(o1.mem_write == Some((rdi_ea, spec_width_u8(width))));
    assert(o2.mem_write == Some((rdi_ea, spec_width_u8(width))));
    assert forall|a: u64|
        !((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
    implies (#[trigger] s1_post.mem[a] == s1_pre.mem[a] && s2_post.mem[a] == s2_pre.mem[a]) by {};
    assert forall|a: u64|
        rel_w_body_m3.mem_readable.dom().contains(a) && #[trigger] rel_w_body_m3.mem_readable[a]
    implies (
        sec_byte_matches(rel_w_body_m3.mem[a], param_env1, s1_post.mem[a])
        && sec_byte_matches(rel_w_body_m3.mem[a], param_env2, s2_post.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        reveal(spec_addr_in_pub_ranges);
        if post_prs.len() > 0
            && rel_body_m3.mem[a] == SecByte::Secret
            && spec_addr_in_pub_ranges(nodes, regions, post_prs, e_post_m3, a)
        {
            assert(sec_byte_subsumes(rel_body_m3.mem[a], rel_stepped.mem[a]));
            match rel_stepped.mem[a] {
                SecByte::Public(v) => {
                    assert(e_post_m3.rw_pub_mem[a] == v);
                    assert(rel_stepped.mem_readable[a]);
                }
                _ => {
                    let j = choose|j: int| 0 <= j < post_prs.len()
                        && spec_addr_in_pub_range(nodes, regions, #[trigger] post_prs[j], e_post_m3, a);
                    let pr_j = post_prs[j];
                    let r = pr_j.region_idx as int;
                    assert(spec_pub_range_wf(pr_j, regions, nodes.len() as int));
                    assert(spec_region_wf(regions[r], nodes.len() as int));
                    lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, e_post_m3, e_body);
                    lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, e_post_m3, e_body);
                    lemma_eval_node_same_sym(nodes, pr_j.off_node as nat, e_post_m3, e_body);
                    lemma_eval_node_same_sym(nodes, pr_j.len_node as nat, e_post_m3, e_body);
                    assert(spec_addr_in_pub_range(nodes, regions, pr_j, e_body, a));
                    lemma_addr_in_pub_range_implies_in_ranges(nodes, regions, post_prs, e_body, a, j);
                    if (rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes() {
                        let k = (a as int) - (rdi_ea as int);
                        assert(((rdi_ea + k) as u64) == a);
                        assert(match rel_stepped.mem[((rdi_ea + k) as u64)] { SecByte::Public(_) => true, _ => false });
                        assert(false);
                    }
                    assert(spec_addr_in_pub_ranges(nodes, regions, orig_prs, e_body, a));
                    let m_i = choose|m_i: int| 0 <= m_i < orig_prs.len()
                        && spec_addr_in_pub_range(nodes, regions, #[trigger] orig_prs[m_i], e_body, a);
                    if !use_w_pre {
                        assert(rel_stepped.mem[a] == rel_src_base.mem[a]);
                    } else {
                        assert(rel_stepped.mem[a] == rel_w_pre.mem[a]);
                    }
                    assert(s1_n.mem[a] == s1_pre.mem[a]);
                    assert(s2_n.mem[a] == s2_pre.mem[a]);
                    assert(s1_post.mem[a] == s1_pre.mem[a] && s2_post.mem[a] == s2_pre.mem[a]);
                    lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, orig_ovs, e_body, r, a, 0);
                    let off = (a as int) - (spec_region_base(nodes, regions[r], e_body) as int);
                    if let Some(ab) = spec_lookup_override_opt(orig_ovs, r as u8, off) {
                        lemma_lookup_override_some_in_seq(orig_ovs, r as u8, off, ab);
                        let oi = choose|oi: int| 0 <= oi < orig_ovs.len()
                            && (#[trigger] orig_ovs[oi]).region_idx == (r as u8)
                            && (orig_ovs[oi].off as int) == off
                            && orig_ovs[oi].val == ab;
                        assert(orig_ovs[oi].region_idx == post_prs[j].region_idx);
                        assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
                    }
                    assert(rel_src_base.mem[a] == SecByte::Secret);
                    assert(rel_w_pre.mem_readable[a]);
                    assert(rel_w_pre.mem[a] == SecByte::Public(e_body.rw_pub_mem[a]));
                    assert(s1_pre.mem[a] == e_body.rw_pub_mem[a] && s2_pre.mem[a] == e_body.rw_pub_mem[a]);
                    assert(e_post_m3.rw_pub_mem[a] == e_body.rw_pub_mem[a]);
                }
            }
        }
    };
    assert forall|a: u64| #[trigger] rel_w_body_m3.mem_readable[a] implies (
        sec_byte_matches(rel_w_body_m3.mem[a], param_env1, s1_post.mem[a])
        && sec_byte_matches(rel_w_body_m3.mem[a], param_env2, s2_post.mem[a])
    ) by {
        lemma_all_u64_contains(a);
    };
}

#[verifier::spinoff_prover]
proof fn lemma_step_regions_mem_access_valid(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    step_regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    width: Width,
    mc: MemAccessCert,
    r_idx: u8,
)
    requires
        (r_idx as int) < regions.len(),
        (mc.region_idx as int) < regions.len(),
        step_regions == crate::symbolic::release::spec_m3_step_regions(regions, r_idx),
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env)
            ==> #[trigger] spec_mem_access_valid(nodes, regions, width, mc, env),
    ensures
        forall|env: PubEnv|
            spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                && spec_regions_env_valid(nodes, step_regions, rdata_base, rdata, env)
            ==> #[trigger] spec_mem_access_valid(nodes, step_regions, width, mc, env),
{
    assert forall|env: PubEnv|
        spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
            && spec_regions_env_valid(nodes, step_regions, rdata_base, rdata, env)
        implies #[trigger] spec_mem_access_valid(nodes, step_regions, width, mc, env)
    by {
        assert forall|r: int| 0 <= r < regions.len() implies (
            spec_region_base(nodes, (#[trigger] regions[r]), env)
                == spec_region_base(nodes, step_regions[r], env)
            && spec_region_len(nodes, regions[r], env)
                == spec_region_len(nodes, step_regions[r], env)
            && regions[r].kind == step_regions[r].kind
        ) by {
            assert(step_regions[r].base_node == regions[r].base_node);
            assert(step_regions[r].len_node == regions[r].len_node);
            assert(step_regions[r].kind == regions[r].kind);
        };
        assert(spec_regions_env_valid(nodes, regions, rdata_base, rdata, env));
        assert(spec_mem_access_valid(nodes, regions, width, mc, env));
        assert(step_regions[mc.region_idx as int].base_node == regions[mc.region_idx as int].base_node);
        assert(step_regions[mc.region_idx as int].len_node == regions[mc.region_idx as int].len_node);
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
proof fn lemma_m3_rep_pub_src_bind_fresh_load_ok(
    nodes: Seq<SymNode>,
    num_vars: int,
    regions: Seq<MemRegionSpec>,
    core: SymCoreState,
    orig_ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    pre_cur_var: u16,
    flb: FreshLoadBind,
    env: PubEnv,
    e_b: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        num_vars < 65535,
        spec_regions_wf(regions, nodes.len() as int),
        spec_overrides_wf(orig_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_default_compat(regions, orig_ovs),
        (r_idx as int) < regions.len(),
        !regions[r_idx as int].is_dma,
        spec_region_uses_overrides(regions[r_idx as int].kind),
        forall|k: int| 0 <= k < orig_ovs.len() && (#[trigger] orig_ovs[k]).region_idx == r_idx ==>
            match orig_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        spec_state_var_bounds_ok(nodes, regions, core, orig_ovs, pre_cur_var),
        spec_node_var_bound(nodes, flb.addr_node as nat) <= pre_cur_var,
        (flb.addr_node as int) < nodes.len(),
        (pre_cur_var as int) < num_vars,
        (flb.var_idx as int) == (pre_cur_var as int),
        env.vars.len() == (num_vars as nat),
        e_b.vars.len() == (num_vars as nat),
        e_b.pub_mem == env.pub_mem,
        e_b.rw_pub_mem == env.rw_pub_mem,
        forall|v: int| 0 <= v < (pre_cur_var as int) ==> #[trigger] e_b.vars[v] == env.vars[v],
        ({
            let step_regions = crate::symbolic::release::spec_m3_step_regions(regions, r_idx);
            let step_ovs_orig = crate::symbolic::release::spec_m3_strip_secret_ovs(orig_ovs, r_idx);
            let ea0 = spec_eval_node(nodes, flb.addr_node as nat, env);
            e_b.vars[flb.var_idx as int]
                == spec_mem_pub_word_at(nodes, step_regions, step_ovs_orig, env, ea0, flb.width)
        }),
    ensures
        spec_fresh_load_env_ok(
            nodes,
            crate::symbolic::release::spec_m3_step_regions(regions, r_idx),
            crate::symbolic::release::spec_m3_strip_secret_ovs(orig_ovs, r_idx),
            Some(flb),
            e_b,
        ),
{
    let step_regions = crate::symbolic::release::spec_m3_step_regions(regions, r_idx);
    let step_ovs_orig = crate::symbolic::release::spec_m3_strip_secret_ovs(orig_ovs, r_idx);
    assert forall|r: int| 0 <= r < step_regions.len() implies
        #[trigger] spec_region_wf(step_regions[r], nodes.len() as int)
    by {
        assert(spec_region_wf(regions[r], nodes.len() as int));
    };
    assert(spec_regions_wf(step_regions, nodes.len() as int));
    crate::symbolic::release::lemma_strip_secret_ovs_props(
        orig_ovs, orig_ovs, r_idx, regions.len() as int, nodes.len() as int, regions, 0u8, 0int,
    );
    assert forall|k: int| 0 <= k < step_ovs_orig.len() implies
        #[trigger] spec_abs_byte_var_bound_ok(nodes, step_ovs_orig[k].val, pre_cur_var)
    by {
        let m = choose|m: int| 0 <= m < orig_ovs.len() && step_ovs_orig[k] == orig_ovs[m];
        assert(spec_abs_byte_var_bound_ok(nodes, orig_ovs[m].val, pre_cur_var));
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
    lemma_eval_node_var_bound(nodes, num_vars, flb.addr_node as nat, pre_cur_var as nat, e_b, env);
    let ea = spec_eval_node(nodes, flb.addr_node as nat, env);
    assert(spec_eval_node(nodes, flb.addr_node as nat, e_b) == ea);
    assert forall|k: int| 0 <= k < 8 implies
        spec_scan_region_byte(nodes, step_regions, step_ovs_orig, e_b, #[trigger] (#[verifier::truncate] ((ea + k) as u64)), 0)
            == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, #[verifier::truncate] ((ea + k) as u64), 0)
    by {
        let ak = #[verifier::truncate] ((ea + k) as u64);
        crate::symbolic::release::lemma_scan_region_byte_var_bound_m3(
            nodes, num_vars, step_regions, step_ovs_orig, pre_cur_var, e_b, env, ak, 0,
        );
    };
    assert(#[verifier::truncate] ((ea + 0) as u64) == ea);
    assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, e_b, #[verifier::truncate] ((ea + 0) as u64), 0)
        == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, #[verifier::truncate] ((ea + 0) as u64), 0));
    assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, e_b, #[verifier::truncate] ((ea + 1) as u64), 0)
        == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, #[verifier::truncate] ((ea + 1) as u64), 0));
    assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, e_b, #[verifier::truncate] ((ea + 2) as u64), 0)
        == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, #[verifier::truncate] ((ea + 2) as u64), 0));
    assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, e_b, #[verifier::truncate] ((ea + 3) as u64), 0)
        == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, #[verifier::truncate] ((ea + 3) as u64), 0));
    assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, e_b, #[verifier::truncate] ((ea + 4) as u64), 0)
        == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, #[verifier::truncate] ((ea + 4) as u64), 0));
    assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, e_b, #[verifier::truncate] ((ea + 5) as u64), 0)
        == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, #[verifier::truncate] ((ea + 5) as u64), 0));
    assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, e_b, #[verifier::truncate] ((ea + 6) as u64), 0)
        == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, #[verifier::truncate] ((ea + 6) as u64), 0));
    assert(spec_scan_region_byte(nodes, step_regions, step_ovs_orig, e_b, #[verifier::truncate] ((ea + 7) as u64), 0)
        == spec_scan_region_byte(nodes, step_regions, step_ovs_orig, env, #[verifier::truncate] ((ea + 7) as u64), 0));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_rep_pub_src_mem_subsumes(
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    rdi_ea: u64,
    sw_exact: SecWord,
    rel_base: SpecRelState,
    rel_w_pre: SpecRelState,
    rel_w_step: SpecRelState,
    rel_body: SpecRelState,
    m_ex: Map<u64, SecByte>,
)
    requires
        spec_step_inst_ct(inst, inst_len, rel_w_pre) == Some(rel_w_step),
        spec_step_obs_raw_ct(inst, inst_len, rel_w_pre).mem_write == Some((rdi_ea, spec_width_u8(width))),
        spec_write_mem_rel(rel_base, rdi_ea, width, sw_exact) == Some(m_ex),
        rel_base.mem.dom() == spec_all_u64_set(),
        rel_base.mem_readable.dom() == spec_all_u64_set(),
        rel_w_pre.mem.dom() == spec_all_u64_set(),
        rel_w_pre.mem_readable.dom() == spec_all_u64_set(),
        rel_w_step.mem.dom() == spec_all_u64_set(),
        rel_w_step.mem_readable.dom() == spec_all_u64_set(),
        rel_body.mem.dom() == spec_all_u64_set(),
        m_ex.dom() == spec_all_u64_set(),
        rel_w_pre.mem_readable == rel_base.mem_readable,
        rel_w_step.mem_readable == rel_w_pre.mem_readable,
        rel_body.mem_readable == rel_w_step.mem_readable,
        forall|a: u64|
            #[trigger] spec_all_u64_set().contains(a) && rel_base.mem_readable[a] ==> (
                rel_base.mem[a] == SecByte::Secret || rel_w_pre.mem[a] == rel_base.mem[a]
            ),
        forall|a: u64| #[trigger] spec_all_u64_set().contains(a) && rel_base.mem_readable[a] ==>
            sec_byte_subsumes(rel_body.mem[a], m_ex[a]),
        forall|k: int| 0 <= k < width.spec_bytes() ==>
            #[trigger] m_ex[((rdi_ea + k) as u64)] == rel_w_step.mem[((rdi_ea + k) as u64)],
    ensures
        forall|a: u64| #[trigger] rel_w_step.mem_readable[a] ==>
            sec_byte_subsumes(rel_body.mem[a], rel_w_step.mem[a]),
{
    lemma_step_ct_mem_write_frame(inst, inst_len, rel_w_pre);
    crate::symbolic::release::lemma_write_mem_rel_frame(rel_base, rdi_ea, width, sw_exact);
    let m_frame = spec_write_mem_rel(rel_base, rdi_ea, width, sw_exact).unwrap();
    let rel_step_f = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
    assert((spec_width_u8(width) as int) == width.spec_bytes());
    assert(m_frame == m_ex && rel_step_f == rel_w_step);
    assert forall|a: u64| #[trigger] rel_w_step.mem_readable[a] implies
        sec_byte_subsumes(rel_body.mem[a], rel_w_step.mem[a])
    by {
        lemma_all_u64_contains(a);
        assert(rel_base.mem_readable[a]);
        assert(sec_byte_subsumes(rel_body.mem[a], m_ex[a]));
        if (rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes() {
            let ki = (a as int) - (rdi_ea as int);
            assert(((rdi_ea + ki) as u64) == a);
            assert(m_ex[a] == rel_w_step.mem[a]);
        } else {
            assert(m_frame[a] == rel_base.mem[a]);
            assert(rel_step_f.mem[a] == rel_w_pre.mem[a]);
            assert(m_ex[a] == rel_base.mem[a]);
            assert(rel_w_step.mem[a] == rel_w_pre.mem[a]);
            if rel_base.mem[a] == SecByte::Secret {
                assert(rel_body.mem[a] == SecByte::Secret);
            } else {
                assert(rel_w_pre.mem[a] == rel_base.mem[a]);
                assert(m_ex[a] == rel_w_step.mem[a]);
            }
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_rep_pub_src_pre_env_step_is_some(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    rc: RepCert<'_>,
    prac: PubRangeAccessCert,
    orig_core: SymCoreState,
    orig_ovs: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    aw_rcx: AbsWord,
    aw_rdi: AbsWord,
    aw_rsi: AbsWord,
    arm_ne: Constraint,
    src_ridx: u8,
    env: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_overrides_wf(orig_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_pub_ranges_wf(prs, func.regions@, block.nodes@.len() as int),
        inst == (X86Inst::RepMovs { width }),
        rc.rdi_hint.is_some() && rc.dst_mem.is_some() && rc.rsi_hint.is_some() && rc.src_mem.is_some(),
        (rc.zero_node as nat) < block.nodes@.len(),
        block.nodes@[rc.zero_node as int] == SymNode::Const(0u64),
        (rc.rcx_hint.node as nat) < block.nodes@.len(),
        (rc.rdi_hint.unwrap().node as nat) < block.nodes@.len(),
        (rc.dst_mem.unwrap().addr_node as nat) < block.nodes@.len(),
        (rc.rsi_hint.unwrap().node as nat) < block.nodes@.len(),
        (rc.src_mem.unwrap().addr_node as nat) < block.nodes@.len(),
        (prac.pub_range_idx as int) < prs.len(),
        prs[prac.pub_range_idx as int].region_idx == src_ridx,
        (src_ridx as int) < func.regions@.len(),
        (rc.dst_mem.unwrap().region_idx as int) < func.regions@.len(),
        (rc.src_mem.unwrap().region_idx as int) < func.regions@.len(),
        rc.src_mem.unwrap().region_idx == src_ridx,
        spec_region_is_writable(func.regions@[rc.dst_mem.unwrap().region_idx as int].kind),
        forall|k: int| 0 <= k < orig_ovs.len() && (#[trigger] orig_ovs[k]).region_idx == src_ridx ==>
            match orig_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        arm_ne == (Constraint::Ne { a: rc.rcx_hint.node, b: rc.zero_node }),
        rc.dst_mem.unwrap().addr_node != rc.rdi_hint.unwrap().node ==> (
            rc.dst_mem.unwrap().addr_eq_step.is_some()
            && (rc.dst_mem.unwrap().addr_eq_step.unwrap() as int) < rc.body_steps@.len()
            && (rc.body_steps@[rc.dst_mem.unwrap().addr_eq_step.unwrap() as int].out
                    == (Constraint::Eq { a: rc.rdi_hint.unwrap().node, b: rc.dst_mem.unwrap().addr_node })
                || rc.body_steps@[rc.dst_mem.unwrap().addr_eq_step.unwrap() as int].out
                    == (Constraint::Eq { a: rc.dst_mem.unwrap().addr_node, b: rc.rdi_hint.unwrap().node }))
        ),
        rc.src_mem.unwrap().addr_node != rc.rsi_hint.unwrap().node ==> (
            rc.src_mem.unwrap().addr_eq_step.is_some()
            && (rc.src_mem.unwrap().addr_eq_step.unwrap() as int) < rc.body_steps@.len()
            && (rc.body_steps@[rc.src_mem.unwrap().addr_eq_step.unwrap() as int].out
                    == (Constraint::Eq { a: rc.rsi_hint.unwrap().node, b: rc.src_mem.unwrap().addr_node })
                || rc.body_steps@[rc.src_mem.unwrap().addr_eq_step.unwrap() as int].out
                    == (Constraint::Eq { a: rc.src_mem.unwrap().addr_node, b: rc.rsi_hint.unwrap().node }))
        ),
        orig_core.flags.df == AbsFlag::Const(false),
        spec_read_reg_abs(orig_core.regs@, 1u8, Width::W64, true) == aw_rcx,
        spec_read_reg_abs(orig_core.regs@, 7u8, Width::W64, true) == aw_rdi,
        spec_read_reg_abs(orig_core.regs@, 6u8, Width::W64, true) == aw_rsi,
        env.vars.len() == (block.num_vars as nat),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env),
        spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64,
        spec_word_to_public(spec_instantiate_word(block.nodes@, aw_rcx, env), Width::W64)
            == Some(spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env)),
        spec_eval_constraint(block.nodes@, arm_ne, env) ==>
            spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, env),
        spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, env) ==> (
            spec_word_to_public(spec_instantiate_word(block.nodes@, aw_rdi, env), Width::W64)
                == Some(spec_eval_node(block.nodes@, rc.rdi_hint.unwrap().node as nat, env))
            && spec_word_to_public(spec_instantiate_word(block.nodes@, aw_rsi, env), Width::W64)
                == Some(spec_eval_node(block.nodes@, rc.rsi_hint.unwrap().node as nat, env))
            && spec_mem_access_valid(block.nodes@, func.regions@, width, rc.dst_mem.unwrap(), env)
            && spec_mem_access_valid(block.nodes@, func.regions@, width, rc.src_mem.unwrap(), env)
            && spec_m3_word_in_pub_range(
                block.nodes@, func.regions@, prs[prac.pub_range_idx as int], env,
                spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, env), width,
            )
        ),
    ensures
        ({
            let rsi_ea = spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, env);
            let rdi_ea = spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, env);
            let rel_base = spec_instantiate_rel(
                block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env,
            );
            let rel_w_pre = spec_with_pub_ranges(block.nodes@, func.regions@, prs, env, rel_base);
            spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, env)
                && spec_m3_word_in_pub_range(block.nodes@, func.regions@, prs[prac.pub_range_idx as int], env, rsi_ea, width)
                && spec_step_inst_ct(inst, inst_len, rel_w_pre).is_some()
                && ({
                    let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
                    forall|k: int| 0 <= k < width.spec_bytes() ==>
                        match #[trigger] rel_w_step.mem[((rdi_ea + k) as u64)] {
                            SecByte::Public(_) => true,
                            _ => false,
                        }
                })
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_rep_ct);
    reveal(spec_read_mem_rel);
    reveal(spec_write_mem_rel);
    reveal(spec_word_to_public);
    reveal(spec_read_reg_rel);
    let nodes = block.nodes@;
    let h_rdi = rc.rdi_hint.unwrap();
    let mc_dst = rc.dst_mem.unwrap();
    let h_rsi = rc.rsi_hint.unwrap();
    let mc_src = rc.src_mem.unwrap();
    lemma_eval_const_node(nodes, rc.zero_node as nat, 0u64, env);
    assert(spec_eval_constraint(nodes, arm_ne, env));
    assert(spec_steps_hold_prefix(nodes, rc.body_steps@, rc.body_steps@.len() as int, env));
    let rel_base = spec_instantiate_rel(
        nodes, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env,
    );
    let rel_w_pre = spec_with_pub_ranges(nodes, func.regions@, prs, env, rel_base);
    let _ = spec_instantiate_word(nodes, aw_rcx, env);
    let _ = spec_instantiate_word(nodes, aw_rdi, env);
    let _ = spec_instantiate_word(nodes, aw_rsi, env);
    let rdi_ea = spec_eval_node(nodes, mc_dst.addr_node as nat, env);
    let rsi_ea = spec_eval_node(nodes, mc_src.addr_node as nat, env);
    if h_rdi.node != mc_dst.addr_node {
        assert(spec_eval_constraint(nodes, rc.body_steps@[mc_dst.addr_eq_step.unwrap() as int].out, env));
    }
    if h_rsi.node != mc_src.addr_node {
        assert(spec_eval_constraint(nodes, rc.body_steps@[mc_src.addr_eq_step.unwrap() as int].out, env));
    }
    let pr_s = prs[prac.pub_range_idx as int];
    assert(spec_mem_access_valid(nodes, func.regions@, width, mc_dst, env));
    assert(spec_mem_access_valid(nodes, func.regions@, width, mc_src, env));
    reveal(spec_m3_word_in_pub_range);
    reveal(spec_addr_in_pub_ranges);
    assert forall|k: int| 0 <= k < width.spec_bytes() implies (
        #[trigger] rel_w_pre.mem_readable[(rsi_ea + k) as u64]
        && match rel_w_pre.mem[(rsi_ea + k) as u64] { SecByte::Public(_) => true, _ => false }
        && rel_w_pre.mem_writable[(rdi_ea + k) as u64]
    ) by {
        let ak_s = (rsi_ea + k) as u64;
        let ak_d = (rdi_ea + k) as u64;
        lemma_all_u64_contains(ak_s);
        lemma_all_u64_contains(ak_d);
        let r_s = src_ridx as int;
        let r_d = mc_dst.region_idx as int;
        let s_reg = func.regions@[r_s];
        let d_reg = func.regions@[r_d];
        assert(spec_region_contains(spec_region_base(nodes, s_reg, env), spec_region_len(nodes, s_reg, env), ak_s));
        assert(spec_region_contains(spec_region_base(nodes, d_reg, env), spec_region_len(nodes, d_reg, env), ak_d));
        assert(spec_region_addr_readable(nodes, func.regions@, env, ak_s));
        assert(spec_region_addr_writable(nodes, func.regions@, env, ak_d));
        assert(spec_addr_in_pub_range(nodes, func.regions@, pr_s, env, ak_s));
        lemma_addr_in_pub_range_implies_in_ranges(nodes, func.regions@, prs, env, ak_s, prac.pub_range_idx as int);
        lemma_scan_region_byte_exact(nodes, func.regions@, rdata_base, rdata, orig_ovs, env, r_s, ak_s, 0);
        let s_off = (ak_s as int) - (spec_region_base(nodes, s_reg, env) as int);
        if let Some(ab) = spec_lookup_override_opt(orig_ovs, src_ridx, s_off) {
            lemma_lookup_override_some_in_seq(orig_ovs, src_ridx, s_off, ab);
            let oi = choose|oi: int| 0 <= oi < orig_ovs.len()
                && (#[trigger] orig_ovs[oi]).region_idx == src_ridx
                && (orig_ovs[oi].off as int) == s_off
                && orig_ovs[oi].val == ab;
            assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
        }
    };
    assert((spec_width_u8(width) as int) == width.spec_bytes());
    assert((rdi_ea as int) + width.spec_bytes() <= (u64::MAX as int) + 1);
    assert((rsi_ea as int) + width.spec_bytes() <= (u64::MAX as int) + 1);
    lemma_trigger_mem_readable_8(rel_w_pre.mem_readable, rsi_ea, width);
    lemma_trigger_mem_readable_8(rel_w_pre.mem_writable, rdi_ea, width);
    assert(spec_read_mem_rel(rel_w_pre, rsi_ea, width).is_some());
    let sw = spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap();
    assert forall|k: int| 0 <= k < width.spec_bytes() implies
        match #[trigger] sw.bytes[k] { SecByte::Public(_) => true, _ => false }
    by {
        let ak_s = (rsi_ea + k) as u64;
        assert(rel_w_pre.mem_readable[ak_s]);
        assert(sw.bytes[k] == rel_w_pre.mem[ak_s]);
    };
    assert((sw.bytes[0] is Public));
    assert(width.spec_bytes() < 2 || (sw.bytes[1] is Public));
    assert(width.spec_bytes() < 4 || ((sw.bytes[2] is Public) && (sw.bytes[3] is Public)));
    assert(width.spec_bytes() < 8 || (
        (sw.bytes[4] is Public) && (sw.bytes[5] is Public) && (sw.bytes[6] is Public) && (sw.bytes[7] is Public)
    ));
    assert(spec_mem_range_ok(rel_w_pre.mem_writable, rdi_ea, width));
    assert(spec_sink_bytes_public(rel_w_pre.mem_sink, rdi_ea, width, sw));
    assert(spec_write_mem_rel(rel_w_pre, rdi_ea, width, sw).is_some());
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_rep_pub_src_body_env_refinement(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    rc: RepCert<'_>,
    prac: PubRangeAccessCert,
    orig_core: SymCoreState,
    orig_ovs: Seq<TrackedMemByte>,
    post_core: SymCoreState,
    post_ovs: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    aw_rcx: AbsWord,
    aw_rdi: AbsWord,
    aw_rsi: AbsWord,
    aw_val: AbsWord,
    aw_new_rsi: AbsWord,
    aw_new_rdi: AbsWord,
    aw_new_rcx: AbsWord,
    arm_ne: Constraint,
    src_ridx: u8,
    step_regions: Seq<MemRegionSpec>,
    step_ovs_orig: Seq<TrackedMemByte>,
    bound_load: Option<FreshLoadBind>,
    e_body: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_overrides_wf(orig_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_wf(post_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_pub_ranges_wf(prs, func.regions@, block.nodes@.len() as int),
        inst == (X86Inst::RepMovs { width }),
        rc.rdi_hint.is_some() && rc.dst_mem.is_some() && rc.rsi_hint.is_some() && rc.src_mem.is_some(),
        (rc.zero_node as nat) < block.nodes@.len(),
        block.nodes@[rc.zero_node as int] == SymNode::Const(0u64),
        (rc.rcx_hint.node as nat) < block.nodes@.len(),
        (rc.rdi_hint.unwrap().node as nat) < block.nodes@.len(),
        (rc.dst_mem.unwrap().addr_node as nat) < block.nodes@.len(),
        (rc.rsi_hint.unwrap().node as nat) < block.nodes@.len(),
        (rc.src_mem.unwrap().addr_node as nat) < block.nodes@.len(),
        (rc.new_rsi_node as nat) < block.nodes@.len(),
        (rc.new_rdi_node as nat) < block.nodes@.len(),
        (rc.new_rcx_node as nat) < block.nodes@.len(),
        (prac.pub_range_idx as int) < prs.len(),
        prs[prac.pub_range_idx as int].region_idx == src_ridx,
        (src_ridx as int) < func.regions@.len(),
        (rc.dst_mem.unwrap().region_idx as int) < func.regions@.len(),
        (rc.src_mem.unwrap().region_idx as int) < func.regions@.len(),
        rc.src_mem.unwrap().region_idx == src_ridx,
        spec_region_is_writable(func.regions@[rc.dst_mem.unwrap().region_idx as int].kind),
        !func.regions@[src_ridx as int].is_dma,
        spec_region_uses_overrides(func.regions@[src_ridx as int].kind),
        step_regions == crate::symbolic::release::spec_m3_step_regions(func.regions@, src_ridx),
        step_ovs_orig == crate::symbolic::release::spec_m3_strip_secret_ovs(orig_ovs, src_ridx),
        forall|k: int| 0 <= k < orig_ovs.len() && (#[trigger] orig_ovs[k]).region_idx == src_ridx ==>
            match orig_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        arm_ne == (Constraint::Ne { a: rc.rcx_hint.node, b: rc.zero_node }),
        orig_core.flags.df == AbsFlag::Const(false),
        spec_read_reg_abs(orig_core.regs@, 1u8, Width::W64, true) == aw_rcx,
        spec_read_reg_abs(orig_core.regs@, 7u8, Width::W64, true) == aw_rdi,
        spec_read_reg_abs(orig_core.regs@, 6u8, Width::W64, true) == aw_rsi,
        post_core.rip == orig_core.rip,
        post_core.flags == orig_core.flags,
        spec_overrides_default_compat(func.regions@, orig_ovs),
        forall|ns: Seq<SymNode>, e: PubEnv| #[trigger] spec_instantiate_regs(ns, post_core.regs@, e) ==
            spec_write_reg_rel(
                spec_write_reg_rel(
                    spec_write_reg_rel(
                        spec_instantiate_regs(ns, orig_core.regs@, e),
                        6u8, Width::W64, true, spec_instantiate_word(ns, aw_new_rsi, e),
                    ),
                    7u8, Width::W64, true, spec_instantiate_word(ns, aw_new_rdi, e),
                ),
                1u8, Width::W64, true, spec_instantiate_word(ns, aw_new_rcx, e),
            ),
        forall|ns: Seq<SymNode>, e: PubEnv| #[trigger] spec_instantiate_word(ns, aw_new_rsi, e)
            == spec_word_from_public(spec_eval_node(ns, rc.new_rsi_node as nat, e)),
        forall|ns: Seq<SymNode>, e: PubEnv| #[trigger] spec_instantiate_word(ns, aw_new_rdi, e)
            == spec_word_from_public(spec_eval_node(ns, rc.new_rdi_node as nat, e)),
        forall|ns: Seq<SymNode>, e: PubEnv| #[trigger] spec_instantiate_word(ns, aw_new_rcx, e)
            == spec_word_from_public(spec_eval_node(ns, rc.new_rcx_node as nat, e)),
        spec_abs_word_is_pub(aw_val, width),
        e_body.vars.len() == (block.num_vars as nat),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, e_body),
        spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e_body),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, e_body),
        spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, e_body) != 0u64,
        spec_fresh_load_env_ok(block.nodes@, step_regions, step_ovs_orig, bound_load, e_body),
        spec_word_to_public(spec_instantiate_word(block.nodes@, aw_rcx, e_body), Width::W64)
            == Some(spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, e_body)),
        spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_body),
        spec_word_to_public(spec_instantiate_word(block.nodes@, aw_rdi, e_body), Width::W64)
            == Some(spec_eval_node(block.nodes@, rc.rdi_hint.unwrap().node as nat, e_body)),
        spec_word_to_public(spec_instantiate_word(block.nodes@, aw_rsi, e_body), Width::W64)
            == Some(spec_eval_node(block.nodes@, rc.rsi_hint.unwrap().node as nat, e_body)),
        spec_mem_access_valid(block.nodes@, func.regions@, width, rc.dst_mem.unwrap(), e_body),
        spec_mem_access_valid(block.nodes@, func.regions@, width, rc.src_mem.unwrap(), e_body),
        spec_m3_word_in_pub_range(
            block.nodes@, func.regions@, prs[prac.pub_range_idx as int], e_body,
            spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, e_body), width,
        ),
        ({
            let rel_w_pre = spec_with_pub_ranges(
                block.nodes@, func.regions@, prs, e_body,
                spec_instantiate_rel(block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body),
            );
            let rdi_ea = spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, e_body);
            match spec_step_inst_ct(inst, inst_len, rel_w_pre) {
                None => false,
                Some(rel_w_step) => forall|k: int| 0 <= k < width.spec_bytes() ==>
                    match #[trigger] rel_w_step.mem[((rdi_ea + k) as u64)] {
                        SecByte::Public(_) => true,
                        _ => false,
                    },
            }
        }),
        ({
            let rel_step_pre = spec_instantiate_rel(
                block.nodes@, step_regions, orig_core.regs@, orig_core.flags, orig_core.rip, step_ovs_orig, e_body,
            );
            let rsi_ea = spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, e_body);
            let aw_inst = spec_instantiate_word(block.nodes@, aw_val, e_body);
            match spec_read_mem_rel(rel_step_pre, rsi_ea, width) {
                None => false,
                Some(sw_step_src) => forall|k: int| 0 <= k < width.spec_bytes() ==>
                    sec_byte_subsumes(aw_inst.bytes[k], sw_step_src.bytes[k]),
            }
        }),
        forall|sw_w: SecWord|
            #[trigger] sec_word_subsumes(spec_instantiate_word(block.nodes@, aw_val, e_body), sw_w, width)
        ==> ({
            let rdi_ea = spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, e_body);
            let rel_base = spec_instantiate_rel(
                block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body,
            );
            spec_write_mem_rel(rel_base, rdi_ea, width, sw_w).is_some()
                && ({
                    let m_ex = spec_write_mem_rel(rel_base, rdi_ea, width, sw_w).unwrap();
                    let e_post = spec_sync_rw_pub_mem(e_body, m_ex);
                    let rel_body = spec_instantiate_rel(
                        block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, e_post,
                    );
                    (forall|a: u64| #[trigger] rel_base.mem_readable[a] ==>
                        sec_byte_subsumes(rel_body.mem[a], m_ex[a]))
                    && spec_mem_write_frame_preserves_invs(
                        block.nodes@, func.regions@, func.region_invs@, e_body, e_post, rdi_ea, width, m_ex,
                    )
                })
        }),
        spec_eval_node(block.nodes@, rc.new_rsi_node as nat, e_body)
            == spec_eval_node(block.nodes@, rc.rsi_hint.unwrap().node as nat, e_body).wrapping_add(width.spec_bytes() as u64),
        spec_eval_node(block.nodes@, rc.new_rdi_node as nat, e_body)
            == spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, e_body).wrapping_add(width.spec_bytes() as u64)
            || spec_eval_node(block.nodes@, rc.new_rdi_node as nat, e_body)
                == spec_eval_node(block.nodes@, rc.rdi_hint.unwrap().node as nat, e_body).wrapping_add(width.spec_bytes() as u64),
        spec_eval_node(block.nodes@, rc.new_rcx_node as nat, e_body)
            == spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, e_body).wrapping_add(0u64.wrapping_sub(1u64)),
        rc.dst_mem.unwrap().addr_node != rc.rdi_hint.unwrap().node ==> (
            spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, e_body)
                == spec_eval_node(block.nodes@, rc.rdi_hint.unwrap().node as nat, e_body)
        ),
        rc.src_mem.unwrap().addr_node != rc.rsi_hint.unwrap().node ==> (
            spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, e_body)
                == spec_eval_node(block.nodes@, rc.rsi_hint.unwrap().node as nat, e_body)
        ),
    ensures
        ({
            let rel_base = spec_instantiate_rel(
                block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body,
            );
            let rel_w_pre = spec_with_pub_ranges(block.nodes@, func.regions@, prs, e_body, rel_base);
            let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
            let rdi_ea = spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, e_body);
            let rsi_ea = spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, e_body);
            let sw_exact = spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap();
            let m_ex = spec_write_mem_rel(rel_base, rdi_ea, width, sw_exact).unwrap();
            let e_post = spec_sync_rw_pub_mem(e_body, m_ex);
            let rel_body = spec_instantiate_rel(
                block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, e_post,
            );
            spec_write_mem_rel(rel_base, rdi_ea, width, sw_exact).is_some()
                && rel_subsumes(rel_body, rel_w_step)
                && (forall|a: u64| #[trigger] rel_base.mem_readable[a] ==>
                    sec_byte_subsumes(rel_body.mem[a], m_ex[a]))
                && (forall|k: int| 0 <= k < width.spec_bytes() ==>
                    #[trigger] m_ex[((rdi_ea + k) as u64)] == rel_w_step.mem[((rdi_ea + k) as u64)])
                && spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_post)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, e_post)
                && spec_mem_write_frame_preserves_invs(
                    block.nodes@, func.regions@, func.region_invs@, e_body, e_post, rdi_ea, width, m_ex,
                )
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_rep_ct);
    reveal(spec_read_mem_rel);
    reveal(spec_write_mem_rel);
    reveal(spec_word_to_public);
    reveal(spec_read_reg_rel);
    let nodes = block.nodes@;
    let rel_base = spec_instantiate_rel(
        nodes, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body,
    );
    let rel_w_pre = spec_with_pub_ranges(nodes, func.regions@, prs, e_body, rel_base);
    let rel_step_pre = spec_instantiate_rel(
        nodes, step_regions, orig_core.regs@, orig_core.flags, orig_core.rip, step_ovs_orig, e_body,
    );
    let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
    let rdi_ea = spec_eval_node(nodes, rc.dst_mem.unwrap().addr_node as nat, e_body);
    let rsi_ea = spec_eval_node(nodes, rc.src_mem.unwrap().addr_node as nat, e_body);
    let sw_exact = spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap();
    let aw_inst = spec_instantiate_word(nodes, aw_val, e_body);
    let sw_step_src = spec_read_mem_rel(rel_step_pre, rsi_ea, width).unwrap();
    assert(spec_regions_env_valid(nodes, step_regions, rdata_base, rdata, e_body)) by {
        assert forall|r: int| 0 <= r < func.regions@.len() implies (
            spec_region_wf(#[trigger] step_regions[r], nodes.len() as int)
        ) by {
            assert(spec_region_wf(func.regions@[r], nodes.len() as int));
        };
    };
    assert forall|k: int| 0 <= k < width.spec_bytes() implies
        sec_byte_subsumes(aw_inst.bytes[k], sw_exact.bytes[k])
    by {
        let ak = (rsi_ea + k) as u64;
        lemma_all_u64_contains(ak);
        let s_reg = func.regions@[src_ridx as int];
        assert(spec_region_wf(s_reg, nodes.len() as int));
        assert(spec_mem_access_valid(nodes, func.regions@, width, rc.src_mem.unwrap(), e_body));
        assert(spec_region_contains(spec_region_base(nodes, s_reg, e_body), spec_region_len(nodes, s_reg, e_body), ak));
        assert(spec_region_wf(step_regions[src_ridx as int], nodes.len() as int));
        assert(spec_region_contains(
            spec_region_base(nodes, step_regions[src_ridx as int], e_body),
            spec_region_len(nodes, step_regions[src_ridx as int], e_body),
            ak,
        ));
        lemma_scan_region_byte_exact(nodes, func.regions@, rdata_base, rdata, orig_ovs, e_body, src_ridx as int, ak, 0);
        lemma_scan_region_byte_exact(nodes, step_regions, rdata_base, rdata, step_ovs_orig, e_body, src_ridx as int, ak, 0);
        let pr_s = prs[prac.pub_range_idx as int];
        reveal(spec_m3_word_in_pub_range);
        reveal(spec_addr_in_pub_ranges);
        assert(spec_addr_in_pub_range(nodes, func.regions@, pr_s, e_body, ak));
        lemma_addr_in_pub_range_implies_in_ranges(nodes, func.regions@, prs, e_body, ak, prac.pub_range_idx as int);
        let s_reg = func.regions@[src_ridx as int];
        let s_off = (ak as int) - (spec_region_base(nodes, s_reg, e_body) as int);
        crate::symbolic::release::lemma_strip_secret_ovs_final_lookup(orig_ovs, src_ridx, s_off);
        if let Some(ab) = spec_lookup_override_opt(orig_ovs, src_ridx, s_off) {
            lemma_lookup_override_some_in_seq(orig_ovs, src_ridx, s_off, ab);
            let oi = choose|oi: int| 0 <= oi < orig_ovs.len()
                && (#[trigger] orig_ovs[oi]).region_idx == src_ridx
                && (orig_ovs[oi].off as int) == s_off
                && orig_ovs[oi].val == ab;
            assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
        }
        assert(rel_step_pre.mem[ak] == rel_w_pre.mem[ak]);
        assert(sw_step_src.bytes[k] == sw_exact.bytes[k]);
    };
    assert(sec_word_subsumes(aw_inst, sw_exact, width));
    assert(spec_overrides_wf(orig_ovs, func.regions@.len() as int, nodes.len() as int));
    assert(spec_overrides_default_compat(func.regions@, orig_ovs));
    assert(sec_word_subsumes(aw_inst, sw_exact, width));
    let m_ex = spec_write_mem_rel(rel_base, rdi_ea, width, sw_exact).unwrap();
    let e_post = spec_sync_rw_pub_mem(e_body, m_ex);
    let rel_body = spec_instantiate_rel(
        nodes, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, e_post,
    );
    let _ = spec_instantiate_word(nodes, aw_rcx, e_body);
    let _ = spec_instantiate_word(nodes, aw_rdi, e_body);
    let _ = spec_instantiate_word(nodes, aw_rsi, e_body);
    let rcx_v = spec_eval_node(nodes, rc.rcx_hint.node as nat, e_body);
    assert(rcx_v.wrapping_add(0u64.wrapping_sub(1u64)) == rcx_v.wrapping_sub(1u64)) by (bit_vector);
    lemma_eval_node_same_sym(nodes, rc.new_rsi_node as nat, e_post, e_body);
    lemma_eval_node_same_sym(nodes, rc.new_rdi_node as nat, e_post, e_body);
    lemma_eval_node_same_sym(nodes, rc.new_rcx_node as nat, e_post, e_body);
    lemma_constraints_and_steps_same_sym(nodes, Seq::empty(), rc.body_steps@, e_post, e_body);
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    lemma_regions_prefix_env_invariant(
        entry_fn, func.num_func_vars as nat, nodes, nodes,
        func.regions@, rdata_base, rdata, e_post, e_body,
    );
    assert(spec_instantiate_regs(nodes, orig_core.regs@, e_post) =~= spec_instantiate_regs(nodes, orig_core.regs@, e_body)) by {
        assert forall|i: int| 0 <= i < 128 implies
            spec_instantiate_regs(nodes, orig_core.regs@, e_post)[i] == spec_instantiate_regs(nodes, orig_core.regs@, e_body)[i]
        by {
            let ob = orig_core.regs@[i];
            if let AbsByte::PubExpr { node, .. } = ob {
                lemma_eval_node_same_sym(nodes, node as nat, e_post, e_body);
            }
        };
    };
    lemma_eval_node_same_sym(nodes, rc.new_rsi_node as nat, e_post, e_body);
    lemma_eval_node_same_sym(nodes, rc.new_rdi_node as nat, e_post, e_body);
    lemma_eval_node_same_sym(nodes, rc.new_rcx_node as nat, e_post, e_body);
    let _ = spec_instantiate_word(nodes, aw_new_rsi, e_post);
    let _ = spec_instantiate_word(nodes, aw_new_rdi, e_post);
    let _ = spec_instantiate_word(nodes, aw_new_rcx, e_post);
    assert(rel_body.regs =~= rel_w_step.regs);
    assert(rel_body.regs.len() == 128 && rel_w_step.regs.len() == 128);
    assert forall|i: int| 0 <= i < 128 implies
        sec_byte_subsumes(#[trigger] rel_body.regs[i], rel_w_step.regs[i])
    by {};
    assert(rel_w_step.rip == rel_w_pre.rip && rel_body.rip == rel_w_step.rip);
    assert(rel_w_step.irq_handler_rip == rel_w_pre.irq_handler_rip && rel_body.irq_handler_rip == rel_w_step.irq_handler_rip);
    if let AbsFlag::Sym(n) = orig_core.flags.cf { lemma_eval_node_same_sym(nodes, n as nat, e_post, e_body); }
    if let AbsFlag::Sym(n) = orig_core.flags.pf { lemma_eval_node_same_sym(nodes, n as nat, e_post, e_body); }
    if let AbsFlag::Sym(n) = orig_core.flags.af { lemma_eval_node_same_sym(nodes, n as nat, e_post, e_body); }
    if let AbsFlag::Sym(n) = orig_core.flags.zf { lemma_eval_node_same_sym(nodes, n as nat, e_post, e_body); }
    if let AbsFlag::Sym(n) = orig_core.flags.sf { lemma_eval_node_same_sym(nodes, n as nat, e_post, e_body); }
    if let AbsFlag::Sym(n) = orig_core.flags.of { lemma_eval_node_same_sym(nodes, n as nat, e_post, e_body); }
    if let AbsFlag::Sym(n) = orig_core.flags.df { lemma_eval_node_same_sym(nodes, n as nat, e_post, e_body); }
    if let AbsFlag::Sym(n) = orig_core.flags.if_flag { lemma_eval_node_same_sym(nodes, n as nat, e_post, e_body); }
    assert(rel_w_step.flags == rel_w_pre.flags && rel_w_pre.flags == rel_base.flags);
    assert(rel_w_step.if_flag == rel_w_pre.if_flag && rel_w_pre.if_flag == rel_base.if_flag);
    assert(rel_flags_subsumes(rel_body.flags, rel_w_step.flags));
    assert(sec_bit_subsumes(rel_body.if_flag, rel_w_step.if_flag));
    assert(rel_w_step.mem_writable == rel_w_pre.mem_writable && rel_body.mem_writable == rel_w_step.mem_writable);
    assert(rel_w_step.mem_sink == rel_w_pre.mem_sink && rel_body.mem_sink == rel_w_step.mem_sink);
    assert(rel_w_step.mem_dma == rel_w_pre.mem_dma && rel_body.mem_dma == rel_w_step.mem_dma);
    lemma_m3_rep_nonzero_step_meta(inst, inst_len, true, width, rel_w_pre, rel_w_step, rcx_v, rdi_ea);
    assert(rel_body.mem_readable == rel_w_step.mem_readable);
    assert forall|a: u64| rel_w_step.mem.dom().contains(a) == spec_all_u64_set().contains(a) by {
        lemma_all_u64_contains(a);
    };
    assert(rel_w_step.mem.dom() =~= spec_all_u64_set());
    assert(rel_w_pre.mem_readable == rel_base.mem_readable);
    assert forall|k: int| 0 <= k < width.spec_bytes() implies
        #[trigger] m_ex[((rdi_ea + k) as u64)] == rel_w_step.mem[((rdi_ea + k) as u64)]
    by {
        let ak = (rdi_ea + k) as u64;
        lemma_all_u64_contains(ak);
        assert(m_ex[ak] == sw_exact.bytes[k]);
        assert(rel_w_step.mem[ak] == sw_exact.bytes[k]);
    };
    lemma_rep_pub_src_mem_subsumes(
        inst, inst_len, width, rdi_ea, sw_exact,
        rel_base, rel_w_pre, rel_w_step, rel_body, m_ex,
    );
    assert(rel_subsumes(rel_body, rel_w_step));
}
#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
fn step_m3_rep_body_pub_src_exec(
    func: &FuncCert<'_>,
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
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    rc: &RepCert<'_>,
    prac: PubRangeAccessCert,
) -> (res: (bool, u8, Option<FreshLoadBind>))
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        spec_block_header_wf(*func, *block),
        block.num_vars < 65535,
        block.nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        old(core).flags.df == AbsFlag::Const(false),
        inst == (X86Inst::RepMovs { width }),
        (rc.zero_node as nat) < block.nodes@.len(),
        block.nodes@[rc.zero_node as int] == SymNode::Const(0),
        (rc.rcx_hint.node as nat) < block.nodes@.len(),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        pr_len <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, block.nodes@.len() as int),
        forall|oi: int, pi: int|
            0 <= oi < *old(ov_len) && 0 <= pi < pr_len
                && (#[trigger] old(overrides)@[oi]).region_idx == (#[trigger] pub_ranges@[pi]).region_idx
            ==> (match old(overrides)@[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        res.0 ==> ({
            let src_ridx = res.1;
            let bound_load = res.2;
            let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
            let prs = pub_ranges@.subrange(0, pr_len as int);
            let step_regions = spec_m3_step_regions(func.regions@, src_ridx);
            let step_ovs_orig = spec_m3_strip_secret_ovs(old_ovs, src_ridx);
            let pre_cur_var = *old(cur_var);
            let post_cur_var = *final(cur_var);
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, block.nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, block.nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int)
            && spec_overrides_default_compat(func.regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && (src_ridx as int) < func.regions@.len()
            && !func.regions@[src_ridx as int].is_dma
            && spec_region_uses_overrides(func.regions@[src_ridx as int].kind)
            && (forall|k: int| 0 <= k < old_ovs.len() && (#[trigger] old_ovs[k]).region_idx == src_ridx ==>
                match old_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true })
            && rc.rdi_hint.is_some()
            && rc.dst_mem.is_some()
            && rc.rsi_hint.is_some()
            && rc.src_mem.is_some()
            && (rc.rdi_hint.unwrap().node as nat) < block.nodes@.len()
            && (rc.dst_mem.unwrap().addr_node as nat) < block.nodes@.len()
            && (rc.rsi_hint.unwrap().node as nat) < block.nodes@.len()
            && (rc.src_mem.unwrap().addr_node as nat) < block.nodes@.len()
            && (prac.pub_range_idx as int) < prs.len()
            && prs[prac.pub_range_idx as int].region_idx == src_ridx
            && (pre_cur_var as int) <= (post_cur_var as int)
            && ((post_cur_var > pre_cur_var) ==> (
                (block.num_entry_vars as int) <= (pre_cur_var as int)
                && (post_cur_var as int) <= (block.num_entry_vars as int) + (block.fresh_vars@.len() as int)
                && spec_state_var_bounds_ok(block.nodes@, func.regions@, *old(core), old_ovs, pre_cur_var)
                && spec_pub_ranges_var_bounds_ok(block.nodes@, prs, pre_cur_var)
            ))
            && match bound_load {
                None => post_cur_var == pre_cur_var,
                Some(flb) => flb.inv_idx.is_none()
                    && flb.var_idx == pre_cur_var
                    && (pre_cur_var as int) < 65535
                    && (post_cur_var as int) == (pre_cur_var as int) + 1
                    && (block.num_entry_vars as int) <= (flb.var_idx as int)
                    && (flb.var_idx as int) - (block.num_entry_vars as int) < block.fresh_vars@.len()
                    && block.fresh_vars@[(flb.var_idx - block.num_entry_vars) as int] == FreshVarDecl::Unconstrained
                    && flb.addr_node == rc.src_mem.unwrap().addr_node
                    && flb.width == width
                    && (flb.addr_node as int) < block.nodes@.len()
                    && spec_node_var_bound(block.nodes@, flb.addr_node as nat) <= pre_cur_var
                    && spec_node_var_bound(block.nodes@, rc.rcx_hint.node as nat) <= pre_cur_var
                    && spec_bound_load_valid(
                        block.nodes@, step_regions, rdata_base, rdata@, rc.body_steps@,
                        step_ovs_orig, func.region_invs@, flb,
                    ),
            }
            && (forall|env: PubEnv|
                env.vars.len() == (block.num_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                ==> ({
                    let rsi_ea = spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, env);
                    let rdi_ea = spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, env);
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                    );
                    let rel_w_pre = spec_with_pub_ranges(block.nodes@, func.regions@, prs, env, rel_base);
                    spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, env)
                        && spec_m3_word_in_pub_range(block.nodes@, func.regions@, prs[prac.pub_range_idx as int], env, rsi_ea, width)
                        && spec_step_inst_ct(inst, inst_len, rel_w_pre).is_some()
                        && ({
                            let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
                            forall|k: int| 0 <= k < width.spec_bytes() ==>
                                match #[trigger] rel_w_step.mem[((rdi_ea + k) as u64)] {
                                    SecByte::Public(_) => true,
                                    _ => false,
                                }
                        })
                }))
            && (forall|e_body: PubEnv|
                e_body.vars.len() == (block.num_vars as nat)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, e_body)
                    && spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e_body)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, e_body)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, e_body) != 0u64
                    && spec_fresh_load_env_ok(block.nodes@, step_regions, step_ovs_orig, bound_load, e_body)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip, old_ovs, e_body,
                    );
                    let rel_w_pre = spec_with_pub_ranges(block.nodes@, func.regions@, prs, e_body, rel_base);
                    let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
                    let rdi_ea = spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, e_body);
                    let rsi_ea = spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, e_body);
                    let sw_exact = spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap();
                    let m_ex = spec_write_mem_rel(rel_base, rdi_ea, width, sw_exact).unwrap();
                    let e_post = spec_sync_rw_pub_mem(e_body, m_ex);
                    let rel_body = spec_instantiate_rel(
                        block.nodes@, func.regions@, final(core).regs@, final(core).flags, final(core).rip,
                        final(overrides)@.subrange(0, *final(ov_len) as int), e_post,
                    );
                    spec_step_inst_ct(inst, inst_len, rel_w_pre).is_some()
                        && spec_read_mem_rel(rel_w_pre, rsi_ea, width).is_some()
                        && spec_write_mem_rel(rel_base, rdi_ea, width, sw_exact).is_some()
                        && rel_subsumes(rel_body, rel_w_step)
                        && (forall|a: u64| #[trigger] rel_base.mem_readable[a] ==>
                            sec_byte_subsumes(rel_body.mem[a], m_ex[a]))
                        && (forall|k: int| 0 <= k < width.spec_bytes() ==>
                            #[trigger] m_ex[((rdi_ea + k) as u64)] == rel_w_step.mem[((rdi_ea + k) as u64)])
                        && (forall|k: int| 0 <= k < width.spec_bytes() ==>
                            match #[trigger] rel_w_step.mem[((rdi_ea + k) as u64)] {
                                SecByte::Public(_) => true,
                                _ => false,
                            })
                        && spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_post)
                        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, e_post)
                        && spec_mem_write_frame_preserves_invs(
                            block.nodes@, func.regions@, func.region_invs@, e_body, e_post, rdi_ea, width, m_ex,
                        )
                }))
        }),
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let curr_rip = core.rip;
    let ghost orig_core = *core;
    let ghost orig_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost prs = pub_ranges@.subrange(0, pr_len as int);
    let pre_cur_var = *cur_var;
    if func.regions.len() > MAX_M3_REGIONS {
        return (false, 0, None);
    }
    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@,
            func.func_nodes@.subrange(0, func.entry_func_node_len as int),
            func.precond_steps@, nodes@,
        );
    }
    let aw_rcx = read_reg_abs_exec(&core.regs, 1, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rcx, Width::W64, rc.rcx_hint) {
        return (false, 0, None);
    }
    let arm_ne = Constraint::Ne { a: rc.rcx_hint.node, b: rc.zero_node };
    let empty_hyps: &[Constraint] = &[];
    if !check_hyp_list_valid(
        nodes, num_vars, steps, Some(arm_ne), empty_hyps,
        rc.body_hyps, rc.body_hyp_sources, rc.body_steps,
    ) {
        return (false, 0, None);
    }
    let wb_u64 = width.byte_len() as u64;
    let (Some(h_rdi), Some(mc_dst), Some(h_rsi), Some(mc_src)) = (rc.rdi_hint, rc.dst_mem, rc.rsi_hint, rc.src_mem) else {
        return (false, 0, None);
    };
    let aw_rdi = read_reg_abs_exec(&core.regs, 7, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, rc.body_steps, aw_rdi, Width::W64, h_rdi) {
        return (false, 0, None);
    }
    if (mc_dst.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(rc.body_steps, mc_dst.addr_eq_step, h_rdi.node, mc_dst.addr_node)
    {
        return (false, 0, None);
    }
    if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps, width, &mc_dst) {
        return (false, 0, None);
    }
    if !check_node_is_offset64(
        nodes, num_vars, rc.body_steps, h_rdi.node, wb_u64,
        rc.new_rdi_raw_node, rc.new_rdi_node, rc.new_rdi_eq_step,
    ) {
        return (false, 0, None);
    }
    if !check_node_is_offset64(
        nodes, num_vars, rc.body_steps, rc.rcx_hint.node, 0u64.wrapping_sub(1u64),
        rc.new_rcx_raw_node, rc.new_rcx_node, rc.new_rcx_eq_step,
    ) {
        return (false, 0, None);
    }
    let aw_rsi = read_reg_abs_exec(&core.regs, 6, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, rc.body_steps, aw_rsi, Width::W64, h_rsi) {
        return (false, 0, None);
    }
    if (mc_src.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(rc.body_steps, mc_src.addr_eq_step, h_rsi.node, mc_src.addr_node)
    {
        return (false, 0, None);
    }
    if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps, width, &mc_src) {
        return (false, 0, None);
    }
    if !check_pub_range_access_exec(
        nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps,
        pub_ranges, pr_len, width, &mc_src, &prac,
    ) {
        return (false, 0, None);
    }
    if !check_node_is_offset64(
        nodes, num_vars, rc.body_steps, h_rsi.node, wb_u64,
        rc.new_rsi_raw_node, rc.new_rsi_node, rc.new_rsi_eq_step,
    ) {
        return (false, 0, None);
    }

    let src_ridx = mc_src.region_idx;
    if (src_ridx as usize) >= func.regions.len() || func.regions[src_ridx as usize].is_dma {
        return (false, 0, None);
    }
    if !region_uses_overrides_exec(func.regions[src_ridx as usize].kind) {
        return (false, 0, None);
    }
    let n_regs = func.regions.len();
    let mut step_regions_arr = [MemRegionSpec {
        kind: RegionKind::BufferRw,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
        base_node: 0,
        len_node: 0,
    }; MAX_M3_REGIONS];
    let mut step_ovs_arr = [TrackedMemByte { region_idx: 0, off: 0, val: AbsByte::Const(0) }; MAX_M3_STEP_OVS];
    let mut step_ov_len: usize = 0;
    if !build_m3_pub_src_view_exec(
        func.regions, overrides, *ov_len, src_ridx, Ghost(nodes@.len() as int),
        &mut step_regions_arr, &mut step_ovs_arr, &mut step_ov_len,
    ) {
        return (false, 0, None);
    }

    if pre_cur_var < block.num_entry_vars {
        return (false, 0, None);
    }
    if !check_state_var_bounds_exec(nodes, func.regions, core, overrides, *ov_len, var_bounds, pre_cur_var) {
        return (false, 0, None);
    }
    proof {
        assert forall|k: int| 0 <= k < (pr_len as int) implies
            (#[trigger] pub_ranges@[k]).off_node < nodes@.len()
            && pub_ranges@[k].len_node < nodes@.len()
        by {
            assert(pub_ranges@.subrange(0, pr_len as int)[k] == pub_ranges@[k]);
        };
    }
    if !check_pub_ranges_var_bounds_exec(pub_ranges, pr_len, var_bounds, pre_cur_var, Ghost(nodes@)) {
        return (false, 0, None);
    }
    if var_bounds[mc_src.addr_node as usize] > pre_cur_var || var_bounds[rc.rcx_hint.node as usize] > pre_cur_var {
        return (false, 0, None);
    }

    let step_regions = &step_regions_arr[0..n_regs];
    proof {
        assert(step_regions@ =~= step_regions_arr@.subrange(0, n_regs as int));
        assert forall|i: int| 0 <= i < func.region_invs@.len() implies
            #[trigger] spec_region_inv_basic_wf(func.region_invs@[i], step_regions@, nodes@)
        by {
            assert(spec_region_inv_basic_wf(func.region_invs@[i], func.regions@, nodes@));
        };
        lemma_step_regions_mem_access_valid(
            nodes@, func.regions@, step_regions@, rc.body_steps@, rdata_base, rdata@, width, mc_src, src_ridx,
        );
    }
    let bctx = StepBlockCtx {
        num_entry_vars: block.num_entry_vars,
        fresh_vars: block.fresh_vars,
        region_invs: func.region_invs,
    };
    let mut rep_bound_load: Option<FreshLoadBind> = None;
    let Some(aw_val) = read_mem_abs_exec(
        nodes, num_vars, step_regions, rc.body_steps, rdata_base, rdata,
        &step_ovs_arr, step_ov_len, bctx, cur_var, &mut rep_bound_load, width, &mc_src,
    ) else {
        return (false, 0, None);
    };
    if let Some(flb) = rep_bound_load {
        if flb.inv_idx.is_some()
            || flb.var_idx != pre_cur_var
            || *cur_var != pre_cur_var + 1
            || flb.addr_node != mc_src.addr_node
            || !width_eq_exec(flb.width, width)
        {
            return (false, 0, None);
        }
    }
    if !check_abs_word_is_pub(aw_val, width) {
        return (false, 0, None);
    }
    if !region_is_writable_exec(func.regions[mc_dst.region_idx as usize].kind)
        || !write_mem_abs_exec(
            nodes, num_vars, func.regions, func.region_invs, rc.body_steps,
            rdata_base, rdata, overrides, ov_len, width, aw_val, &mc_dst,
        )
    {
        return (false, 0, None);
    }

    let aw_new_rsi = word_from_node_abs(rc.new_rsi_node, nodes.len());
    write_reg_abs_exec(&mut core.regs, 6, Width::W64, true, aw_new_rsi, Ghost(nodes@.len() as int));
    let aw_new_rdi = word_from_node_abs(rc.new_rdi_node, nodes.len());
    write_reg_abs_exec(&mut core.regs, 7, Width::W64, true, aw_new_rdi, Ghost(nodes@.len() as int));
    let aw_new_rcx = word_from_node_abs(rc.new_rcx_node, nodes.len());
    write_reg_abs_exec(&mut core.regs, 1, Width::W64, true, aw_new_rcx, Ghost(nodes@.len() as int));
    core.rip = curr_rip;

    proof {
        let step_ovs_orig = spec_m3_strip_secret_ovs(orig_ovs, src_ridx);
        assert forall|env: PubEnv|
            env.vars.len() == (block.num_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, env)
                && spec_eval_node(nodes@, rc.rcx_hint.node as nat, env) != 0u64
            implies ({
                let rsi_ea = spec_eval_node(nodes@, mc_src.addr_node as nat, env);
                let rdi_ea = spec_eval_node(nodes@, mc_dst.addr_node as nat, env);
                let rel_base = spec_instantiate_rel(
                    nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env,
                );
                let rel_w_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, env, rel_base);
                spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, env)
                    && spec_m3_word_in_pub_range(nodes@, func.regions@, prs[prac.pub_range_idx as int], env, rsi_ea, width)
                    && spec_step_inst_ct(inst, inst_len, rel_w_pre).is_some()
                    && ({
                        let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
                        forall|k: int| 0 <= k < width.spec_bytes() ==>
                            match #[trigger] rel_w_step.mem[((rdi_ea + k) as u64)] {
                                SecByte::Public(_) => true,
                                _ => false,
                            }
                    })
            })
        by {
            assert(empty_hyps@ =~= Seq::empty());
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, env));
            lemma_eval_const_node(nodes@, rc.zero_node as nat, 0u64, env);
            let _ = spec_instantiate_word(nodes@, aw_rcx, env);
            let _ = spec_instantiate_word(nodes@, aw_rdi, env);
            let _ = spec_instantiate_word(nodes@, aw_rsi, env);
            assert(spec_eval_constraint(nodes@, arm_ne, env));
            if spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, env) {
                reveal(spec_m3_word_in_pub_range);
                let _ = ((spec_eval_node(nodes@, mc_src.addr_node as nat, env) + 0) as u64);
                let _ = ((spec_eval_node(nodes@, mc_src.addr_node as nat, env) + 1) as u64);
                let _ = ((spec_eval_node(nodes@, mc_src.addr_node as nat, env) + 2) as u64);
                let _ = ((spec_eval_node(nodes@, mc_src.addr_node as nat, env) + 3) as u64);
                let _ = ((spec_eval_node(nodes@, mc_src.addr_node as nat, env) + 4) as u64);
                let _ = ((spec_eval_node(nodes@, mc_src.addr_node as nat, env) + 5) as u64);
                let _ = ((spec_eval_node(nodes@, mc_src.addr_node as nat, env) + 6) as u64);
                let _ = ((spec_eval_node(nodes@, mc_src.addr_node as nat, env) + 7) as u64);
                assert(spec_m3_word_in_pub_range(
                    nodes@, func.regions@, prs[prac.pub_range_idx as int], env,
                    spec_eval_node(nodes@, mc_src.addr_node as nat, env), width,
                ));
            }
            lemma_rep_pub_src_pre_env_step_is_some(
                *func, *block, rdata_base, rdata@, inst, inst_len, width, *rc, prac,
                orig_core, orig_ovs, prs, aw_rcx, aw_rdi, aw_rsi, arm_ne, src_ridx, env,
            );
        };

        assert forall|e_body: PubEnv|
            e_body.vars.len() == (block.num_vars as nat)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, e_body)
                && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e_body)
                && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, e_body)
                && spec_eval_node(nodes@, rc.rcx_hint.node as nat, e_body) != 0u64
                && spec_fresh_load_env_ok(nodes@, step_regions@, step_ovs_orig, rep_bound_load, e_body)
            implies ({
                let rel_base = spec_instantiate_rel(
                    nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body,
                );
                let rel_w_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, e_body, rel_base);
                let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
                let rdi_ea = spec_eval_node(nodes@, mc_dst.addr_node as nat, e_body);
                let rsi_ea = spec_eval_node(nodes@, mc_src.addr_node as nat, e_body);
                let sw_exact = spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap();
                let m_ex = spec_write_mem_rel(rel_base, rdi_ea, width, sw_exact).unwrap();
                let e_post = spec_sync_rw_pub_mem(e_body, m_ex);
                let rel_body = spec_instantiate_rel(
                    nodes@, func.regions@, core.regs@, core.flags, core.rip,
                    overrides@.subrange(0, *ov_len as int), e_post,
                );
                spec_step_inst_ct(inst, inst_len, rel_w_pre).is_some()
                    && spec_read_mem_rel(rel_w_pre, rsi_ea, width).is_some()
                    && spec_write_mem_rel(rel_base, rdi_ea, width, sw_exact).is_some()
                    && rel_subsumes(rel_body, rel_w_step)
                    && (forall|a: u64| #[trigger] rel_base.mem_readable[a] ==>
                        sec_byte_subsumes(rel_body.mem[a], m_ex[a]))
                    && (forall|k: int| 0 <= k < width.spec_bytes() ==>
                        #[trigger] m_ex[((rdi_ea + k) as u64)] == rel_w_step.mem[((rdi_ea + k) as u64)])
                    && (forall|k: int| 0 <= k < width.spec_bytes() ==>
                        match #[trigger] rel_w_step.mem[((rdi_ea + k) as u64)] {
                            SecByte::Public(_) => true,
                            _ => false,
                        })
                    && spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_post)
                    && spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, e_post)
                    && spec_mem_write_frame_preserves_invs(
                        nodes@, func.regions@, func.region_invs@, e_body, e_post, rdi_ea, width, m_ex,
                    )
            })
        by {
            assert(empty_hyps@ =~= Seq::empty());
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, e_body));
            lemma_eval_const_node(nodes@, rc.zero_node as nat, 0u64, e_body);
            let _ = spec_instantiate_word(nodes@, aw_rcx, e_body);
            let _ = spec_instantiate_word(nodes@, aw_rdi, e_body);
            let _ = spec_instantiate_word(nodes@, aw_rsi, e_body);
            let _ = spec_instantiate_word(nodes@, aw_val, e_body);
            assert(spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_body));
            assert(spec_regions_env_valid(nodes@, step_regions@, rdata_base, rdata@, e_body)) by {
                assert forall|r: int| 0 <= r < func.regions@.len() implies (
                    spec_region_wf(#[trigger] step_regions@[r], nodes@.len() as int)
                ) by {
                    assert(spec_region_wf(func.regions@[r], nodes@.len() as int));
                };
            };
            if h_rdi.node != mc_dst.addr_node {
                assert(spec_eval_constraint(nodes@, rc.body_steps@[mc_dst.addr_eq_step.unwrap() as int].out, e_body));
            }
            if h_rsi.node != mc_src.addr_node {
                assert(spec_eval_constraint(nodes@, rc.body_steps@[mc_src.addr_eq_step.unwrap() as int].out, e_body));
            }
            let rel_base = spec_instantiate_rel(
                nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body,
            );
            let rel_w_pre = spec_with_pub_ranges(nodes@, func.regions@, prs, e_body, rel_base);
            let rsi_ea = spec_eval_node(nodes@, mc_src.addr_node as nat, e_body);
            let rdi_ea = spec_eval_node(nodes@, mc_dst.addr_node as nat, e_body);
            assert(spec_read_mem_rel(rel_w_pre, rsi_ea, width).is_some()) by {
                reveal(spec_step_inst_ct);
                reveal(spec_step_rep_ct);
            };
            let sw_exact = spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap();
            let post_ovs = overrides@.subrange(0, *ov_len as int);
            reveal(spec_m3_word_in_pub_range);
            let _ = ((rsi_ea + 0) as u64);
            let _ = ((rsi_ea + 1) as u64);
            let _ = ((rsi_ea + 2) as u64);
            let _ = ((rsi_ea + 3) as u64);
            let _ = ((rsi_ea + 4) as u64);
            let _ = ((rsi_ea + 5) as u64);
            let _ = ((rsi_ea + 6) as u64);
            let _ = ((rsi_ea + 7) as u64);
            assert(spec_m3_word_in_pub_range(nodes@, func.regions@, prs[prac.pub_range_idx as int], e_body, rsi_ea, width));
            lemma_rep_pub_src_body_env_refinement(
                *func, *block, rdata_base, rdata@, inst, inst_len, width, *rc, prac,
                orig_core, orig_ovs, *core, post_ovs, prs,
                aw_rcx, aw_rdi, aw_rsi, aw_val, aw_new_rsi, aw_new_rdi, aw_new_rcx,
                arm_ne, src_ridx, step_regions@, step_ovs_orig, rep_bound_load, e_body,
            );
        };
    }
    (true, src_ridx, rep_bound_load)
}

/// Ensures no active override entry touches `AbsByte::Param(_)` on region `target_ridx`.
fn check_region_has_no_param_ov_exec(
    overrides: &[TrackedMemByte],
    ov_len: usize,
    target_ridx: u8,
) -> (ok: bool)
    requires
        ov_len <= overrides@.len(),
    ensures
        ok ==> forall|oi: int|
            0 <= oi < ov_len && (#[trigger] overrides@[oi]).region_idx == target_ridx
            ==> (match overrides@[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
{
    let mut oi: usize = 0;
    while oi < ov_len
        invariant
            0 <= oi <= ov_len,
            ov_len <= overrides@.len(),
            forall|k: int| 0 <= k < oi && (#[trigger] overrides@[k]).region_idx == target_ridx
                ==> (match overrides@[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
        decreases ov_len - oi,
    {
        let ov = overrides[oi];
        if ov.region_idx == target_ridx && matches!(ov.val, AbsByte::Param(_) | AbsByte::CallerXmm(_)) {
            return false;
        }
        oi += 1;
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_m3_rep_nonzero_untouched_preserved(
    func: FuncCert<'_>,
    m3_func: Option<M3FuncCert<'_>>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    ext: ExtStepInput,
    obs: SpecObs,
    dst_mc: MemAccessCert,
    cur_untouched: u64,
    nb: int,
    env: PubEnv,
    e_mem: PubEnv,
    nenv: PubEnv,
    rdi_ea: u64,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_post: SpecConcreteState,
    s2_post: SpecConcreteState,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_m3_func_opt_wf(func, m3_func),
        spec_block_header_wf(func, block),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        0 <= nb && spec_m3_func_opt_block_lt(m3_func, nb),
        nb < func.blocks@.len(),
        spec_mask_subset(
            spec_eff_m3_untouched(m3_func, nb),
            spec_clear_region_bit(cur_untouched, dst_mc.region_idx as int),
        ),
        (dst_mc.region_idx as int) < func.regions@.len(),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, e_mem),
        spec_mem_access_valid(block.nodes@, func.regions@, width, dst_mc, e_mem),
        spec_eval_node(block.nodes@, dst_mc.addr_node as nat, e_mem) == rdi_ea,
        e_mem.vars.len() >= (func.num_func_vars as nat),
        nenv.vars.len() >= (func.num_func_vars as nat),
        e_mem.pub_mem == env.pub_mem,
        nenv.pub_mem == env.pub_mem,
        spec_env_agrees_func_prefix(func.num_func_vars as nat, e_mem, env),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, nenv, env),
        eval_inst_ext_spec(inst, inst_len, ext, s1_pre) == Some((s1_post, obs)),
        eval_inst_ext_spec(inst, inst_len, ext, s2_pre) == Some((s2_post, obs)),
        obs.mem_write == Some((rdi_ea, spec_width_u8(width))),
    ensures
        spec_mask_subset(spec_eff_m3_untouched(m3_func, nb), cur_untouched),
        spec_untouched_mem_holds(
            func.blocks@[nb].nodes@,
            func.regions@,
            spec_eff_m3_untouched(m3_func, nb),
            nenv,
            s1_pre,
            s1_post,
        ),
        spec_untouched_mem_holds(
            func.blocks@[nb].nodes@,
            func.regions@,
            spec_eff_m3_untouched(m3_func, nb),
            nenv,
            s2_pre,
            s2_post,
        ),
{
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let post_u = spec_clear_region_bit(cur_untouched, dst_mc.region_idx as int);
    lemma_mask_subset_clear(cur_untouched, dst_mc.region_idx as int);
    lemma_mask_subset_trans(spec_eff_m3_untouched(m3_func, nb), post_u, cur_untouched);
    lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1_pre);
    lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2_pre);
    let t1 = eval_inst_ext_spec(inst, inst_len, ext, s1_pre).unwrap();
    let t2 = eval_inst_ext_spec(inst, inst_len, ext, s2_pre).unwrap();
    assert(t1.0 == s1_post && t1.1 == obs);
    assert(t2.0 == s2_post && t2.1 == obs);
    let nb_mask = spec_eff_m3_untouched(m3_func, nb);
    let dst_r = dst_mc.region_idx as int;
    assert(spec_regions_wf(func.regions@, entry_fn.len() as int));
    assert(spec_region_wf(func.regions@[dst_r], entry_fn.len() as int));
    assert forall|a: u64|
        #[trigger] spec_addr_in_region_mask(func.blocks@[nb].nodes@, func.regions@, nb_mask, nenv, a)
    implies (s1_post.mem[a] == s1_pre.mem[a] && s2_post.mem[a] == s2_pre.mem[a]) by {
        let r = choose|r: int|
            0 <= r < func.regions@.len()
            && spec_mask_has_region(nb_mask, r)
            && spec_region_contains(
                spec_region_base(func.blocks@[nb].nodes@, #[trigger] func.regions@[r], nenv),
                spec_region_len(func.blocks@[nb].nodes@, func.regions@[r], nenv),
                a,
            );
        assert(spec_mask_has_region(nb_mask, r));
        lemma_mask_has_region_bounds(nb_mask, r);
        assert(spec_mask_has_region(post_u, r));
        lemma_clear_region_bit_spec(cur_untouched, dst_r, r);
        assert(r != dst_r);
        assert(spec_mask_has_region(cur_untouched, r));
        assert(func.regions@[r].kind == RegionKind::BufferRw);
        assert(spec_block_header_wf(func, func.blocks@[nb]));
        assert(spec_region_wf(func.regions@[r], entry_fn.len() as int));
        lemma_eval_node_prefix(entry_fn, func.blocks@[nb].nodes@, func.regions@[r].base_node as nat, nenv);
        lemma_eval_node_prefix(entry_fn, block.nodes@, func.regions@[r].base_node as nat, e_mem);
        lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, func.regions@[r].base_node as nat, nenv, e_mem);
        lemma_eval_node_prefix(entry_fn, func.blocks@[nb].nodes@, func.regions@[r].len_node as nat, nenv);
        lemma_eval_node_prefix(entry_fn, block.nodes@, func.regions@[r].len_node as nat, e_mem);
        lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, func.regions@[r].len_node as nat, nenv, e_mem);
        assert(spec_region_contains(
            spec_region_base(block.nodes@, func.regions@[r], e_mem),
            spec_region_len(block.nodes@, func.regions@[r], e_mem),
            a,
        ));
        assert(!spec_regions_may_overlap(func.regions@[r].kind, func.regions@[dst_r].kind));
        assert(spec_ranges_disjoint(
            spec_region_base(block.nodes@, func.regions@[r], e_mem),
            spec_region_len(block.nodes@, func.regions@[r], e_mem) as nat,
            spec_region_base(block.nodes@, func.regions@[dst_r], e_mem),
            spec_region_len(block.nodes@, func.regions@[dst_r], e_mem) as nat,
        ));
        assert(spec_width_u8(width) == (width.spec_bytes() as u8));
        if (rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + (spec_width_u8(width) as int) {
            let k = (a as int) - (rdi_ea as int);
            let ak_chk = ((spec_eval_node(block.nodes@, dst_mc.addr_node as nat, e_mem) + k) as u64);
            assert(ak_chk == a);
            assert(spec_region_contains(
                spec_region_base(block.nodes@, func.regions@[dst_r], e_mem),
                spec_region_len(block.nodes@, func.regions@[dst_r], e_mem),
                ak_chk,
            ));
            assert(false);
        }
        assert(t1.0.mem[a] == s1_pre.mem[a] && t2.0.mem[a] == s2_pre.mem[a]);
        assert(s1_post.mem[a] == s1_pre.mem[a] && s2_post.mem[a] == s2_pre.mem[a]);
    };
}

/// General non-zero `RepMovs` helper with `DF == 0` and source covered by `PubMemRange` (`prac`).
#[verifier::spinoff_prover]
#[verifier::rlimit(260)]
pub(crate) fn check_m3_term_rep_nonzero_pub_src_exec(
    func: &FuncCert<'_>,
    m3_func: &M3FuncCert<'_>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    prac: PubRangeAccessCert,
    term_pub_range_write: Option<PubRangeWriteCert>,
    rc: &RepCert<'_>,
    edge2_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_wf(*func, *m3_func),
        spec_block_header_wf(*func, *block),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        block.num_vars < 65535,
        block.nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        old(core).flags.df == AbsFlag::Const(false),
        inst == (X86Inst::RepMovs { width }),
        (rc.zero_node as nat) < block.nodes@.len(),
        block.nodes@[rc.zero_node as int] == SymNode::Const(0),
        (rc.rcx_hint.node as nat) < block.nodes@.len(),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), func.regions@, block.nodes@.len() as int),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                    spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_step_inst_ct(
                        inst, inst_len,
                        spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        ),
                    ).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                #![trigger
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env1, s1_post),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env2, s2_post)
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(*func, *block, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                    && ({
                        let rel_base = spec_instantiate_rel(
                            block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_pre = spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        );
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                    })
                ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && next_b < m3_func.blocks@.len()
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                    && spec_mask_subset(m3_func.blocks@[next_b].entry_untouched_regions, cur_untouched)
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        m3_func.blocks@[next_b].entry_untouched_regions, next_env, s1_pre, s1_post,
                    )
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        m3_func.blocks@[next_b].entry_untouched_regions, next_env, s2_pre, s2_post,
                    )
                    && #[trigger] rel_matches(
                        spec_m3_block_entry_rel(*func, func.blocks@[next_b], m3_func.blocks@[next_b], next_env),
                        param_env1, s1_post,
                    )
                    && rel_matches(
                        spec_m3_block_entry_rel(*func, func.blocks@[next_b], m3_func.blocks@[next_b], next_env),
                        param_env2, s2_post,
                    )
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post))
        ),
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let Some(ref le) = rc.loop_edge else { return false; };
    let Some(rdi_hint) = rc.rdi_hint else { return false; };
    let Some(ref dst_mc) = rc.dst_mem else { return false; };

    if !check_no_param_ov_on_pub_range_regions_exec(overrides, *ov_len, pub_ranges, *pr_len) {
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

    let aw_rcx = read_reg_abs_exec(&core.regs, 1, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rcx, Width::W64, rc.rcx_hint) {
        return false;
    }
    let aw_rdi = read_reg_abs_exec(&core.regs, 7, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, rc.body_steps, aw_rdi, Width::W64, rdi_hint) {
        return false;
    }
    if (dst_mc.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(rc.body_steps, dst_mc.addr_eq_step, rdi_hint.node, dst_mc.addr_node)
    {
        return false;
    }
    if (dst_mc.region_idx as usize) >= func.regions.len() {
        return false;
    }
    proof {
        assert(spec_block_header_wf(*func, *block));
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.entry_node_len as int);
        lemma_regions_wf_monotone(func.regions@, block.entry_node_len as int, nodes@.len() as int);
    }
    if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps, width, dst_mc) {
        return false;
    }
    if term_pub_range_write.is_some() && !check_region_has_no_param_ov_exec(overrides, *ov_len, dst_mc.region_idx) {
        return false;
    }

    let ghost orig_core = *core;
    let ghost orig_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost orig_prs = pub_ranges@.subrange(0, *pr_len as int);
    let ghost pre_cur_var = *cur_var;
    let pre_cur_var_exec = *cur_var;
    let ghost orig_no_param_dst = term_pub_range_write.is_some();
    proof {
        assert forall|oi: int, pi: int|
            0 <= oi < orig_ovs.len() && 0 <= pi < orig_prs.len()
                && (#[trigger] orig_ovs[oi]).region_idx == (#[trigger] orig_prs[pi]).region_idx
            implies (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true })
        by {
            assert(orig_ovs[oi] == overrides@[oi]);
            assert(orig_prs[pi] == pub_ranges@[pi]);
        };
        if orig_no_param_dst {
            assert forall|oi: int|
                0 <= oi < orig_ovs.len() && (#[trigger] orig_ovs[oi]).region_idx == dst_mc.region_idx
                implies (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true })
            by {
                assert(orig_ovs[oi] == overrides@[oi]);
            };
        }
    }

    let (step_ok, pub_src_ridx, rep_bound_load) = step_m3_rep_body_pub_src_exec(
        func, block, rdata_base, rdata, var_bounds, cur_var, core, overrides, ov_len,
        pub_ranges, *pr_len, inst, inst_len, width, rc, prac,
    );
    if !step_ok {
        return false;
    }
    if let Some(ref prw) = term_pub_range_write {
        if !apply_pub_range_write_exec(
            nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps,
            var_bounds, pre_cur_var_exec, pub_ranges, pr_len, width, dst_mc, prw,
        ) {
            return false;
        }
    }
    let empty_hyps: &[Constraint] = &[];
    if !check_m3_edge_cert(
        func, Some(m3_func), rdata_base, rdata, nodes, num_vars, rc.body_steps,
        None, empty_hyps, core, overrides, *ov_len, pub_ranges, *pr_len, le, edge2_ranges, &[],
    ) {
        return false;
    }
    if !check_mask_subset_exec(
        m3_func.blocks[le.target_block as usize].entry_untouched_regions,
        clear_region_bit_exec(cur_untouched, dst_mc.region_idx as usize),
    ) {
        return false;
    }

    proof {
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let post_ovs = overrides@.subrange(0, *ov_len as int);
        let post_prs = pub_ranges@.subrange(0, *pr_len as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, nodes@,
        );
        if orig_no_param_dst {
            assert forall|oi: int, pi: int|
                0 <= oi < orig_ovs.len() && 0 <= pi < post_prs.len()
                    && (#[trigger] orig_ovs[oi]).region_idx == (#[trigger] post_prs[pi]).region_idx
                implies (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true })
            by {
                assert(pub_ranges@[pi] == post_prs[pi]);
                if spec_pub_range_in_seq(pub_ranges@[pi], orig_prs) {
                    let k = choose|k: int| 0 <= k < orig_prs.len() && #[trigger] orig_prs[k] == post_prs[pi];
                    assert(orig_ovs[oi].region_idx == orig_prs[k].region_idx);
                } else {
                    assert(post_prs[pi].region_idx == dst_mc.region_idx);
                }
            };
        }

        assert forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, orig_prs, env,
                spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env),
            )]
            env.vars.len() == (block.num_vars as nat)
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
                spec_step_inst_ct(
                    inst, inst_len,
                    spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_base),
                ).is_some()
            })
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
        };

        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_post: SpecConcreteState, s2_post: SpecConcreteState|
            #![trigger
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env))).unwrap(), param_env1, s1_post),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env))).unwrap(), param_env2, s2_post)
            ]
            env.vars.len() == (block.num_vars as nat)
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                && ({
                    let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
                    let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_base);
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
                && next_b < m3_func.blocks@.len()
                && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                && spec_all_constraints_hold(
                    func.blocks@[next_b].nodes@,
                    func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                    next_env,
                )
                && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                && spec_mask_subset(m3_func.blocks@[next_b].entry_untouched_regions, cur_untouched)
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    m3_func.blocks@[next_b].entry_untouched_regions, next_env, s1_pre, s1_post,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    m3_func.blocks@[next_b].entry_untouched_regions, next_env, s2_pre, s2_post,
                )
                && #[trigger] rel_matches(
                    spec_m3_block_entry_rel(*func, func.blocks@[next_b], m3_func.blocks@[next_b], next_env),
                    param_env1, s1_post,
                )
                && rel_matches(
                    spec_m3_block_entry_rel(*func, func.blocks@[next_b], m3_func.blocks@[next_b], next_env),
                    param_env2, s2_post,
                )
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            let rel_pre_0 = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
            let rel_w_0 = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_pre_0);
            let rel_w_step0 = spec_step_inst_ct(inst, inst_len, rel_w_0).unwrap();

            let step_regions = spec_m3_step_regions(func.regions@, pub_src_ridx);
            let step_ovs_orig = spec_m3_strip_secret_ovs(orig_ovs, pub_src_ridx);
            let e_body = match rep_bound_load {
                None => env,
                Some(flb) => {
                    let rsi_ea0 = spec_eval_node(nodes@, rc.src_mem.unwrap().addr_node as nat, env);
                    let val = spec_mem_pub_word_at(nodes@, step_regions, step_ovs_orig, env, rsi_ea0, width);
                    lemma_m3_bind_unconstrained_vars(
                        *func, *block, rdata_base, rdata@, orig_core, orig_ovs, orig_prs,
                        pre_cur_var, *cur_var, seq![val], env,
                    );
                    let e_b = spec_bind_fresh_load_env(nodes@, step_regions, step_ovs_orig, flb, env);
                    let vs = seq![val];
                    assert(vs.drop_last() =~= Seq::<u64>::empty());
                    assert(spec_bind_ext_vars_env(env, pre_cur_var, Seq::<u64>::empty()).vars =~= env.vars);
                    assert(spec_bind_ext_vars_env(env, pre_cur_var, Seq::<u64>::empty()) == env);
                    assert(flb.addr_node == rc.src_mem.unwrap().addr_node && flb.width == width && flb.var_idx == pre_cur_var);
                    assert(e_b.vars =~= spec_bind_ext_vars_env(env, pre_cur_var, vs).vars);
                    assert(e_b == spec_bind_ext_vars_env(env, pre_cur_var, vs));
                    lemma_m3_rep_pub_src_bind_fresh_load_ok(
                        nodes@, num_vars as int, func.regions@, orig_core, orig_ovs,
                        pub_src_ridx, pre_cur_var, flb, env, e_b,
                    );
                    e_b
                }
            };
            assert(spec_fresh_load_env_ok(nodes@, step_regions, step_ovs_orig, rep_bound_load, e_body));
            assert(spec_regions_env_valid(nodes@, func.regions@, rdata_base, rdata@, e_body));
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e_body));
            assert(spec_eval_node(nodes@, rc.rcx_hint.node as nat, e_body) != 0u64) by {
                if let Some(_flb) = rep_bound_load {
                    lemma_eval_node_var_bound(nodes@, num_vars as int, rc.rcx_hint.node as nat, pre_cur_var as nat, e_body, env);
                }
            };
            assert(spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_body));
            let rel_pre = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body);
            let rel_w_pre = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, e_body, rel_pre);
            assert(rel_pre == rel_pre_0 && rel_w_pre == rel_w_0);
            let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
            assert(rel_w_step == rel_w_step0);

            let rdi_ea = spec_eval_node(nodes@, dst_mc.addr_node as nat, e_body);
            let rsi_ea = spec_eval_node(nodes@, rc.src_mem.unwrap().addr_node as nat, e_body);
            let _ = spec_instantiate_word(nodes@, aw_rdi, e_body);
            if rdi_hint.node != dst_mc.addr_node {
                assert(spec_eval_constraint(nodes@, rc.body_steps@[dst_mc.addr_eq_step.unwrap() as int].out, e_body));
            }
            let _ = spec_instantiate_word(nodes@, aw_rcx, e_body);
            let rcx_v = spec_eval_node(nodes@, rc.rcx_hint.node as nat, e_body);
            lemma_m3_rep_nonzero_step_meta(inst, inst_len, true, width, rel_w_pre, rel_w_step, rcx_v, rdi_ea);
            assert(spec_read_mem_rel(rel_w_pre, rsi_ea, width).is_some());
            let sw_exact = spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap();
            assert(spec_write_mem_rel(rel_pre, rdi_ea, width, sw_exact).is_some());
            let m_ex = spec_write_mem_rel(rel_pre, rdi_ea, width, sw_exact).unwrap();
            let e_post_m1 = spec_sync_rw_pub_mem(e_body, m_ex);
            let e_post_m3 = spec_sync_rw_pub_mem(e_body, rel_w_step.mem);
            assert(e_post_m1.vars == e_post_m3.vars && e_post_m1.pub_mem == e_post_m3.pub_mem);
            let rel_body_m1 = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, post_ovs, e_post_m1);
            let rel_body_m3 = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, post_ovs, e_post_m3);
            let rel_w_body_m3 = spec_with_pub_ranges(nodes@, func.regions@, post_prs, e_post_m3, rel_body_m3);
            lemma_sync_rw_pub_mem_eq_rel_two_mems(
                nodes@, func.regions@, core.regs@, core.flags, core.rip, post_ovs,
                e_body, m_ex, rel_w_step,
            );
            assert(rel_body_m3 == rel_body_m1);
            lemma_regions_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, nodes@,
                func.regions@, rdata_base, rdata@, e_post_m3, e_post_m1,
            );

            lemma_step_ext_single_refinement(inst, inst_len, ext, rel_w_pre, rel_w_step, param_env1, s1_pre);
            lemma_step_ext_single_refinement(inst, inst_len, ext, rel_w_pre, rel_w_step, param_env2, s2_pre);
            assert(rel_matches(rel_w_step, param_env1, s1_post));
            assert(rel_matches(rel_w_step, param_env2, s2_post));
            lemma_rel_subsumes_matches(rel_body_m3, rel_w_step, param_env1, s1_post);
            lemma_rel_subsumes_matches(rel_body_m3, rel_w_step, param_env2, s2_post);
            assert forall|a: u64|
                spec_addr_in_pub_ranges(nodes@, func.regions@, post_prs, e_body, a)
            implies (
                spec_addr_in_pub_ranges(nodes@, func.regions@, orig_prs, e_body, a)
                || ((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
            ) by {
                if term_pub_range_write.is_none() {
                    assert(post_prs == orig_prs);
                }
            };
            lemma_m3_rep_nonzero_pub_write_post_mem_matches(
                nodes@, func.regions@, rdata_base, rdata@,
                orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, orig_prs, post_prs,
                inst, inst_len, width, rdi_ea, ext, e_body, e_post_m3,
                rel_pre, rel_w_pre, rel_w_step, rel_body_m3, rel_w_body_m3,
                true, param_env1, param_env2, s1_pre, s2_pre, s1_post, s2_post,
            );
            lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), e_post_m3, e_body);
            lemma_constraints_and_steps_same_sym(nodes@, Seq::empty(), rc.body_steps@, e_post_m3, e_post_m1);
            assert(empty_hyps@ =~= Seq::empty());
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, e_post_m3));
            let env_s = spec_sync_rw_pub_mem(e_post_m3, rel_body_m3.mem);
            let nb = le.target_block as int;
            let dst = func.blocks@[nb];
            let m3_dst = m3_func.blocks@[nb];
            let nenv = spec_canonical_block_env(*func, dst, spec_subst_env(nodes@, le.var_subst@, env_s));
            lemma_rel_subsumes_matches(
                spec_eff_m3_block_entry_rel(*func, dst, Some(*m3_func), nb, nenv),
                rel_w_body_m3, param_env1, s1_post,
            );
            lemma_rel_subsumes_matches(
                spec_eff_m3_block_entry_rel(*func, dst, Some(*m3_func), nb, nenv),
                rel_w_body_m3, param_env2, s2_post,
            );
            assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, e_body, s1_pre)) by {
                if rep_bound_load.is_some() {
                    lemma_region_invs_prefix_env_invariant(
                        entry_fn, func.num_func_vars as nat, nodes@, nodes@,
                        func.regions@, func.region_invs@, func.precond_steps@,
                        rdata_base, rdata@, env, e_body, s1_pre,
                    );
                }
            };
            assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, e_body, s2_pre)) by {
                if rep_bound_load.is_some() {
                    lemma_region_invs_prefix_env_invariant(
                        entry_fn, func.num_func_vars as nat, nodes@, nodes@,
                        func.regions@, func.region_invs@, func.precond_steps@,
                        rdata_base, rdata@, env, e_body, s2_pre,
                    );
                }
            };
            assert(forall|k: int| 0 <= k < width.spec_bytes() ==>
                #[trigger] rel_w_step.mem_readable[((rdi_ea + k) as u64)]
            ) by {
                assert(spec_mem_access_valid(nodes@, func.regions@, width, *dst_mc, e_body));
                assert forall|k: int| 0 <= k < width.spec_bytes() implies
                    #[trigger] rel_w_pre.mem_readable[((rdi_ea + k) as u64)]
                by {
                    let ak = (rdi_ea + k) as u64;
                    lemma_all_u64_contains(ak);
                    let r_d = dst_mc.region_idx as int;
                    assert(0 <= r_d < func.regions@.len());
                    assert(spec_region_contains(
                        spec_region_base(nodes@, func.regions@[r_d], e_body),
                        spec_region_len(nodes@, func.regions@[r_d], e_body),
                        ak,
                    ));
                    assert(spec_region_addr_readable(nodes@, func.regions@, e_body, ak));
                };
            };
            reveal(spec_mem_frame_inv_trigger);
            assert(spec_mem_frame_inv_trigger(s1_pre, s1_post, param_env1));
            assert(spec_mem_frame_inv_trigger(s2_pre, s2_post, param_env2));
            assert forall|k: int| 0 <= k < width.spec_bytes() implies (
                #[trigger] sec_byte_matches(m_ex[((rdi_ea + k) as u64)], param_env1, s1_post.mem[((rdi_ea + k) as u64)])
                && sec_byte_matches(m_ex[((rdi_ea + k) as u64)], param_env2, s2_post.mem[((rdi_ea + k) as u64)])
            ) by {
                let ak = (rdi_ea + k) as u64;
                lemma_all_u64_contains(ak);
                assert(m_ex[ak] == rel_w_step.mem[ak]);
                assert(rel_w_step.mem_readable[ak]);
            };
            assert(rdi_ea == ((rdi_ea + 0) as u64));
            assert(spec_written_bytes_match(m_ex, param_env1, s1_post.mem, rdi_ea, width));
            assert(spec_written_bytes_match(m_ex, param_env2, s2_post.mem, rdi_ea, width));
            assert(spec_mem_write_frame_preserves_invs(
                nodes@, func.regions@, func.region_invs@, e_body, e_post_m1, rdi_ea, width, m_ex,
            ));
            assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, e_post_m1, s1_post));
            assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, e_post_m1, s2_post));
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, dst.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, e_post_m1, nenv, s1_post,
            );
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, dst.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, e_post_m1, nenv, s2_post,
            );
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_rep_obs_ct);
            lemma_m3_rep_nonzero_untouched_preserved(
                *func, Some(*m3_func), *block, rdata_base, rdata@,
                inst, inst_len, width, ext, spec_step_obs_ct(inst, inst_len, rel_w_pre), *dst_mc,
                cur_untouched, nb, env, e_body, nenv, rdi_ea, s1_pre, s2_pre, s1_post, s2_post,
            );
            assert(rel_matches(
                spec_m3_block_entry_rel(*func, func.blocks@[nb], m3_func.blocks@[nb], nenv),
                param_env1, s1_post,
            ));
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
proof fn lemma_std_rep_all_pub_dst_public(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    region_invs: Seq<RegionValInv>,
    rdata_base: u64,
    rdata: Seq<u8>,
    inst: X86Inst,
    inst_len: u64,
    is_movs: bool,
    width: Width,
    orig_regs: Seq<AbsByte>,
    orig_ovs: Seq<TrackedMemByte>,
    rc: RepCert<'_>,
    rdi_ea: u64,
    e_body: PubEnv,
    rel_pre: SpecRelState,
    rel_stepped: SpecRelState,
    aw_rax: AbsWord,
    aw_rsi_rep: AbsWord,
    rep_bound_load: Option<FreshLoadBind>,
    all_pub_rep: bool,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_overrides_wf(orig_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_default_compat(regions, orig_ovs),
        (is_movs && inst == (X86Inst::RepMovs { width })) || (!is_movs && inst == (X86Inst::RepStos { width })),
        all_pub_rep,
        !is_movs ==> (
            aw_rax == spec_read_reg_abs(orig_regs, 0u8, width, true)
            && spec_abs_word_is_pub(aw_rax, width)
        ),
        is_movs ==> (
            rc.rsi_hint.is_some()
            && rc.src_mem.is_some()
            && (rc.src_mem.unwrap().region_idx as int) < regions.len()
            && (rc.rsi_hint.unwrap().node as nat) < nodes.len()
            && (rc.src_mem.unwrap().addr_node as nat) < nodes.len()
            && spec_steps_hold_prefix(nodes, rc.body_steps@, rc.body_steps@.len() as int, e_body)
            && (
                match rep_bound_load {
                    Some(flb) =>
                        flb.addr_node == rc.src_mem.unwrap().addr_node
                        && flb.width == width
                        && spec_bound_load_valid(nodes, regions, rdata_base, rdata, rc.body_steps@, orig_ovs, region_invs, flb),
                    None => false,
                }
                || match regions[rc.src_mem.unwrap().region_idx as int].kind {
                    RegionKind::ImageRdata | RegionKind::PublicRo => true,
                    _ => false,
                }
            )
            && aw_rsi_rep == spec_read_reg_abs(orig_regs, 6u8, Width::W64, true)
            && spec_word_to_public(spec_instantiate_word(nodes, aw_rsi_rep, e_body), Width::W64)
                == Some(spec_eval_node(nodes, rc.rsi_hint.unwrap().node as nat, e_body))
            && (rc.rsi_hint.unwrap().node != rc.src_mem.unwrap().addr_node ==> (
                spec_steps_hold_prefix(nodes, rc.body_steps@, rc.body_steps@.len() as int, e_body)
                && rc.src_mem.unwrap().addr_eq_step.is_some()
                && (rc.src_mem.unwrap().addr_eq_step.unwrap() as int) < rc.body_steps@.len()
                && (rc.body_steps@[rc.src_mem.unwrap().addr_eq_step.unwrap() as int].out
                        == (Constraint::Eq { a: rc.rsi_hint.unwrap().node, b: rc.src_mem.unwrap().addr_node })
                    || rc.body_steps@[rc.src_mem.unwrap().addr_eq_step.unwrap() as int].out
                        == (Constraint::Eq { a: rc.src_mem.unwrap().addr_node, b: rc.rsi_hint.unwrap().node }))
            ))
            && spec_mem_access_valid(nodes, regions, width, rc.src_mem.unwrap(), e_body)
        ),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, e_body),
        spec_eval_node(nodes, rc.rcx_hint.node as nat, e_body) != 0u64,
        spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 1u8, Width::W64, true), Width::W64)
            == Some(spec_eval_node(nodes, rc.rcx_hint.node as nat, e_body)),
        spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 7u8, Width::W64, true), Width::W64) == Some(rdi_ea),
        rel_pre.regs == spec_instantiate_regs(nodes, orig_regs, e_body),
        rel_pre.mem == Map::new(spec_all_u64_set(), |a: u64| spec_scan_region_byte(nodes, regions, orig_ovs, e_body, a, 0)),
        rel_pre.mem_readable == Map::new(spec_all_u64_set(), |a: u64| spec_region_addr_readable(nodes, regions, e_body, a)),
        spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_stepped),
    ensures
        forall|k: int| 0 <= k < width.spec_bytes() ==>
            match #[trigger] rel_stepped.mem[((rdi_ea + k) as u64)] {
                SecByte::Public(_) => true,
                _ => false,
            },
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_rep_ct);
    reveal(spec_write_mem_rel);
    reveal(spec_read_mem_rel);
    reveal(spec_word_to_public);
    reveal(spec_read_reg_rel);
    if !is_movs {
        let sw_rax = spec_instantiate_word(nodes, aw_rax, e_body);
        assert(spec_read_reg_rel(rel_pre.regs, 0u8, width, true) == sw_rax);
        assert forall|k: int| 0 <= k < width.spec_bytes() implies
            match #[trigger] rel_stepped.mem[((rdi_ea + k) as u64)] {
                SecByte::Public(_) => true,
                _ => false,
            }
        by {
            assert(spec_abs_byte_is_pub(aw_rax.bytes[k]));
        };
    } else {
        let h_rsi = rc.rsi_hint.unwrap();
        let mc_src = rc.src_mem.unwrap();
        let rsi_ea = spec_eval_node(nodes, mc_src.addr_node as nat, e_body);
        let _ = spec_instantiate_word(nodes, aw_rsi_rep, e_body);
        if h_rsi.node != mc_src.addr_node {
            assert(spec_eval_constraint(nodes, rc.body_steps@[mc_src.addr_eq_step.unwrap() as int].out, e_body));
        }
        assert(spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 6u8, Width::W64, true), Width::W64) == Some(rsi_ea));
        assert(spec_mem_access_valid(nodes, regions, width, mc_src, e_body));
        assert forall|k: int| 0 <= k < width.spec_bytes() implies #[trigger] rel_pre.mem_readable[((rsi_ea + k) as u64)] by {
            let ak = (rsi_ea + k) as u64;
            lemma_all_u64_contains(ak);
            let rs = mc_src.region_idx as int;
            assert(spec_region_contains(spec_region_base(nodes, regions[rs], e_body), spec_region_len(nodes, regions[rs], e_body), ak));
        };
        lemma_trigger_mem_readable_8(rel_pre.mem_readable, rsi_ea, width);
        assert(spec_read_mem_rel(rel_pre, rsi_ea, width).is_some());
        let sw_src = spec_read_mem_rel(rel_pre, rsi_ea, width).unwrap();
        let src_is_ro_pub = match regions[mc_src.region_idx as int].kind {
            RegionKind::ImageRdata | RegionKind::PublicRo => true,
            _ => false,
        };
        if !src_is_ro_pub {
            let flb = rep_bound_load.unwrap();
            let _ = spec_eval_node(nodes, flb.addr_node as nat, e_body);
        }
        assert forall|k: int| 0 <= k < width.spec_bytes() implies
            match #[trigger] rel_stepped.mem[((rdi_ea + k) as u64)] {
                SecByte::Public(_) => true,
                _ => false,
            }
        by {
            let ak = (rsi_ea + k) as u64;
            lemma_all_u64_contains(ak);
            if src_is_ro_pub {
                lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, orig_ovs, e_body, mc_src.region_idx as int, ak, 0);
            }
            assert(rel_pre.mem[ak] == sw_src.bytes[k]);
        };
    }
}

/// Standard non-zero arm helper for `check_m3_term_rep` (without `term_pub_range_load`),
/// supporting all-public `PubMemRange` writes (`DF == 0`) or preserving ranges outside `[RDI, RDI+w)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
pub(crate) fn check_m3_term_rep_nonzero_std_exec(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    is_movs: bool,
    width: Width,
    df_b: bool,
    term_pub_range_write: Option<PubRangeWriteCert>,
    rc: &RepCert<'_>,
    edge2_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_block_header_wf(*func, *block),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        block.num_vars < 65535,
        block.nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        old(core).flags.df == AbsFlag::Const(df_b),
        (is_movs && inst == (X86Inst::RepMovs { width })) || (!is_movs && inst == (X86Inst::RepStos { width })),
        (rc.zero_node as nat) < block.nodes@.len(),
        block.nodes@[rc.zero_node as int] == SymNode::Const(0),
        (rc.rcx_hint.node as nat) < block.nodes@.len(),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), func.regions@, block.nodes@.len() as int),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                    spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_step_inst_ct(
                        inst, inst_len,
                        spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        ),
                    ).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                #![trigger
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env1, s1_post),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env2, s2_post)
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(*func, *block, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                    && ({
                        let rel_base = spec_instantiate_rel(
                            block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_pre = spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        );
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                    })
                ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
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
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post))
        ),
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let Some(ref le) = rc.loop_edge else { return false; };
    let Some(rdi_hint) = rc.rdi_hint else { return false; };
    let Some(ref dst_mc) = rc.dst_mem else { return false; };

    if !check_no_param_ov_on_pub_range_regions_exec(overrides, *ov_len, pub_ranges, *pr_len) {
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

    let aw_rcx = read_reg_abs_exec(&core.regs, 1, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rcx, Width::W64, rc.rcx_hint) {
        return false;
    }
    let aw_rdi = read_reg_abs_exec(&core.regs, 7, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, rc.body_steps, aw_rdi, Width::W64, rdi_hint) {
        return false;
    }
    if (dst_mc.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(rc.body_steps, dst_mc.addr_eq_step, rdi_hint.node, dst_mc.addr_node)
    {
        return false;
    }
    if (dst_mc.region_idx as usize) >= func.regions.len() {
        return false;
    }
    proof {
        assert(spec_block_header_wf(*func, *block));
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.entry_node_len as int);
        lemma_regions_wf_monotone(func.regions@, block.entry_node_len as int, nodes@.len() as int);
    }
    if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps, width, dst_mc) {
        return false;
    }

    if term_pub_range_write.is_some() && df_b {
        return false;
    }
    if term_pub_range_write.is_some() && !check_region_has_no_param_ov_exec(overrides, *ov_len, dst_mc.region_idx) {
        return false;
    }

    let ghost orig_core = *core;
    let pre_regs = core.regs;
    let ghost orig_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost orig_prs = pub_ranges@.subrange(0, *pr_len as int);
    let ghost pre_cur_var = *cur_var;
    let pre_cur_var_exec = *cur_var;
    let ghost orig_no_param_dst = term_pub_range_write.is_some();
    proof {
        assert forall|oi: int, pi: int|
            0 <= oi < orig_ovs.len() && 0 <= pi < orig_prs.len()
                && (#[trigger] orig_ovs[oi]).region_idx == (#[trigger] orig_prs[pi]).region_idx
            implies (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true })
        by {
            assert(orig_ovs[oi] == overrides@[oi]);
            assert(orig_prs[pi] == pub_ranges@[pi]);
        };
        if orig_no_param_dst {
            assert forall|oi: int|
                0 <= oi < orig_ovs.len() && (#[trigger] orig_ovs[oi]).region_idx == dst_mc.region_idx
                implies (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true })
            by {
                assert(orig_ovs[oi] == overrides@[oi]);
            };
        }
    }

    let (step_ok, rep_bound_load) = step_rep_body_exec(
        func, block, rdata_base, rdata, var_bounds, cur_var, core, overrides, ov_len,
        inst, inst_len, is_movs, width, df_b, rc,
    );
    if !step_ok {
        return false;
    }
    let mut all_pub_rep = false;
    let mut aw_rax_saved = word_secret_abs();
    let mut aw_rsi_saved = word_secret_abs();
    if !is_movs {
        let aw_rax = read_reg_abs_exec(&pre_regs, 0, width, true, Ghost(nodes@.len() as int));
        aw_rax_saved = aw_rax;
        all_pub_rep = check_abs_word_is_pub(aw_rax, width);
    } else if let Some(ref mc_src) = rc.src_mem {
        if (mc_src.region_idx as usize) < func.regions.len() {
            let flb_matches_src = match rep_bound_load {
                Some(flb) => flb.addr_node == mc_src.addr_node && match (flb.width, width) {
                    (Width::W8, Width::W8)
                    | (Width::W16, Width::W16)
                    | (Width::W32, Width::W32)
                    | (Width::W64, Width::W64) => true,
                    _ => false,
                },
                None => false,
            };
            all_pub_rep = flb_matches_src
                || matches!(func.regions[mc_src.region_idx as usize].kind, RegionKind::ImageRdata | RegionKind::PublicRo);
            if all_pub_rep {
                let Some(h_rsi) = rc.rsi_hint else { return false; };
                let aw_rsi_check = read_reg_abs_exec(&pre_regs, 6, Width::W64, true, Ghost(nodes@.len() as int));
                if !check_word_pub_masked(nodes, num_vars, rc.body_steps, aw_rsi_check, Width::W64, h_rsi)
                    || (mc_src.addr_node as usize) >= nodes.len()
                    || !check_step_proves_eq(rc.body_steps, mc_src.addr_eq_step, h_rsi.node, mc_src.addr_node)
                    || !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps, width, mc_src)
                {
                    return false;
                }
                aw_rsi_saved = aw_rsi_check;
            }
        }
    }

    if all_pub_rep {
        if let Some(ref prw) = term_pub_range_write {
            if !apply_pub_range_write_exec(
                nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps,
                var_bounds, pre_cur_var_exec, pub_ranges, pr_len, width, dst_mc, prw,
            ) {
                return false;
            }
        }
    } else {
        if term_pub_range_write.is_some() {
            return false;
        }
        let empty_surv: &[PubRangeSurviveCert] = &[];
        if !filter_pub_ranges_after_secret_store_exec(
            nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps,
            pub_ranges, pr_len, width, dst_mc, empty_surv,
        ) {
            return false;
        }
    }
    let empty_hyps: &[Constraint] = &[];
    if !check_m3_edge_cert(
        func, m3_func, rdata_base, rdata, nodes, num_vars, rc.body_steps,
        None, empty_hyps, core, overrides, *ov_len, pub_ranges, *pr_len, le, edge2_ranges, &[],
    ) {
        return false;
    }
    if !check_mask_subset_exec(
        m3_block_or_empty(m3_func, le.target_block as usize).entry_untouched_regions,
        clear_region_bit_exec(cur_untouched, dst_mc.region_idx as usize),
    ) {
        return false;
    }

    proof {
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let post_ovs = overrides@.subrange(0, *ov_len as int);
        let post_prs = pub_ranges@.subrange(0, *pr_len as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, nodes@,
        );
        if orig_no_param_dst {
            assert forall|oi: int, pi: int|
                0 <= oi < orig_ovs.len() && 0 <= pi < post_prs.len()
                    && (#[trigger] orig_ovs[oi]).region_idx == (#[trigger] post_prs[pi]).region_idx
                implies (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true })
            by {
                assert(pub_ranges@[pi] == post_prs[pi]);
                if spec_pub_range_in_seq(pub_ranges@[pi], orig_prs) {
                    let k = choose|k: int| 0 <= k < orig_prs.len() && #[trigger] orig_prs[k] == post_prs[pi];
                    assert(orig_ovs[oi].region_idx == orig_prs[k].region_idx);
                } else {
                    assert(post_prs[pi].region_idx == dst_mc.region_idx);
                }
            };
        }

        assert forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, orig_prs, env,
                spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env),
            )]
            env.vars.len() == (block.num_vars as nat)
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
                spec_step_inst_ct(
                    inst, inst_len,
                    spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_base),
                ).is_some()
            })
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
            assert(rel_base.regs.len() == 128);
            assert(spec_step_inst_ct(inst, inst_len, rel_base).is_some());
            lemma_m3_rep_nonzero_step_is_some(
                nodes@, func.regions@, orig_prs, inst, inst_len, is_movs, width, env, rel_base,
            );
        };

        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_post: SpecConcreteState, s2_post: SpecConcreteState|
            #![trigger
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env))).unwrap(), param_env1, s1_post),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env))).unwrap(), param_env2, s2_post)
            ]
            env.vars.len() == (block.num_vars as nat)
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                && ({
                    let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
                    let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_base);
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
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            let rel_pre_0 = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
            let rel_w_0 = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_pre_0);
            let rel_w_step0 = spec_step_inst_ct(inst, inst_len, rel_w_0).unwrap();

            let e_body = match rep_bound_load {
                    None => env,
                    Some(flb) => {
                        lemma_with_pub_ranges_subsumes_base(nodes@, func.regions@, orig_prs, env, rel_pre_0);
                        lemma_rel_subsumes_matches(rel_pre_0, rel_w_0, param_env1, s1_pre);
                        lemma_rel_subsumes_matches(rel_pre_0, rel_w_0, param_env2, s2_pre);
                        assert(spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, env));
                        lemma_bind_fresh_load_preserves_block_env(
                            *func, *block, rdata_base, rdata@, rc.body_steps@, orig_core, orig_ovs,
                            pre_cur_var, *cur_var, flb, env, param_env1, s1_pre,
                        );
                        lemma_bind_fresh_load_preserves_block_env(
                            *func, *block, rdata_base, rdata@, rc.body_steps@, orig_core, orig_ovs,
                            pre_cur_var, *cur_var, flb, env, param_env2, s2_pre,
                        );
                        lemma_m3_instantiate_rel_var_bound_eq(
                            nodes@, num_vars as int, func.regions@, orig_prs, orig_core, orig_ovs,
                            pre_cur_var, env, spec_bind_fresh_load_env(nodes@, func.regions@, orig_ovs, flb, env),
                        );
                        spec_bind_fresh_load_env(nodes@, func.regions@, orig_ovs, flb, env)
                    }
                };
                assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, e_body));
                assert(spec_eval_node(nodes@, rc.rcx_hint.node as nat, e_body) != 0u64) by {
                    if let Some(_flb) = rep_bound_load {
                        lemma_eval_node_var_bound(nodes@, num_vars as int, rc.rcx_hint.node as nat, pre_cur_var as nat, e_body, env);
                    }
                };
                assert(spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, e_body));

                let rel_pre = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, e_body);
                let rel_w_pre = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, e_body, rel_pre);
                assert(rel_pre == rel_pre_0 && rel_w_pre == rel_w_0);
                let rel_stepped = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
                assert(rel_w_step == rel_w_step0);

                assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, e_body, s1_pre));
                assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, e_body, s2_pre));

                let e_post_m1 = spec_sync_rw_pub_mem(e_body, rel_stepped.mem);
                let e_post_m3 = spec_sync_rw_pub_mem(e_body, rel_stepped.mem);
                let rel_body_m1 = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, post_ovs, e_post_m1);
                let rel_body_m3 = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, post_ovs, e_post_m3);
                let rel_w_body_m3 = spec_with_pub_ranges(nodes@, func.regions@, post_prs, e_post_m3, rel_body_m3);
                assert(rel_subsumes(rel_body_m1, rel_stepped));
                assert(e_post_m1 == e_post_m3);
                assert(rel_body_m3 == rel_body_m1);

                lemma_with_pub_ranges_subsumes_base(nodes@, func.regions@, orig_prs, e_body, rel_pre);
                lemma_rel_subsumes_matches(rel_pre, rel_w_pre, param_env1, s1_pre);
                lemma_rel_subsumes_matches(rel_pre, rel_w_pre, param_env2, s2_pre);
                let rdi_ea = spec_eval_node(nodes@, dst_mc.addr_node as nat, e_body);
                let _ = spec_instantiate_word(nodes@, aw_rdi, e_body);
                if rdi_hint.node != dst_mc.addr_node {
                    assert(spec_eval_constraint(nodes@, rc.body_steps@[dst_mc.addr_eq_step.unwrap() as int].out, e_body));
                }
                assert(spec_eval_node(nodes@, rdi_hint.node as nat, e_body) == rdi_ea);
                assert(spec_read_reg_rel(rel_pre.regs, 7u8, Width::W64, true) == spec_instantiate_word(nodes@, aw_rdi, e_body));
                assert(spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 7u8, Width::W64, true), Width::W64) == Some(rdi_ea));
                assert(spec_word_to_public(spec_read_reg_rel(rel_w_pre.regs, 7u8, Width::W64, true), Width::W64) == Some(rdi_ea));
                let rcx_v = spec_eval_node(nodes@, rc.rcx_hint.node as nat, e_body);
                let _ = spec_instantiate_word(nodes@, aw_rcx, e_body);
                assert(spec_read_reg_rel(rel_pre.regs, 1u8, Width::W64, true) == spec_instantiate_word(nodes@, aw_rcx, e_body));
                assert(spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 1u8, Width::W64, true), Width::W64) == Some(rcx_v));
                lemma_step_ext_single_refinement(inst, inst_len, ext, rel_pre, rel_stepped, param_env1, s1_pre);
                lemma_step_ext_single_refinement(inst, inst_len, ext, rel_pre, rel_stepped, param_env2, s2_pre);
                assert(eval_inst_ext_spec(inst, inst_len, ext, s1_pre) == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre))));
                assert(eval_inst_ext_spec(inst, inst_len, ext, s2_pre) == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre))));
                assert(rel_matches(rel_stepped, param_env1, s1_post));
                assert(rel_matches(rel_stepped, param_env2, s2_post));
                lemma_rel_subsumes_matches(rel_body_m1, rel_stepped, param_env1, s1_post);
                lemma_rel_subsumes_matches(rel_body_m1, rel_stepped, param_env2, s2_post);
                lemma_m3_rep_nonzero_step_meta(inst, inst_len, is_movs, width, rel_pre, rel_stepped, rcx_v, rdi_ea);
                assert(rel_w_pre.mem_readable == rel_stepped.mem_readable);

                if all_pub_rep {
                    if is_movs {
                        let _ = spec_instantiate_word(nodes@, aw_rsi_saved, e_body);
                    }
                    lemma_std_rep_all_pub_dst_public(
                        nodes@, func.regions@, func.region_invs@, rdata_base, rdata@,
                        inst, inst_len, is_movs, width, orig_core.regs@, orig_ovs, *rc,
                        rdi_ea, e_body, rel_pre, rel_stepped, aw_rax_saved, aw_rsi_saved,
                        rep_bound_load, all_pub_rep,
                    );
                    assert forall|a: u64|
                        spec_addr_in_pub_ranges(nodes@, func.regions@, post_prs, e_body, a)
                    implies (
                        spec_addr_in_pub_ranges(nodes@, func.regions@, orig_prs, e_body, a)
                        || ((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
                    ) by {
                        if term_pub_range_write.is_none() {
                            assert(post_prs == orig_prs);
                        }
                    };
                    lemma_regions_prefix_env_invariant(
                        entry_fn, func.num_func_vars as nat, nodes@, nodes@,
                        func.regions@, rdata_base, rdata@, e_post_m3, e_post_m1,
                    );
                    lemma_m3_rep_nonzero_pub_write_post_mem_matches(
                        nodes@, func.regions@, rdata_base, rdata@,
                        orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, orig_prs, post_prs,
                        inst, inst_len, width, rdi_ea, ext, e_body, e_post_m3,
                        rel_pre, rel_w_pre, rel_stepped, rel_body_m3, rel_w_body_m3,
                        false, param_env1, param_env2, s1_pre, s2_pre, s1_post, s2_post,
                    );
                } else {
                    assert forall|k: int| 0 <= k < width.spec_bytes() implies
                        !#[trigger] spec_addr_in_pub_ranges(nodes@, func.regions@, post_prs, e_body, ((rdi_ea + k) as u64))
                    by {
                        let _ak = ((spec_eval_node(nodes@, dst_mc.addr_node as nat, e_body) + k) as u64);
                    };
                    lemma_m3_rep_nonzero_post_mem_matches(
                        nodes@, func.regions@, rdata_base, rdata@,
                        orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, orig_prs, post_prs,
                        inst, inst_len, width, rdi_ea, ext, e_body, e_post_m3,
                        rel_pre, rel_w_pre, rel_stepped, rel_body_m3, rel_w_body_m3,
                        param_env1, param_env2, s1_pre, s2_pre, s1_post, s2_post,
                    );
                }
                assert(rel_matches(rel_w_body_m3, param_env1, s1_post));
                assert(rel_matches(rel_w_body_m3, param_env2, s2_post));

                lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), e_post_m3, e_body);
                lemma_constraints_and_steps_same_sym(nodes@, Seq::empty(), rc.body_steps@, e_post_m3, e_post_m1);
                lemma_regions_prefix_env_invariant(
                    entry_fn, func.num_func_vars as nat, nodes@, nodes@,
                    func.regions@, rdata_base, rdata@, e_post_m3, e_post_m1,
                );
                assert(empty_hyps@ =~= Seq::empty());
                assert(spec_all_constraints_hold(nodes@, empty_hyps@, e_post_m3));
                let env_s = spec_sync_rw_pub_mem(e_post_m3, rel_body_m3.mem);
                let nb = le.target_block as int;
                let dst = func.blocks@[nb];
                                let nenv = spec_canonical_block_env(*func, dst, spec_subst_env(nodes@, le.var_subst@, env_s));
                lemma_rel_subsumes_matches(
                    spec_eff_m3_block_entry_rel(*func, dst, spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                    rel_w_body_m3, param_env1, s1_post,
                );
                lemma_rel_subsumes_matches(
                    spec_eff_m3_block_entry_rel(*func, dst, spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                    rel_w_body_m3, param_env2, s2_post,
                );
                assert(spec_rel_step_preserves_invs(
                    nodes@, func.regions@, func.region_invs@, e_body, e_post_m1, rel_pre, rel_stepped, inst, inst_len,
                ));
                assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, e_post_m1, s1_post));
                assert(spec_region_invs_hold(nodes@, func.regions@, func.region_invs@, e_post_m1, s2_post));
                assert(spec_block_header_wf(*func, dst));
                assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, nenv, e_post_m1));
                assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, nenv, env));
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, dst.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, e_post_m1, nenv, s1_post,
            );
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, dst.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, e_post_m1, nenv, s2_post,
            );
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_rep_obs_ct);
            lemma_m3_rep_nonzero_untouched_preserved(
                *func, spec_m3_func_opt_of_ref(m3_func), *block, rdata_base, rdata@,
                inst, inst_len, width, ext, spec_step_obs_ct(inst, inst_len, rel_pre), *dst_mc,
                cur_untouched, nb, env, e_body, nenv, rdi_ea, s1_pre, s2_pre, s1_post, s2_post,
            );
            assert(rel_matches(
                spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                param_env1, s1_post,
            ));
        };
    }
    true
}

/// New helper spec for Rule B5 strided copy: offset `x` in `[win_lo, win_hi)` within a
/// `StridedSecretRanges` slot is covered if either `x` lies in a secret range (`spec_in_secret_ranges`)
/// or the corresponding source offset `src_win_lo + (x - win_lo)` lies inside a live constant
/// `PubMemRange` on `src_ridx`.
pub open spec fn spec_strided_copy_off_covered(
    nodes: Seq<SymNode>,
    prs: Seq<PubMemRange>,
    src_ridx: u8,
    win_lo: int,
    src_win_lo: int,
    num_ranges: u8,
    ranges: SecRangeTable,
    x: int,
) -> bool {
    spec_in_secret_ranges(num_ranges, ranges, x)
        || exists|pi: int| 0 <= pi < prs.len() && ({
            let pr = #[trigger] prs[pi];
            pr.region_idx == src_ridx
                && match (nodes[pr.off_node as int], nodes[pr.len_node as int]) {
                    (SymNode::Const(po), SymNode::Const(pl)) =>
                        (po as int) <= src_win_lo + (x - win_lo)
                            && src_win_lo + (x - win_lo) < (po as int) + (pl as int),
                    _ => false,
                }
        })
}

fn strided_copy_sec_range_at(ranges: SecRangeTable, idx: u8) -> (r: SecRange)
    ensures
        idx == 0 ==> r == ranges.r0,
        idx == 1 ==> r == ranges.r1,
        idx == 2 ==> r == ranges.r2,
        idx == 3 ==> r == ranges.r3,
        idx == 4 ==> r == ranges.r4,
        idx == 5 ==> r == ranges.r5,
        idx == 6 ==> r == ranges.r6,
        idx >= 7 ==> r == ranges.r7,
{
    match idx {
        0 => ranges.r0,
        1 => ranges.r1,
        2 => ranges.r2,
        3 => ranges.r3,
        4 => ranges.r4,
        5 => ranges.r5,
        6 => ranges.r6,
        _ => ranges.r7,
    }
}

proof fn lemma_strided_copy_sec_range_covers(
    num_ranges: u8,
    ranges: SecRangeTable,
    si: u8,
    r: SecRange,
    cur: u32,
    next_end: u32,
    x: int,
)
    requires
        si < num_ranges,
        r == (if si == 0 { ranges.r0 } else if si == 1 { ranges.r1 } else if si == 2 { ranges.r2 } else if si == 3 { ranges.r3 } else if si == 4 { ranges.r4 } else if si == 5 { ranges.r5 } else if si == 6 { ranges.r6 } else { ranges.r7 }),
        si < 8,
        r.start <= cur,
        next_end <= r.end,
        (cur as int) <= x && x < (next_end as int),
    ensures
        spec_in_secret_ranges(num_ranges, ranges, x),
{
    reveal(spec_in_secret_ranges);
}

proof fn lemma_strided_copy_pr_covers(
    nodes: Seq<SymNode>,
    prs: Seq<PubMemRange>,
    src_ridx: u8,
    win_lo: u32,
    src_win_lo: u64,
    num_ranges: u8,
    ranges: SecRangeTable,
    pi: int,
    po: u64,
    pl: u64,
    cur: u32,
    next_end: u32,
    x: int,
)
    requires
        0 <= pi < prs.len(),
        prs[pi].region_idx == src_ridx,
        (prs[pi].off_node as int) < nodes.len(),
        (prs[pi].len_node as int) < nodes.len(),
        nodes[prs[pi].off_node as int] == SymNode::Const(po),
        nodes[prs[pi].len_node as int] == SymNode::Const(pl),
        (cur as int) >= (win_lo as int),
        (po as int) <= (src_win_lo as int) + ((cur as int) - (win_lo as int)),
        (src_win_lo as int) + ((next_end as int) - (win_lo as int)) <= (po as int) + (pl as int),
        (cur as int) <= x && x < (next_end as int),
    ensures
        spec_strided_copy_off_covered(nodes, prs, src_ridx, win_lo as int, src_win_lo as int, num_ranges, ranges, x),
{
    let pr = prs[pi];
    assert(pr.region_idx == src_ridx);
}

#[verifier::rlimit(60)]
fn check_strided_copy_coverage_exec(
    nodes: &[SymNode],
    pub_ranges: &[PubMemRange; MAX_PUB_RANGES],
    pr_len: usize,
    src_ridx: u8,
    win_lo: u32,
    win_hi: u32,
    src_win_lo: u64,
    num_ranges: u8,
    ranges: SecRangeTable,
) -> (ok: bool)
    requires
        pr_len <= MAX_PUB_RANGES,
        forall|pi: int| 0 <= pi < (pr_len as int) ==>
            ((#[trigger] pub_ranges@[pi]).off_node as int) < nodes@.len()
                && (pub_ranges@[pi].len_node as int) < nodes@.len(),
        win_lo < win_hi,
        num_ranges <= 8,
        src_win_lo <= u64::MAX - ((win_hi - win_lo) as u64),
    ensures
        ok ==> forall|x: int| (win_lo as int) <= x && x < (win_hi as int) ==>
            spec_strided_copy_off_covered(
                nodes@, pub_ranges@.subrange(0, pr_len as int),
                src_ridx, win_lo as int, src_win_lo as int, num_ranges, ranges, x,
            ),
{
    let ghost prs = pub_ranges@.subrange(0, pr_len as int);
    let mut cur: u32 = win_lo;
    while cur < win_hi
        invariant
            win_lo <= cur <= win_hi,
            pr_len <= MAX_PUB_RANGES,
            prs == pub_ranges@.subrange(0, pr_len as int),
            forall|pi: int| 0 <= pi < (pr_len as int) ==>
                ((#[trigger] pub_ranges@[pi]).off_node as int) < nodes@.len()
                    && (pub_ranges@[pi].len_node as int) < nodes@.len(),
            num_ranges <= 8,
            src_win_lo <= u64::MAX - ((win_hi - win_lo) as u64),
            forall|x: int| (win_lo as int) <= x && x < (cur as int) ==>
                spec_strided_copy_off_covered(
                    nodes@, prs, src_ridx, win_lo as int, src_win_lo as int, num_ranges, ranges, x,
                ),
        decreases win_hi - cur,
    {
        let mut best_next: u32 = cur;
        let mut si: u8 = 0;
        while si < num_ranges
            invariant
                si <= num_ranges <= 8,
                win_lo <= cur <= best_next <= win_hi,
                forall|x: int| (cur as int) <= x && x < (best_next as int) ==>
                    spec_strided_copy_off_covered(
                        nodes@, prs, src_ridx, win_lo as int, src_win_lo as int, num_ranges, ranges, x,
                    ),
            decreases num_ranges - si,
        {
            let r = strided_copy_sec_range_at(ranges, si);
            if r.start <= cur && cur < r.end {
                let cand = if r.end <= win_hi { r.end } else { win_hi };
                if cand > best_next {
                    let ghost prev_best = best_next;
                    best_next = cand;
                    proof {
                        assert forall|x: int| (cur as int) <= x && x < (best_next as int) implies
                            spec_strided_copy_off_covered(
                                nodes@, prs, src_ridx, win_lo as int, src_win_lo as int, num_ranges, ranges, x,
                            )
                        by {
                            if x >= (prev_best as int) {
                                lemma_strided_copy_sec_range_covers(num_ranges, ranges, si, r, cur, best_next, x);
                            }
                        };
                    }
                }
            }
            si += 1;
        }

        let src_cur: u64 = src_win_lo + ((cur - win_lo) as u64);
        let max_step: u64 = (win_hi - cur) as u64;
        let mut pi: usize = 0;
        while pi < pr_len
            invariant
                pi <= pr_len <= MAX_PUB_RANGES,
                prs == pub_ranges@.subrange(0, pr_len as int),
                forall|qi: int| 0 <= qi < (pr_len as int) ==>
                    ((#[trigger] pub_ranges@[qi]).off_node as int) < nodes@.len()
                        && (pub_ranges@[qi].len_node as int) < nodes@.len(),
                win_lo <= cur <= best_next <= win_hi,
                src_win_lo <= u64::MAX - ((win_hi - win_lo) as u64),
                src_cur == src_win_lo + ((cur - win_lo) as u64),
                max_step == (win_hi - cur) as u64,
                forall|x: int| (cur as int) <= x && x < (best_next as int) ==>
                    spec_strided_copy_off_covered(
                        nodes@, prs, src_ridx, win_lo as int, src_win_lo as int, num_ranges, ranges, x,
                    ),
            decreases pr_len - pi,
        {
            let pr = pub_ranges[pi];
            if pr.region_idx == src_ridx {
                if let (SymNode::Const(po), SymNode::Const(pl)) = (
                    nodes[pr.off_node as usize],
                    nodes[pr.len_node as usize],
                ) {
                    if po <= src_cur && (src_cur - po) < pl {
                        let rem_pl: u64 = pl - (src_cur - po);
                        let adv: u64 = if rem_pl <= max_step { rem_pl } else { max_step };
                        let cand: u32 = cur + (adv as u32);
                        if cand > best_next {
                            let ghost prev_best = best_next;
                            best_next = cand;
                            proof {
                                assert forall|x: int| (cur as int) <= x && x < (best_next as int) implies
                                    spec_strided_copy_off_covered(
                                        nodes@, prs, src_ridx, win_lo as int, src_win_lo as int, num_ranges, ranges, x,
                                    )
                                by {
                                    if x >= (prev_best as int) {
                                        assert(prs[pi as int] == pr);
                                        lemma_strided_copy_pr_covers(
                                            nodes@, prs, src_ridx, win_lo, src_win_lo, num_ranges, ranges,
                                            pi as int, po, pl, cur, best_next, x,
                                        );
                                    }
                                };
                            }
                        }
                    }
                }
            }
            pi += 1;
        }

        if best_next <= cur {
            return false;
        }
        cur = best_next;
    }
    true
}

#[verifier::rlimit(40)]
fn drop_pub_ranges_on_region_exec(
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    drop_ridx: u8,
    Ghost(nodes): Ghost<Seq<SymNode>>,
    Ghost(regions): Ghost<Seq<MemRegionSpec>>,
    Ghost(var_bound): Ghost<u16>,
)
    requires
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), regions, nodes.len() as int),
        spec_pub_ranges_var_bounds_ok(nodes, old(pub_ranges)@.subrange(0, *old(pr_len) as int), var_bound),
    ensures
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        *final(pr_len) <= *old(pr_len),
        spec_pub_ranges_wf(final(pub_ranges)@.subrange(0, *final(pr_len) as int), regions, nodes.len() as int),
        spec_pub_ranges_var_bounds_ok(nodes, final(pub_ranges)@.subrange(0, *final(pr_len) as int), var_bound),
        forall|j: int| 0 <= j < (*final(pr_len) as int) ==> (
            spec_pub_range_in_seq(
                #[trigger] final(pub_ranges)@[j],
                old(pub_ranges)@.subrange(0, *old(pr_len) as int),
            )
            && final(pub_ranges)@[j].region_idx != drop_ridx
        ),
{
    let n = *pr_len;
    let ghost orig_sub = old(pub_ranges)@.subrange(0, *old(pr_len) as int);
    let mut dst: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= dst <= i <= n <= MAX_PUB_RANGES,
            n == *old(pr_len),
            pub_ranges@.len() == MAX_PUB_RANGES,
            orig_sub == old(pub_ranges)@.subrange(0, *old(pr_len) as int),
            spec_pub_ranges_wf(orig_sub, regions, nodes.len() as int),
            spec_pub_ranges_var_bounds_ok(nodes, orig_sub, var_bound),
            forall|k: int| i <= k < n ==> #[trigger] pub_ranges@[k] == orig_sub[k],
            forall|j: int| 0 <= j < (dst as int) ==> (
                spec_pub_range_in_seq(#[trigger] pub_ranges@[j], orig_sub)
                && pub_ranges@[j].region_idx != drop_ridx
                && spec_pub_range_wf(pub_ranges@[j], regions, nodes.len() as int)
                && spec_node_var_bound(nodes, pub_ranges@[j].off_node as nat) <= var_bound
                && spec_node_var_bound(nodes, pub_ranges@[j].len_node as nat) <= var_bound
            ),
        decreases n - i,
    {
        let pr = pub_ranges[i];
        proof {
            assert(pub_ranges@[i as int] == orig_sub[i as int]);
            assert(orig_sub[i as int] == pr);
            assert(spec_pub_range_wf(pr, regions, nodes.len() as int));
            assert(spec_node_var_bound(nodes, pr.off_node as nat) <= var_bound);
            assert(spec_node_var_bound(nodes, pr.len_node as nat) <= var_bound);
        }
        if pr.region_idx != drop_ridx {
            let ghost old_dst = dst as int;
            pub_ranges[dst] = pr;
            proof {
                assert(pub_ranges@[old_dst] == orig_sub[i as int]);
                assert(spec_pub_range_in_seq(pub_ranges@[old_dst], orig_sub));
                assert forall|k: int| (i + 1) <= k < n implies #[trigger] pub_ranges@[k] == orig_sub[k] by {};
            }
            dst += 1;
        }
        i += 1;
    }
    *pr_len = dst;
    proof {
        let post_prs = pub_ranges@.subrange(0, *pr_len as int);
        assert forall|j: int| 0 <= j < (*pr_len as int) implies (
            spec_pub_range_in_seq(#[trigger] post_prs[j], orig_sub)
            && post_prs[j].region_idx != drop_ridx
            && spec_pub_range_wf(post_prs[j], regions, nodes.len() as int)
            && spec_node_var_bound(nodes, post_prs[j].off_node as nat) <= var_bound
            && spec_node_var_bound(nodes, post_prs[j].len_node as nat) <= var_bound
        ) by {
            assert(post_prs[j] == pub_ranges@[j]);
        };
    }
}

#[verifier::rlimit(40)]
fn check_no_ovf_add_const64_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    a_node: u16,
    disp: u64,
    sum_node: u16,
    no_ovf_step: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (a_node as usize) < nodes.len(),
        (sum_node as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                (#[trigger] spec_eval_node(nodes@, sum_node as nat, env) as int)
                    == (spec_eval_node(nodes@, a_node as nat, env) as int) + (disp as int),
{
    if disp == 0 && sum_node == a_node {
        return true;
    }
    if let (SymNode::Const(ca), SymNode::Const(cs)) = (nodes[a_node as usize], nodes[sum_node as usize]) {
        if ca <= u64::MAX - disp && cs == ca + disp {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies (#[trigger] spec_eval_node(nodes@, sum_node as nat, env) as int)
                        == (spec_eval_node(nodes@, a_node as nat, env) as int) + (disp as int)
                by {
                    lemma_eval_const_node(nodes@, a_node as nat, ca, env);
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
    let b_const_opt: Option<u16> = match nodes[sum_node as usize] {
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
            if a == a_node && (b as usize) < nodes.len() && sym_node_eq(nodes[b as usize], SymNode::Const(disp)) {
                Some(b)
            } else if b == a_node && (a as usize) < nodes.len() && sym_node_eq(nodes[a as usize], SymNode::Const(disp)) {
                Some(a)
            } else {
                None
            }
        }
        SymNode::AddrVal { base: Some(bn), index: None, scale: 1, disp: d, mask: u64::MAX } => {
            if bn == a_node && d == disp {
                match steps[nos as usize].out {
                    Constraint::NoOverflowAdd { a, b } => {
                        if a == a_node && (b as usize) < nodes.len() && sym_node_eq(nodes[b as usize], SymNode::Const(disp)) {
                            Some(b)
                        } else if b == a_node && (a as usize) < nodes.len() && sym_node_eq(nodes[a as usize], SymNode::Const(disp)) {
                            Some(a)
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    };
    let Some(b_node) = b_const_opt else { return false; };
    let novf_ok = match steps[nos as usize].out {
        Constraint::NoOverflowAdd { a, b } => (a == a_node && b == b_node) || (a == b_node && b == a_node),
        _ => false,
    };
    if !novf_ok {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies (#[trigger] spec_eval_node(nodes@, sum_node as nat, env) as int)
                == (spec_eval_node(nodes@, a_node as nat, env) as int) + (disp as int)
        by {
            assert(spec_eval_constraint(nodes@, steps@[nos as int].out, env));
            lemma_eval_const_node(nodes@, b_node as nat, disp, env);
            let va = spec_eval_node(nodes@, a_node as nat, env);
            let vb = spec_eval_node(nodes@, b_node as nat, env);
            assert(vb == disp);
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
                    assert((va as int) + (disp as int) <= (u64::MAX as int));
                    assert(va.wrapping_add(disp) == vb.wrapping_add(va)) by (bit_vector)
                        requires vb == disp;
                    assert(va.wrapping_add(disp) as int == (va as int) + (disp as int)) by (bit_vector)
                        requires (va as int) + (disp as int) <= (u64::MAX as int);
                }
                SymNode::AddrVal { base, index, scale, disp: d, mask } => {
                    lemma_eval_addr_val_node(
                        nodes@, num_vars as int, sum_node as nat, base, index, scale, d, mask, env,
                    );
                    assert(((va.wrapping_add(0u64).wrapping_add(disp)) & u64::MAX) == va.wrapping_add(disp))
                        by (bit_vector);
                    assert(va.wrapping_add(disp) as int == (va as int) + (disp as int)) by (bit_vector)
                        requires (va as int) + (disp as int) <= (u64::MAX as int);
                }
                _ => {}
            }
        };
    }
    true
}

#[verifier::rlimit(50)]
fn check_mc_off_eq_node_exec(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    reg: MemRegionSpec,
    mc: &MemAccessCert,
    target_off_node: u16,
    eq_step: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_region_wf(reg, nodes@.len() as int),
        (mc.addr_node as usize) < nodes.len(),
        (target_off_node as usize) < nodes.len(),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && (match mc.const_off {
                    Some(c_off) => spec_eval_node(nodes@, mc.addr_node as nat, env)
                        == spec_region_base(nodes@, reg, env).wrapping_add(c_off as u64),
                    None => true,
                })
            ==> #[trigger] spec_eval_node(nodes@, mc.addr_node as nat, env)
                == spec_region_base(nodes@, reg, env).wrapping_add(
                    spec_eval_node(nodes@, target_off_node as nat, env)
                ),
{
    match mc.const_off {
        Some(c_off) => {
            let Some(cv) = check_node_proves_const_exec(nodes, steps, eq_step, target_off_node) else {
                return false;
            };
            cv == (c_off as u64)
        }
        None => {
            if (mc.off_node as usize) >= nodes.len() {
                return false;
            }
            if !check_node_sum64_exec(
                nodes, num_vars, steps,
                reg.base_node, mc.off_node, mc.off_add_node, mc.addr_node, mc.off_eq_step,
            ) {
                return false;
            }
            if !check_step_proves_eq(steps, eq_step, mc.off_node, target_off_node) {
                return false;
            }
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    implies #[trigger] spec_eval_node(nodes@, mc.addr_node as nat, env)
                        == spec_region_base(nodes@, reg, env).wrapping_add(
                            spec_eval_node(nodes@, target_off_node as nat, env)
                        )
                by {
                    if let Some(ei) = eq_step {
                        if mc.off_node != target_off_node {
                            assert(spec_eval_constraint(nodes@, steps@[ei as int].out, env));
                        }
                    }
                };
            }
            true
        }
    }
}

fn check_strided_copy_disjoint_invs_exec(
    invs: &[RegionValInv],
    dst_ridx: u8,
    wipe_lo: u64,
    wipe_hi: u64,
) -> (ok: bool)
    requires
        wipe_lo <= wipe_hi,
    ensures
        ok ==> forall|i: int| 0 <= i < invs@.len() ==> (
            (#[trigger] invs@[i]).region_idx != dst_ridx
            || wipe_hi <= (invs@[i].start_off as u64)
            || (invs@[i].end_off as u64) <= wipe_lo
        ),
{
    let mut i: usize = 0;
    while i < invs.len()
        invariant
            0 <= i <= invs@.len(),
            forall|k: int| 0 <= k < i ==> (
                (#[trigger] invs@[k]).region_idx != dst_ridx
                || wipe_hi <= (invs@[k].start_off as u64)
                || (invs@[k].end_off as u64) <= wipe_lo
            ),
        decreases invs@.len() - i,
    {
        let inv = invs[i];
        if inv.region_idx == dst_ridx && !(wipe_hi <= (inv.start_off as u64) || (inv.end_off as u64) <= wipe_lo) {
            return false;
        }
        i += 1;
    }
    true
}

proof fn lemma_strided_copy_mod_vanish(start_off: u32, q: int, rel_off: int, stride: u32)
    requires
        stride > 0,
        (start_off % stride) == 0,
        q >= 0,
        0 <= rel_off && rel_off < (stride as int),
    ensures
        (((start_off as int) + q * (stride as int) + rel_off) % (stride as int)) == rel_off,
{
    let s = start_off as int;
    let st = stride as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s, st);
    assert(s == (s / st) * st) by (nonlinear_arith)
        requires
            s == st * (s / st) + (s % st),
            (s % st) == 0;
    let mul = (s / st) + q;
    assert(s + q * st == mul * st) by (nonlinear_arith)
        requires
            s == (s / st) * st,
            mul == (s / st) + q;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(mul, rel_off, st);
    vstd::arithmetic::div_mod::lemma_small_mod(rel_off as nat, st as nat);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
proof fn lemma_strided_copy_post_mem_matches(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    orig_regs: Seq<AbsByte>,
    orig_flags: SymFlags,
    orig_rip: u64,
    orig_ovs: Seq<TrackedMemByte>,
    orig_prs: Seq<PubMemRange>,
    post_prs: Seq<PubMemRange>,
    post_ovs: Seq<TrackedMemByte>,
    post_core: SymCoreState,
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    src_ridx: u8,
    dst_ridx: u8,
    stride: u32,
    num_ranges: u8,
    ranges: SecRangeTable,
    slot_q: int,
    start_off: u32,
    rel_off: int,
    win_lo: int,
    win_hi: int,
    src_win_lo: int,
    src_off: int,
    dst_off: int,
    wipe_lo: u64,
    wipe_hi: u64,
    rsi_ea: u64,
    rdi_ea: u64,
    ext: ExtStepInput,
    e_body: PubEnv,
    e_post_m3: PubEnv,
    rel_pre: SpecRelState,
    rel_w_pre: SpecRelState,
    rel_w_step: SpecRelState,
    rel_body_m3: SpecRelState,
    rel_w_body_m3: SpecRelState,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_pre: SpecConcreteState,
    s2_pre: SpecConcreteState,
    s1_post: SpecConcreteState,
    s2_post: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_overrides_wf(orig_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_wf(post_ovs, regions.len() as int, nodes.len() as int),
        spec_overrides_default_compat(regions, orig_ovs),
        spec_overrides_default_compat(regions, post_ovs),
        spec_pub_ranges_wf(orig_prs, regions, nodes.len() as int),
        spec_pub_ranges_wf(post_prs, regions, nodes.len() as int),
        forall|j: int| 0 <= j < post_prs.len() ==> (
            spec_pub_range_in_seq(#[trigger] post_prs[j], orig_prs)
            && post_prs[j].region_idx != dst_ridx
        ),
        forall|oi: int, pi: int|
            0 <= oi < orig_ovs.len() && 0 <= pi < orig_prs.len()
                && (#[trigger] orig_ovs[oi]).region_idx == (#[trigger] orig_prs[pi]).region_idx
            ==> (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
        forall|oi: int, pi: int|
            0 <= oi < post_ovs.len() && 0 <= pi < post_prs.len()
                && (#[trigger] post_ovs[oi]).region_idx == (#[trigger] post_prs[pi]).region_idx
            ==> (match post_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true }),
        (src_ridx as int) < regions.len(),
        (dst_ridx as int) < regions.len(),
        src_ridx != dst_ridx,
        spec_region_is_writable(regions[dst_ridx as int].kind),
        regions[dst_ridx as int].default_class == (RegionDefault::StridedSecretRanges { stride, num_ranges, ranges }),
        stride > 0,
        (start_off % stride) == 0,
        slot_q >= 0,
        0 <= win_lo && win_lo <= rel_off && rel_off + width.spec_bytes() <= win_hi && win_hi <= (stride as int),
        dst_off == (start_off as int) + slot_q * (stride as int) + rel_off,
        src_off - src_win_lo == rel_off - win_lo,
        (wipe_lo as int) <= dst_off && dst_off + width.spec_bytes() <= (wipe_hi as int),
        0 <= dst_off && dst_off + width.spec_bytes() <= (spec_region_len(nodes, regions[dst_ridx as int], e_body) as int),
        0 <= src_off && src_off + width.spec_bytes() <= (spec_region_len(nodes, regions[src_ridx as int], e_body) as int),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, e_body),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, e_post_m3),
        (rsi_ea as int) == (spec_region_base(nodes, regions[src_ridx as int], e_body) as int) + src_off,
        (rdi_ea as int) == (spec_region_base(nodes, regions[dst_ridx as int], e_body) as int) + dst_off,
        forall|x: int| win_lo <= x && x < win_hi ==>
            spec_strided_copy_off_covered(nodes, orig_prs, src_ridx, win_lo, src_win_lo, num_ranges, ranges, x),
        forall|qo: int| (wipe_lo as int) <= qo && qo < (wipe_hi as int) ==>
            (#[trigger] spec_lookup_override_opt(post_ovs, dst_ridx, qo)).is_none(),
        forall|qr: u8, qo: int|
            !(qr == dst_ridx && (wipe_lo as int) <= qo && qo < (wipe_hi as int)) ==>
                #[trigger] spec_lookup_override_opt(post_ovs, qr, qo)
                    == spec_lookup_override_opt(orig_ovs, qr, qo),
        e_post_m3.vars == e_body.vars && e_post_m3.pub_mem == e_body.pub_mem,
        e_post_m3 == spec_sync_rw_pub_mem(e_body, rel_w_step.mem),
        rel_pre == spec_instantiate_rel(nodes, regions, orig_regs, orig_flags, orig_rip, orig_ovs, e_body),
        rel_w_pre == spec_with_pub_ranges(nodes, regions, orig_prs, e_body, rel_pre),
        spec_step_inst_ct(inst, inst_len, rel_w_pre) == Some(rel_w_step),
        spec_step_obs_raw_ct(inst, inst_len, rel_w_pre).mem_write == Some((rdi_ea, spec_width_u8(width))),
        spec_read_mem_rel(rel_w_pre, rsi_ea, width).is_some(),
        spec_write_mem_rel(rel_w_pre, rdi_ea, width, spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap())
            == Some(rel_w_step.mem),
        eval_inst_ext_spec(inst, inst_len, ext, s1_pre) == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_w_pre))),
        eval_inst_ext_spec(inst, inst_len, ext, s2_pre) == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_w_pre))),
        rel_body_m3 == spec_instantiate_rel(nodes, regions, post_core.regs@, post_core.flags, post_core.rip, post_ovs, e_post_m3),
        rel_w_body_m3 == spec_with_pub_ranges(nodes, regions, post_prs, e_post_m3, rel_body_m3),
        rel_w_step.mem_readable == rel_w_pre.mem_readable,
        rel_w_body_m3.mem_readable == rel_w_pre.mem_readable,
        rel_matches(rel_w_pre, param_env1, s1_pre) && rel_matches(rel_w_pre, param_env2, s2_pre),
        rel_matches(rel_w_step, param_env1, s1_post) && rel_matches(rel_w_step, param_env2, s2_post),
    ensures
        forall|a: u64| #[trigger] rel_w_body_m3.mem_readable[a] ==> (
            sec_byte_matches(rel_w_body_m3.mem[a], param_env1, s1_post.mem[a])
            && sec_byte_matches(rel_w_body_m3.mem[a], param_env2, s2_post.mem[a])
        ),
        forall|a: u64|
            !((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
            ==> #[trigger] s1_post.mem[a] == s1_pre.mem[a],
        forall|a: u64|
            !((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
            ==> #[trigger] s2_post.mem[a] == s2_pre.mem[a],
{
    lemma_step_ct_mem_write_frame(inst, inst_len, rel_w_pre);
    reveal(spec_read_mem_rel);
    reveal(spec_write_mem_rel);
    let sw_read = spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap();
    let rbase_s = spec_region_base(nodes, regions[src_ridx as int], e_body);
    let rlen_s = spec_region_len(nodes, regions[src_ridx as int], e_body);
    let rbase_d = spec_region_base(nodes, regions[dst_ridx as int], e_body);
    let rlen_d = spec_region_len(nodes, regions[dst_ridx as int], e_body);
    assert((spec_width_u8(width) as int) == width.spec_bytes());
    assert(spec_step_obs_ct(inst, inst_len, rel_w_pre).mem_write == Some((rdi_ea, spec_width_u8(width))));

    assert forall|a: u64|
        !((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
    implies (#[trigger] s1_post.mem[a] == s1_pre.mem[a]) by {
        lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1_pre);
        let (s1n, o1) = eval_inst_ext_spec(inst, inst_len, ext, s1_pre).unwrap();
        assert(s1n == s1_post && o1.mem_write == Some((rdi_ea, spec_width_u8(width))));
        assert(s1n.mem[a] == s1_pre.mem[a]);
    };
    assert forall|a: u64|
        !((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
    implies (#[trigger] s2_post.mem[a] == s2_pre.mem[a]) by {
        lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2_pre);
        let (s2n, o2) = eval_inst_ext_spec(inst, inst_len, ext, s2_pre).unwrap();
        assert(s2n == s2_post && o2.mem_write == Some((rdi_ea, spec_width_u8(width))));
        assert(s2n.mem[a] == s2_pre.mem[a]);
    };

    assert forall|a: u64| #[trigger] rel_w_body_m3.mem_readable[a] implies (
        sec_byte_matches(rel_w_body_m3.mem[a], param_env1, s1_post.mem[a])
        && sec_byte_matches(rel_w_body_m3.mem[a], param_env2, s2_post.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        reveal(spec_addr_in_pub_ranges);
        assert(rel_w_step.mem_readable[a]);
        assert(sec_byte_matches(rel_w_step.mem[a], param_env1, s1_post.mem[a]));
        assert(sec_byte_matches(rel_w_step.mem[a], param_env2, s2_post.mem[a]));
        let ra = choose|ra: int| 0 <= ra < regions.len() && spec_region_contains(
            spec_region_base(nodes, #[trigger] regions[ra], e_body),
            spec_region_len(nodes, regions[ra], e_body),
            a,
        );
        lemma_eval_node_same_sym(nodes, regions[ra].base_node as nat, e_post_m3, e_body);
        lemma_eval_node_same_sym(nodes, regions[ra].len_node as nat, e_post_m3, e_body);
        lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, orig_ovs, e_body, ra, a, 0);
        lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, post_ovs, e_post_m3, ra, a, 0);
        let qo = (a as int) - (spec_region_base(nodes, regions[ra], e_body) as int);

        if (rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes() {
            let k = (a as int) - (rdi_ea as int);
            assert(a == ((rdi_ea + k) as u64));
            assert(spec_region_contains(rbase_d, rlen_d, a));
            if ra != (dst_ridx as int) {
                assert(!spec_regions_may_overlap(regions[dst_ridx as int].kind, regions[ra].kind));
                assert(false);
            }
            assert(qo == dst_off + k);
            assert((wipe_lo as int) <= qo && qo < (wipe_hi as int));
            assert(spec_lookup_override_opt(post_ovs, dst_ridx, qo).is_none());
            assert((rel_off + k) < (stride as int) && (rel_off + k) >= 0);
            lemma_strided_copy_mod_vanish(start_off, slot_q, rel_off + k, stride);
            assert((qo % (stride as int)) == rel_off + k);
            if spec_in_secret_ranges(num_ranges, ranges, rel_off + k) {
                assert(!spec_region_default_is_pub(regions[dst_ridx as int].default_class, qo));
                assert(rel_body_m3.mem[a] == SecByte::Secret);
                if spec_addr_in_pub_ranges(nodes, regions, post_prs, e_post_m3, a) {
                    let pj = choose|pj: int| 0 <= pj < post_prs.len()
                        && spec_addr_in_pub_range(nodes, regions, #[trigger] post_prs[pj], e_post_m3, a);
                    let pr_j = post_prs[pj];
                    assert(pr_j.region_idx != dst_ridx);
                    assert(!spec_regions_may_overlap(regions[pr_j.region_idx as int].kind, regions[dst_ridx as int].kind));
                    assert(false);
                }
                assert(rel_w_body_m3.mem[a] == SecByte::Secret);
            } else {
                assert(spec_region_default_is_pub(regions[dst_ridx as int].default_class, qo));
                assert(rel_body_m3.mem[a] == SecByte::Public(e_post_m3.rw_pub_mem[a]));
                assert(win_lo <= rel_off + k && rel_off + k < win_hi);
                assert(spec_strided_copy_off_covered(nodes, orig_prs, src_ridx, win_lo, src_win_lo, num_ranges, ranges, rel_off + k));
                let pi = choose|pi: int| 0 <= pi < orig_prs.len() && ({
                    let pr = #[trigger] orig_prs[pi];
                    pr.region_idx == src_ridx
                        && match (nodes[pr.off_node as int], nodes[pr.len_node as int]) {
                            (SymNode::Const(po), SymNode::Const(pl)) =>
                                (po as int) <= src_win_lo + (rel_off + k - win_lo)
                                    && src_win_lo + (rel_off + k - win_lo) < (po as int) + (pl as int),
                            _ => false,
                        }
                });
                let ak_s = (rsi_ea + k) as u64;
                lemma_all_u64_contains(ak_s);
                assert(spec_region_contains(rbase_s, rlen_s, ak_s));
                let pr_i = orig_prs[pi];
                let (po, pl) = match (nodes[pr_i.off_node as int], nodes[pr_i.len_node as int]) {
                    (SymNode::Const(po), SymNode::Const(pl)) => (po, pl),
                    _ => (0u64, 0u64),
                };
                lemma_eval_const_node(nodes, pr_i.off_node as nat, po, e_body);
                lemma_eval_const_node(nodes, pr_i.len_node as nat, pl, e_body);
                assert(spec_addr_in_pub_range(nodes, regions, pr_i, e_body, ak_s));
                lemma_addr_in_pub_range_implies_in_ranges(nodes, regions, orig_prs, e_body, ak_s, pi);
                lemma_scan_region_byte_exact(nodes, regions, rdata_base, rdata, orig_ovs, e_body, src_ridx as int, ak_s, 0);
                if let Some(ab) = spec_lookup_override_opt(orig_ovs, src_ridx, src_off + k) {
                    lemma_lookup_override_some_in_seq(orig_ovs, src_ridx, src_off + k, ab);
                    let oi = choose|oi: int| 0 <= oi < orig_ovs.len()
                        && (#[trigger] orig_ovs[oi]).region_idx == src_ridx
                        && (orig_ovs[oi].off as int) == src_off + k
                        && orig_ovs[oi].val == ab;
                    assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
                }
                assert(rel_w_pre.mem[ak_s] is Public);
                assert(sw_read.bytes[k] == rel_w_pre.mem[ak_s]);
                let m_w = spec_write_mem_rel(rel_w_pre, rdi_ea, width, sw_read).unwrap();
                assert(m_w == rel_w_step.mem);
                assert(m_w[a] == sw_read.bytes[k]) by {
                    match width {
                        Width::W8 => {}
                        Width::W16 => {}
                        Width::W32 => {}
                        Width::W64 => {}
                    }
                };
                assert(rel_w_step.mem[a] == m_w[a]);
                assert(e_post_m3.rw_pub_mem[a] == match rel_w_step.mem[a] {
                    SecByte::Public(v) => v,
                    _ => e_body.rw_pub_mem[a],
                });
                assert(rel_body_m3.mem[a] == rel_w_step.mem[a]);
                assert(rel_w_body_m3.mem[a] == rel_w_step.mem[a]);
            }
        } else {
            assert(rel_w_step.mem[a] == rel_w_pre.mem[a]);
            assert(s1_post.mem[a] == s1_pre.mem[a] && s2_post.mem[a] == s2_pre.mem[a]);
            if ra == (dst_ridx as int) && (wipe_lo as int) <= qo && qo < (wipe_hi as int) {
                assert(spec_lookup_override_opt(post_ovs, dst_ridx, qo).is_none());
                if spec_region_default_is_pub(regions[dst_ridx as int].default_class, qo) {
                    if let Some(ab) = spec_lookup_override_opt(orig_ovs, dst_ridx, qo) {
                        lemma_lookup_override_some_in_seq(orig_ovs, dst_ridx, qo, ab);
                        let oi = choose|oi: int| 0 <= oi < orig_ovs.len()
                            && (#[trigger] orig_ovs[oi]).region_idx == dst_ridx
                            && (orig_ovs[oi].off as int) == qo
                            && orig_ovs[oi].val == ab;
                        assert(spec_abs_byte_is_pub(orig_ovs[oi].val));
                        assert(!matches!(ab, AbsByte::Secret));
                        assert(!matches!(ab, AbsByte::Param(_) | AbsByte::CallerXmm(_)));
                        assert(spec_instantiate_byte(nodes, ab, e_body) is Public);
                    }
                    assert(rel_pre.mem[a] is Public);
                    assert(rel_w_pre.mem[a] == rel_pre.mem[a]);
                    assert(e_post_m3.rw_pub_mem[a] == match rel_w_step.mem[a] {
                        SecByte::Public(v) => v,
                        _ => e_body.rw_pub_mem[a],
                    });
                    assert(rel_body_m3.mem[a] == rel_w_step.mem[a]);
                    assert(rel_w_body_m3.mem[a] == rel_w_step.mem[a]);
                } else {
                    if spec_addr_in_pub_ranges(nodes, regions, post_prs, e_post_m3, a) {
                        let pj = choose|pj: int| 0 <= pj < post_prs.len()
                            && spec_addr_in_pub_range(nodes, regions, #[trigger] post_prs[pj], e_post_m3, a);
                        let pr_j = post_prs[pj];
                        assert(pr_j.region_idx != dst_ridx);
                        assert(!spec_regions_may_overlap(regions[pr_j.region_idx as int].kind, regions[dst_ridx as int].kind));
                        assert(false);
                    }
                    assert(rel_body_m3.mem[a] == SecByte::Secret);
                    assert(rel_w_body_m3.mem[a] == SecByte::Secret);
                }
            } else {
                assert(spec_lookup_override_opt(post_ovs, ra as u8, qo) == spec_lookup_override_opt(orig_ovs, ra as u8, qo));
                if let RegionKind::StackRetAddr { ret_node } = regions[ra].kind {
                    lemma_eval_node_same_sym(nodes, ret_node as nat, e_post_m3, e_body);
                }
                if let Some(AbsByte::PubExpr { node, .. }) = spec_lookup_override_opt(orig_ovs, ra as u8, qo) {
                    lemma_eval_node_same_sym(nodes, node as nat, e_post_m3, e_body);
                }
                if rel_pre.mem[a] == SecByte::Secret {
                    assert(rel_body_m3.mem[a] == SecByte::Secret);
                    if spec_addr_in_pub_ranges(nodes, regions, post_prs, e_post_m3, a) {
                        let pj = choose|pj: int| 0 <= pj < post_prs.len()
                            && spec_addr_in_pub_range(nodes, regions, #[trigger] post_prs[pj], e_post_m3, a);
                        let pr_j = post_prs[pj];
                        let pr_reg = regions[pr_j.region_idx as int];
                        lemma_eval_node_same_sym(nodes, pr_reg.base_node as nat, e_post_m3, e_body);
                        lemma_eval_node_same_sym(nodes, pr_reg.len_node as nat, e_post_m3, e_body);
                        lemma_eval_node_same_sym(nodes, pr_j.off_node as nat, e_post_m3, e_body);
                        lemma_eval_node_same_sym(nodes, pr_j.len_node as nat, e_post_m3, e_body);
                        assert(spec_addr_in_pub_range(nodes, regions, pr_j, e_body, a));
                        let mi = choose|mi: int| 0 <= mi < orig_prs.len() && #[trigger] orig_prs[mi] == pr_j;
                        lemma_addr_in_pub_range_implies_in_ranges(nodes, regions, orig_prs, e_body, a, mi);
                        assert(rel_w_pre.mem[a] == SecByte::Public(e_body.rw_pub_mem[a]));
                        assert(rel_w_step.mem[a] == SecByte::Public(e_body.rw_pub_mem[a]));
                        assert(e_post_m3.rw_pub_mem[a] == e_body.rw_pub_mem[a]);
                        assert(rel_w_body_m3.mem[a] == SecByte::Public(e_body.rw_pub_mem[a]));
                        assert(s1_pre.mem[a] == e_body.rw_pub_mem[a] && s2_pre.mem[a] == e_body.rw_pub_mem[a]);
                    } else {
                        assert(rel_w_body_m3.mem[a] == SecByte::Secret);
                    }
                } else {
                    if let SecByte::Public(v) = rel_pre.mem[a] {
                        assert(rel_w_pre.mem[a] == SecByte::Public(v));
                        assert(e_post_m3.rw_pub_mem[a] == v);
                    }
                    assert(rel_body_m3.mem[a] == rel_pre.mem[a]);
                    assert(rel_w_body_m3.mem[a] == rel_pre.mem[a]);
                }
            }
        }
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_strided_copy_env_step_is_some(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    rc: RepCert<'_>,
    sc: M3RepStridedCopyCert,
    orig_core: SymCoreState,
    orig_ovs: Seq<TrackedMemByte>,
    orig_prs: Seq<PubMemRange>,
    aw_rcx: AbsWord,
    aw_rdi: AbsWord,
    aw_rsi: AbsWord,
    arm_ne: Constraint,
    src_ridx: u8,
    dst_ridx: u8,
    stride: u32,
    num_ranges: u8,
    ranges: SecRangeTable,
    wipe_lo: u64,
    wipe_hi: u64,
    env: PubEnv,
) -> (res: (int, int, int, int, u64, u64))
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_overrides_wf(orig_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_pub_ranges_wf(orig_prs, func.regions@, block.nodes@.len() as int),
        inst == (X86Inst::RepMovs { width }),
        rc.rdi_hint.is_some() && rc.dst_mem.is_some() && rc.rsi_hint.is_some() && rc.src_mem.is_some(),
        (rc.zero_node as nat) < block.nodes@.len(),
        block.nodes@[rc.zero_node as int] == SymNode::Const(0u64),
        (rc.rcx_hint.node as nat) < block.nodes@.len(),
        (rc.rdi_hint.unwrap().node as nat) < block.nodes@.len(),
        (rc.dst_mem.unwrap().addr_node as nat) < block.nodes@.len(),
        (rc.rsi_hint.unwrap().node as nat) < block.nodes@.len(),
        (rc.src_mem.unwrap().addr_node as nat) < block.nodes@.len(),
        (sc.slot_base_node as nat) < block.nodes@.len(),
        (sc.rel_off_node as nat) < block.nodes@.len(),
        (sc.win_lo_const_node as nat) < block.nodes@.len(),
        (sc.rel_end_node as nat) < block.nodes@.len(),
        (sc.win_hi_const_node as nat) < block.nodes@.len(),
        (sc.dst_off_add_node as nat) < block.nodes@.len(),
        (sc.src_delta_const_node as nat) < block.nodes@.len(),
        (sc.src_align_add_node as nat) < block.nodes@.len(),
        (src_ridx as int) < func.regions@.len(),
        (dst_ridx as int) < func.regions@.len(),
        src_ridx != dst_ridx,
        rc.src_mem.unwrap().region_idx == src_ridx,
        rc.dst_mem.unwrap().region_idx == dst_ridx,
        spec_region_is_writable(func.regions@[dst_ridx as int].kind),
        !func.regions@[dst_ridx as int].is_dma,
        !func.regions@[dst_ridx as int].is_sink,
        !func.regions@[src_ridx as int].is_dma,
        func.regions@[dst_ridx as int].default_class == (RegionDefault::StridedSecretRanges { stride, num_ranges, ranges }),
        stride > 0,
        (sc.start_off % stride) == 0,
        sc.win_lo < sc.win_hi && sc.win_hi <= stride,
        forall|k: int| 0 <= k < orig_ovs.len() && (#[trigger] orig_ovs[k]).region_idx == src_ridx ==>
            match orig_ovs[k].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true },
        arm_ne == (Constraint::Ne { a: rc.rcx_hint.node, b: rc.zero_node }),
        orig_core.flags.df == AbsFlag::Const(false),
        spec_read_reg_abs(orig_core.regs@, 1u8, Width::W64, true) == aw_rcx,
        spec_read_reg_abs(orig_core.regs@, 7u8, Width::W64, true) == aw_rdi,
        spec_read_reg_abs(orig_core.regs@, 6u8, Width::W64, true) == aw_rsi,
        rc.dst_mem.unwrap().addr_node != rc.rdi_hint.unwrap().node ==> (
            rc.dst_mem.unwrap().addr_eq_step.is_some()
            && (rc.dst_mem.unwrap().addr_eq_step.unwrap() as int) < rc.body_steps@.len()
            && (rc.body_steps@[rc.dst_mem.unwrap().addr_eq_step.unwrap() as int].out
                    == (Constraint::Eq { a: rc.rdi_hint.unwrap().node, b: rc.dst_mem.unwrap().addr_node })
                || rc.body_steps@[rc.dst_mem.unwrap().addr_eq_step.unwrap() as int].out
                    == (Constraint::Eq { a: rc.dst_mem.unwrap().addr_node, b: rc.rdi_hint.unwrap().node }))
        ),
        rc.src_mem.unwrap().addr_node != rc.rsi_hint.unwrap().node ==> (
            rc.src_mem.unwrap().addr_eq_step.is_some()
            && (rc.src_mem.unwrap().addr_eq_step.unwrap() as int) < rc.body_steps@.len()
            && (rc.body_steps@[rc.src_mem.unwrap().addr_eq_step.unwrap() as int].out
                    == (Constraint::Eq { a: rc.rsi_hint.unwrap().node, b: rc.src_mem.unwrap().addr_node })
                || rc.body_steps@[rc.src_mem.unwrap().addr_eq_step.unwrap() as int].out
                    == (Constraint::Eq { a: rc.src_mem.unwrap().addr_node, b: rc.rsi_hint.unwrap().node }))
        ),
        env.vars.len() == (block.num_vars as nat),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env),
        spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64,
        spec_word_to_public(spec_instantiate_word(block.nodes@, aw_rcx, env), Width::W64)
            == Some(spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env)),
        spec_eval_constraint(block.nodes@, arm_ne, env) ==>
            spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, env),
        spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, env) ==> (
            spec_word_to_public(spec_instantiate_word(block.nodes@, aw_rdi, env), Width::W64)
                == Some(spec_eval_node(block.nodes@, rc.rdi_hint.unwrap().node as nat, env))
            && spec_word_to_public(spec_instantiate_word(block.nodes@, aw_rsi, env), Width::W64)
                == Some(spec_eval_node(block.nodes@, rc.rsi_hint.unwrap().node as nat, env))
            && spec_mem_access_valid(block.nodes@, func.regions@, width, rc.dst_mem.unwrap(), env)
            && spec_mem_access_valid(block.nodes@, func.regions@, width, rc.src_mem.unwrap(), env)
            && ({
                let rel_off = spec_eval_node(block.nodes@, sc.rel_off_node as nat, env);
                let rel_end = spec_eval_node(block.nodes@, sc.rel_end_node as nat, env);
                let slot_base = spec_eval_node(block.nodes@, sc.slot_base_node as nat, env);
                let dst_ea = spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, env);
                let src_ea = spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, env);
                let d_reg = func.regions@[dst_ridx as int];
                let s_reg = func.regions@[src_ridx as int];
                let rbase_d = spec_region_base(block.nodes@, d_reg, env);
                let rbase_s = spec_region_base(block.nodes@, s_reg, env);
                (sc.win_lo as u64) <= rel_off
                    && (rel_end as int) == (rel_off as int) + width.spec_bytes()
                    && rel_end <= (sc.win_hi as u64)
                    && (exists|q: int| 0 <= q
                        && (#[trigger] (q * (stride as int))) == (slot_base as int) - (sc.start_off as int)
                        && (sc.start_off as int) <= (wipe_lo as int)
                        && (wipe_lo as int) <= (sc.start_off as int) + (sc.win_lo as int)
                        && ((sc.slot_cert.is_none() ==> (
                            slot_base == (sc.start_off as u64)
                            && (wipe_lo as int) == (sc.start_off as int) + (sc.win_lo as int)
                            && (wipe_hi as int) == (sc.start_off as int) + (sc.win_hi as int)
                        )))
                        && ((sc.slot_cert.is_some() ==> (
                            q < (sc.slot_cert.unwrap().max_count as int)
                            && (wipe_lo as int) == (sc.start_off as int)
                            && (wipe_hi as int) == (sc.start_off as int) + (sc.slot_cert.unwrap().max_count as int) * (stride as int)
                        ))))
                    && (
                        (sc.slot_cert.is_none() && sc.start_off == 0 && dst_ea == rbase_d.wrapping_add(rel_off))
                        || (
                            (spec_eval_node(block.nodes@, sc.dst_off_add_node as nat, env) as int)
                                == (slot_base as int) + (rel_off as int)
                            && dst_ea == rbase_d.wrapping_add(
                                spec_eval_node(block.nodes@, sc.dst_off_add_node as nat, env)
                            )
                        )
                    )
                    && (
                        ((sc.src_win_lo == (sc.win_lo as u64))
                            && src_ea == rbase_s.wrapping_add(rel_off))
                        || ((sc.src_win_lo > (sc.win_lo as u64))
                            && (spec_eval_node(block.nodes@, sc.src_align_add_node as nat, env) as int)
                                == (rel_off as int) + ((sc.src_win_lo - (sc.win_lo as u64)) as int)
                            && src_ea == rbase_s.wrapping_add(
                                spec_eval_node(block.nodes@, sc.src_align_add_node as nat, env)
                            ))
                        || ((sc.src_win_lo < (sc.win_lo as u64))
                            && ({
                                let d = ((sc.win_lo as u64) - sc.src_win_lo) as int;
                                match rc.src_mem.unwrap().const_off {
                                    Some(c_src) => (rel_off as int) == (c_src as int) + d,
                                    None => (rel_off as int) == (spec_eval_node(block.nodes@, rc.src_mem.unwrap().off_node as nat, env) as int) + d
                                        && src_ea == rbase_s.wrapping_add(
                                            spec_eval_node(block.nodes@, rc.src_mem.unwrap().off_node as nat, env)
                                        ),
                                }
                            }))
                    )
            })
        ),
    ensures
        ({
            let (slot_q, rel_off, dst_off, src_off, rsi_ea, rdi_ea) = res;
            let rel_base = spec_instantiate_rel(
                block.nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env,
            );
            let rel_w_pre = spec_with_pub_ranges(block.nodes@, func.regions@, orig_prs, env, rel_base);
            let d_reg = func.regions@[dst_ridx as int];
            let s_reg = func.regions@[src_ridx as int];
            let rbase_d = spec_region_base(block.nodes@, d_reg, env);
            let rbase_s = spec_region_base(block.nodes@, s_reg, env);
            spec_steps_hold_prefix(block.nodes@, rc.body_steps@, rc.body_steps@.len() as int, env)
                && slot_q >= 0
                && (sc.win_lo as int) <= rel_off && rel_off + width.spec_bytes() <= (sc.win_hi as int)
                && dst_off == (sc.start_off as int) + slot_q * (stride as int) + rel_off
                && src_off - (sc.src_win_lo as int) == rel_off - (sc.win_lo as int)
                && (wipe_lo as int) <= dst_off && dst_off + width.spec_bytes() <= (wipe_hi as int)
                && 0 <= dst_off && dst_off + width.spec_bytes() <= (spec_region_len(block.nodes@, d_reg, env) as int)
                && 0 <= src_off && src_off + width.spec_bytes() <= (spec_region_len(block.nodes@, s_reg, env) as int)
                && rdi_ea == spec_eval_node(block.nodes@, rc.dst_mem.unwrap().addr_node as nat, env)
                && rsi_ea == spec_eval_node(block.nodes@, rc.src_mem.unwrap().addr_node as nat, env)
                && (rdi_ea as int) == (rbase_d as int) + dst_off
                && (rsi_ea as int) == (rbase_s as int) + src_off
                && spec_read_mem_rel(rel_w_pre, rsi_ea, width).is_some()
                && spec_step_inst_ct(inst, inst_len, rel_w_pre).is_some()
                && spec_write_mem_rel(
                    rel_w_pre, rdi_ea, width, spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap(),
                ) == Some(spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap().mem)
                && spec_step_obs_raw_ct(inst, inst_len, rel_w_pre).mem_write == Some((rdi_ea, spec_width_u8(width)))
        }),
{
    reveal(spec_step_inst_ct);
    reveal(spec_step_rep_ct);
    reveal(spec_read_mem_rel);
    reveal(spec_write_mem_rel);
    reveal(spec_word_to_public);
    reveal(spec_read_reg_rel);
    let nodes = block.nodes@;
    let h_rdi = rc.rdi_hint.unwrap();
    let mc_dst = rc.dst_mem.unwrap();
    let h_rsi = rc.rsi_hint.unwrap();
    let mc_src = rc.src_mem.unwrap();
    lemma_eval_const_node(nodes, rc.zero_node as nat, 0u64, env);
    assert(spec_eval_constraint(nodes, arm_ne, env));
    assert(spec_steps_hold_prefix(nodes, rc.body_steps@, rc.body_steps@.len() as int, env));

    let rel_base = spec_instantiate_rel(nodes, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
    let rel_w_pre = spec_with_pub_ranges(nodes, func.regions@, orig_prs, env, rel_base);
    let _ = spec_instantiate_word(nodes, aw_rcx, env);
    let _ = spec_instantiate_word(nodes, aw_rdi, env);
    let _ = spec_instantiate_word(nodes, aw_rsi, env);
    let rdi_ea = spec_eval_node(nodes, mc_dst.addr_node as nat, env);
    let rsi_ea = spec_eval_node(nodes, mc_src.addr_node as nat, env);
    if h_rdi.node != mc_dst.addr_node {
        assert(spec_eval_constraint(nodes, rc.body_steps@[mc_dst.addr_eq_step.unwrap() as int].out, env));
    }
    if h_rsi.node != mc_src.addr_node {
        assert(spec_eval_constraint(nodes, rc.body_steps@[mc_src.addr_eq_step.unwrap() as int].out, env));
    }
    assert(spec_mem_access_valid(nodes, func.regions@, width, mc_dst, env));
    assert(spec_mem_access_valid(nodes, func.regions@, width, mc_src, env));

    let d_reg = func.regions@[dst_ridx as int];
    let s_reg = func.regions@[src_ridx as int];
    let rbase_d = spec_region_base(nodes, d_reg, env);
    let rlen_d = spec_region_len(nodes, d_reg, env);
    let rbase_s = spec_region_base(nodes, s_reg, env);
    let rlen_s = spec_region_len(nodes, s_reg, env);
    let rel_off_u = spec_eval_node(nodes, sc.rel_off_node as nat, env);
    let rel_off = rel_off_u as int;
    let slot_base = spec_eval_node(nodes, sc.slot_base_node as nat, env);
    let slot_q = choose|q: int| 0 <= q
        && (#[trigger] (q * (stride as int))) == (slot_base as int) - (sc.start_off as int)
        && (sc.slot_cert.is_some() ==> q < (sc.slot_cert.unwrap().max_count as int));
    let dst_off = (sc.start_off as int) + slot_q * (stride as int) + rel_off;
    let src_off = (sc.src_win_lo as int) + (rel_off - (sc.win_lo as int));

    assert(0 <= dst_off && dst_off <= (u64::MAX as int)) by {
        if sc.slot_cert.is_none() && sc.start_off == 0 {
            assert(slot_base == 0u64);
            assert(slot_q * (stride as int) == 0);
            assert(dst_off == rel_off);
        } else {
            assert(dst_off == (spec_eval_node(nodes, sc.dst_off_add_node as nat, env) as int));
        }
    };
    let dst_off_u = dst_off as u64;
    assert(rdi_ea == rbase_d.wrapping_add(dst_off_u));
    assert((rdi_ea + 0) as u64 == rdi_ea);
    assert(spec_region_contains(rbase_d, rlen_d, rdi_ea));
    assert((rbase_d as int) + (rlen_d as int) <= (u64::MAX as int) + 1);
    assert(((rbase_d as int) + (dst_off_u as int) > (u64::MAX as int)) ==> rbase_d.wrapping_add(dst_off_u) < rbase_d) by (bit_vector);
    assert((rdi_ea as int) == (rbase_d as int) + dst_off);

    assert(0 <= src_off && src_off <= (u64::MAX as int)) by {
        if sc.src_win_lo == (sc.win_lo as u64) {
            assert(src_off == rel_off);
        } else if sc.src_win_lo > (sc.win_lo as u64) {
            assert(src_off == (spec_eval_node(nodes, sc.src_align_add_node as nat, env) as int));
        } else if let Some(c_src) = mc_src.const_off {
            assert(src_off == (c_src as int));
        } else {
            assert(src_off == (spec_eval_node(nodes, mc_src.off_node as nat, env) as int));
        }
    };
    let src_off_u = src_off as u64;
    if sc.src_win_lo < (sc.win_lo as u64) && mc_src.const_off.is_some() {
        assert((rsi_ea as int) == (rbase_s as int) + (src_off_u as int));
        assert(rsi_ea == rbase_s.wrapping_add(src_off_u)) by (bit_vector)
            requires (rsi_ea as int) == (rbase_s as int) + (src_off_u as int);
    }
    assert(rsi_ea == rbase_s.wrapping_add(src_off_u));
    assert((rsi_ea + 0) as u64 == rsi_ea);
    assert(spec_region_contains(rbase_s, rlen_s, rsi_ea));
    assert((rbase_s as int) + (rlen_s as int) <= (u64::MAX as int) + 1);
    assert(((rbase_s as int) + (src_off_u as int) > (u64::MAX as int)) ==> rbase_s.wrapping_add(src_off_u) < rbase_s) by (bit_vector);
    assert((rsi_ea as int) == (rbase_s as int) + src_off);

    assert((wipe_lo as int) <= dst_off && dst_off + width.spec_bytes() <= (wipe_hi as int)) by {
        if sc.slot_cert.is_some() {
            assert(0 <= slot_q && slot_q < (sc.slot_cert.unwrap().max_count as int));
            assert((sc.win_lo as int) <= rel_off && rel_off + width.spec_bytes() <= (sc.win_hi as int) <= (stride as int));
            assert(slot_q * (stride as int) + (stride as int) <= (sc.slot_cert.unwrap().max_count as int) * (stride as int)) by (nonlinear_arith)
                requires
                    0 <= slot_q,
                    slot_q < (sc.slot_cert.unwrap().max_count as int),
                    stride > 0;
        }
    };

    assert forall|k: int| 0 <= k < width.spec_bytes() implies (
        #[trigger] rel_w_pre.mem_readable[(rsi_ea + k) as u64]
        && rel_w_pre.mem_writable[(rdi_ea + k) as u64]
        && !rel_w_pre.mem_sink[(rdi_ea + k) as u64]
    ) by {
        let ak_s = (rsi_ea + k) as u64;
        let ak_d = (rdi_ea + k) as u64;
        lemma_all_u64_contains(ak_s);
        lemma_all_u64_contains(ak_d);
        assert(spec_region_contains(spec_region_base(nodes, s_reg, env), spec_region_len(nodes, s_reg, env), ak_s));
        assert(spec_region_contains(spec_region_base(nodes, d_reg, env), spec_region_len(nodes, d_reg, env), ak_d));
        assert(spec_region_addr_readable(nodes, func.regions@, env, ak_s));
        assert(spec_region_addr_writable(nodes, func.regions@, env, ak_d));
        if spec_region_addr_sink(nodes, func.regions@, env, ak_d) {
            let rs = choose|rs: int| 0 <= rs < func.regions@.len()
                && (#[trigger] func.regions@[rs]).is_sink
                && spec_region_contains(
                    spec_region_base(nodes, func.regions@[rs], env),
                    spec_region_len(nodes, func.regions@[rs], env),
                    ak_d,
                );
            assert(spec_region_wf(func.regions@[rs], nodes.len() as int));
            assert(spec_region_wf(func.regions@[dst_ridx as int], nodes.len() as int));
            assert(rs != (dst_ridx as int));
            assert(!spec_regions_may_overlap(func.regions@[rs].kind, func.regions@[dst_ridx as int].kind));
            assert(false);
        }
        assert(!spec_region_addr_sink(nodes, func.regions@, env, ak_d));
    };
    assert((spec_width_u8(width) as int) == width.spec_bytes());
    assert((rdi_ea as int) + width.spec_bytes() <= (u64::MAX as int) + 1);
    assert((rsi_ea as int) + width.spec_bytes() <= (u64::MAX as int) + 1);
    lemma_trigger_mem_readable_8(rel_w_pre.mem_readable, rsi_ea, width);
    lemma_trigger_mem_readable_8(rel_w_pre.mem_writable, rdi_ea, width);
    assert(spec_read_mem_rel(rel_w_pre, rsi_ea, width).is_some());
    let sw = spec_read_mem_rel(rel_w_pre, rsi_ea, width).unwrap();
    assert(spec_mem_range_ok(rel_w_pre.mem_writable, rdi_ea, width));
    assert(spec_sink_bytes_public(rel_w_pre.mem_sink, rdi_ea, width, sw));
    assert(spec_write_mem_rel(rel_w_pre, rdi_ea, width, sw).is_some());
    let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
    assert(spec_write_mem_rel(rel_w_pre, rdi_ea, width, sw) == Some(rel_w_step.mem));
    lemma_step_ct_mem_write_frame(inst, inst_len, rel_w_pre);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_rep_obs_ct);
    (slot_q, rel_off, dst_off, src_off, rsi_ea, rdi_ea)
}

proof fn lemma_m3_regions_env_valid_same_sym(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env1),
        env2.vars == env1.vars,
        env2.pub_mem == env1.pub_mem,
    ensures
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env2),
{
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env2) == spec_region_base(nodes, regions[r], env1)
        && spec_region_len(nodes, regions[r], env2) == spec_region_len(nodes, regions[r], env1)
    ) by {
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env2, env1);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env2, env1);
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_strided_copy_preserves_invs(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    invs: Seq<RegionValInv>,
    rdata_base: u64,
    rdata: Seq<u8>,
    dst_ridx: u8,
    wipe_lo: u64,
    wipe_hi: u64,
    dst_off: int,
    rdi_ea: u64,
    width: Width,
    env: PubEnv,
    e_post_m3: PubEnv,
    s_pre: SpecConcreteState,
    s_post: SpecConcreteState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_region_invs_basic_wf(invs, regions, nodes),
        spec_regions_env_valid(nodes, regions, rdata_base, rdata, env),
        (dst_ridx as int) < regions.len(),
        spec_region_is_writable(regions[dst_ridx as int].kind),
        (wipe_lo as int) <= dst_off && dst_off + width.spec_bytes() <= (wipe_hi as int),
        (rdi_ea as int) == (spec_region_base(nodes, regions[dst_ridx as int], env) as int) + dst_off,
        0 <= dst_off && dst_off + width.spec_bytes() <= (spec_region_len(nodes, regions[dst_ridx as int], env) as int),
        e_post_m3.vars == env.vars && e_post_m3.pub_mem == env.pub_mem,
        forall|inv_i: int| 0 <= inv_i < invs.len() ==>
            !(#[trigger] invs[inv_i].region_idx == dst_ridx
                && !(wipe_hi <= (invs[inv_i].start_off as u64) || (invs[inv_i].end_off as u64) <= wipe_lo)),
        spec_region_invs_hold(nodes, regions, invs, env, s_pre),
        forall|a: u64|
            !((rdi_ea as int) <= (a as int) && (a as int) < (rdi_ea as int) + width.spec_bytes())
            ==> (#[trigger] s_post.mem[a] == s_pre.mem[a]),
    ensures
        spec_region_invs_hold(nodes, regions, invs, e_post_m3, s_post),
{
    let dst_reg = regions[dst_ridx as int];
    let rbase_d = spec_region_base(nodes, dst_reg, env);
    let rlen_d = spec_region_len(nodes, dst_reg, env);
    assert forall|inv_i: int| 0 <= inv_i < invs.len() implies
        #[trigger] spec_single_region_inv_holds(nodes, regions, invs[inv_i], e_post_m3, s_post)
    by {
        let inv = invs[inv_i];
        assert(spec_region_inv_basic_wf(invs[inv_i], regions, nodes));
        assert(spec_single_region_inv_holds(nodes, regions, inv, env, s_pre));
        assert((inv.region_idx as int) < regions.len());
        let ireg = regions[inv.region_idx as int];
        assert(spec_region_wf(ireg, nodes.len() as int));
        lemma_eval_node_same_sym(nodes, ireg.base_node as nat, e_post_m3, env);
        lemma_eval_node_same_sym(nodes, ireg.len_node as nat, e_post_m3, env);
        let rbase_i = spec_region_base(nodes, ireg, env);
        let rlen_i = spec_region_len(nodes, ireg, env);
        assert forall|off: int| #[trigger] spec_inv_slot_active(inv, rlen_i, off) implies
            spec_inv_value_ok(
                nodes, regions, inv, e_post_m3,
                spec_post_mem_word_concrete(s_post.mem, (rbase_i + off) as u64, inv.spec_width()),
            )
        by {
            let ea_i = (rbase_i + off) as u64;
            assert forall|k: int| 0 <= k < inv.spec_width().spec_bytes() implies
                #[trigger] s_post.mem[(ea_i + k) as u64] == s_pre.mem[(ea_i + k) as u64]
            by {
                let ak = (ea_i + k) as u64;
                assert((ea_i + k) as u64 == (rbase_i + off + k) as u64);
                assert(spec_region_contains(rbase_i, rlen_i, ak));
                if (rdi_ea as int) <= (ak as int) && (ak as int) < (rdi_ea as int) + width.spec_bytes() {
                    let d_k = (ak as int) - (rdi_ea as int);
                    assert(ak == ((rdi_ea + d_k) as u64));
                    assert(spec_region_contains(rbase_d, rlen_d, ak));
                    if inv.region_idx != dst_ridx {
                        assert(!spec_regions_may_overlap(ireg.kind, dst_reg.kind));
                        assert(false);
                    }
                    assert(false);
                }
            };
            assert(s_post.mem[ea_i] == s_pre.mem[ea_i]);
            if inv.spec_width().spec_bytes() >= 2 {
                assert(s_post.mem[(ea_i + 1) as u64] == s_pre.mem[(ea_i + 1) as u64]);
            }
            if inv.spec_width().spec_bytes() >= 4 {
                assert(s_post.mem[(ea_i + 2) as u64] == s_pre.mem[(ea_i + 2) as u64]);
                assert(s_post.mem[(ea_i + 3) as u64] == s_pre.mem[(ea_i + 3) as u64]);
            }
            if inv.spec_width().spec_bytes() >= 8 {
                assert(s_post.mem[(ea_i + 4) as u64] == s_pre.mem[(ea_i + 4) as u64]);
                assert(s_post.mem[(ea_i + 5) as u64] == s_pre.mem[(ea_i + 5) as u64]);
                assert(s_post.mem[(ea_i + 6) as u64] == s_pre.mem[(ea_i + 6) as u64]);
                assert(s_post.mem[(ea_i + 7) as u64] == s_pre.mem[(ea_i + 7) as u64]);
            }
            assert(spec_post_mem_word_concrete(s_post.mem, ea_i, inv.spec_width())
                == spec_post_mem_word_concrete(s_pre.mem, ea_i, inv.spec_width()));
            if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                let treg = regions[target_region as int];
                lemma_eval_node_same_sym(nodes, treg.base_node as nat, e_post_m3, env);
                lemma_eval_node_same_sym(nodes, treg.len_node as nat, e_post_m3, env);
            }
        };
    };
}

/// **Rule B5**: Non-zero `RepMovs` into a writable non-DMA non-sink `StridedSecretRanges` region
/// copying a window `[win_lo, win_hi)` within one strided slot from a distinct non-DMA override
/// region where every destination offset outside secret ranges comes from a live constant `PubMemRange`.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub(crate) fn check_m3_term_rep_nonzero_strided_copy_exec(
    func: &FuncCert<'_>,
    m3_func: &M3FuncCert<'_>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    width: Width,
    sc: &M3RepStridedCopyCert,
    rc: &RepCert<'_>,
    edge2_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_wf(*func, *m3_func),
        spec_block_header_wf(*func, *block),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        block.num_vars < 65535,
        block.nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        old(core).flags.df == AbsFlag::Const(false),
        inst == (X86Inst::RepMovs { width }),
        (rc.zero_node as nat) < block.nodes@.len(),
        block.nodes@[rc.zero_node as int] == SymNode::Const(0),
        (rc.rcx_hint.node as nat) < block.nodes@.len(),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), func.regions@, block.nodes@.len() as int),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                    spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_step_inst_ct(
                        inst, inst_len,
                        spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        ),
                    ).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                #![trigger
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env1, s1_post),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env2, s2_post)
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(*func, *block, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                    && ({
                        let rel_base = spec_instantiate_rel(
                            block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_pre = spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        );
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                    })
                ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
                    && next_b < m3_func.blocks@.len()
                    && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                    && spec_all_constraints_hold(
                        func.blocks@[next_b].nodes@,
                        func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                    && spec_mask_subset(m3_func.blocks@[next_b].entry_untouched_regions, cur_untouched)
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        m3_func.blocks@[next_b].entry_untouched_regions, next_env, s1_pre, s1_post,
                    )
                    && spec_untouched_mem_holds(
                        func.blocks@[next_b].nodes@, func.regions@,
                        m3_func.blocks@[next_b].entry_untouched_regions, next_env, s2_pre, s2_post,
                    )
                    && #[trigger] rel_matches(
                        spec_m3_block_entry_rel(*func, func.blocks@[next_b], m3_func.blocks@[next_b], next_env),
                        param_env1, s1_post,
                    )
                    && rel_matches(
                        spec_m3_block_entry_rel(*func, func.blocks@[next_b], m3_func.blocks@[next_b], next_env),
                        param_env2, s2_post,
                    )
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post))
        ),
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let Some(ref le) = rc.loop_edge else { return false; };
    let Some(rdi_hint) = rc.rdi_hint else { return false; };
    let Some(ref dst_mc) = rc.dst_mem else { return false; };
    let Some(rsi_hint) = rc.rsi_hint else { return false; };
    let Some(ref src_mc) = rc.src_mem else { return false; };

    if !check_no_param_ov_on_pub_range_regions_exec(overrides, *ov_len, pub_ranges, *pr_len) {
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

    let aw_rcx = read_reg_abs_exec(&core.regs, 1, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rcx, Width::W64, rc.rcx_hint) {
        return false;
    }
    let arm_ne = Constraint::Ne { a: rc.rcx_hint.node, b: rc.zero_node };
    let empty_hyps: &[Constraint] = &[];
    if !check_hyp_list_valid(
        nodes, num_vars, steps, Some(arm_ne), empty_hyps,
        rc.body_hyps, rc.body_hyp_sources, rc.body_steps,
    ) {
        return false;
    }
    let wb_u64 = width.byte_len() as u64;
    let aw_rdi = read_reg_abs_exec(&core.regs, 7, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, rc.body_steps, aw_rdi, Width::W64, rdi_hint) {
        return false;
    }
    if (dst_mc.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(rc.body_steps, dst_mc.addr_eq_step, rdi_hint.node, dst_mc.addr_node)
    {
        return false;
    }
    if !check_node_is_offset64(
        nodes, num_vars, rc.body_steps, rdi_hint.node, wb_u64,
        rc.new_rdi_raw_node, rc.new_rdi_node, rc.new_rdi_eq_step,
    ) {
        return false;
    }
    if !check_node_is_offset64(
        nodes, num_vars, rc.body_steps, rc.rcx_hint.node, 0u64.wrapping_sub(1u64),
        rc.new_rcx_raw_node, rc.new_rcx_node, rc.new_rcx_eq_step,
    ) {
        return false;
    }
    let aw_rsi = read_reg_abs_exec(&core.regs, 6, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, rc.body_steps, aw_rsi, Width::W64, rsi_hint) {
        return false;
    }
    if (src_mc.addr_node as usize) >= nodes.len()
        || !check_step_proves_eq(rc.body_steps, src_mc.addr_eq_step, rsi_hint.node, src_mc.addr_node)
    {
        return false;
    }
    if !check_node_is_offset64(
        nodes, num_vars, rc.body_steps, rsi_hint.node, wb_u64,
        rc.new_rsi_raw_node, rc.new_rsi_node, rc.new_rsi_eq_step,
    ) {
        return false;
    }

    proof {
        assert(spec_block_header_wf(*func, *block));
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.entry_node_len as int);
        lemma_regions_wf_monotone(func.regions@, block.entry_node_len as int, nodes@.len() as int);
    }
    let dst_ridx = dst_mc.region_idx;
    let src_ridx = src_mc.region_idx;
    if (dst_ridx as usize) >= func.regions.len() || (src_ridx as usize) >= func.regions.len() {
        return false;
    }
    if src_ridx == dst_ridx {
        return false;
    }
    let dst_reg = func.regions[dst_ridx as usize];
    let src_reg = func.regions[src_ridx as usize];
    proof {
        assert(spec_regions_wf(func.regions@, func.entry_func_node_len as int));
        assert(spec_region_wf(dst_reg, func.entry_func_node_len as int));
        assert(spec_region_wf(src_reg, func.entry_func_node_len as int));
    }
    if !region_is_writable_exec(dst_reg.kind) || dst_reg.is_dma || dst_reg.is_sink {
        return false;
    }
    if src_reg.is_dma || !region_uses_overrides_exec(src_reg.kind) {
        return false;
    }
    if !check_region_has_no_param_ov_exec(overrides, *ov_len, src_ridx) {
        return false;
    }
    let RegionDefault::StridedSecretRanges { stride, num_ranges, ranges } = dst_reg.default_class else {
        return false;
    };
    if stride == 0 || num_ranges > 8 || !check_secret_ranges_wf(stride, num_ranges, ranges) {
        return false;
    }
    if (sc.start_off % stride) != 0 || sc.win_lo >= sc.win_hi || sc.win_hi > stride {
        return false;
    }
    if ((sc.win_hi - sc.win_lo) as u64) < wb_u64 {
        return false;
    }
    if sc.src_win_lo > u64::MAX - ((sc.win_hi - sc.win_lo) as u64) {
        return false;
    }
    if !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps, width, dst_mc)
        || !check_mem_access_in_bounds(nodes, num_vars, func.regions, rdata_base, rdata, rc.body_steps, width, src_mc)
    {
        return false;
    }

    if (sc.slot_base_node as usize) >= nodes.len()
        || (sc.rel_off_node as usize) >= nodes.len()
        || (sc.win_lo_const_node as usize) >= nodes.len()
        || (sc.rel_end_node as usize) >= nodes.len()
        || (sc.win_hi_const_node as usize) >= nodes.len()
        || (sc.dst_off_add_node as usize) >= nodes.len()
        || (sc.src_delta_const_node as usize) >= nodes.len()
        || (sc.src_align_add_node as usize) >= nodes.len()
    {
        return false;
    }
    if !sym_node_eq(nodes[sc.win_lo_const_node as usize], SymNode::Const(sc.win_lo as u64))
        || !sym_node_eq(nodes[sc.win_hi_const_node as usize], SymNode::Const(sc.win_hi as u64))
    {
        return false;
    }
    if !check_nodes_ule_exec(nodes, rc.body_steps, sc.rel_lo_ule_step, sc.win_lo_const_node, sc.rel_off_node)
        || !check_no_ovf_add_const64_exec(nodes, num_vars, rc.body_steps, sc.rel_off_node, wb_u64, sc.rel_end_node, sc.rel_end_no_ovf_step)
        || !check_nodes_ule_exec(nodes, rc.body_steps, sc.rel_hi_ule_step, sc.rel_end_node, sc.win_hi_const_node)
    {
        return false;
    }

    let (wipe_lo, wipe_hi): (u64, u64) = match sc.slot_cert {
        Some(ss) => {
            if ss.stride != stride || ss.start_off != sc.start_off || ss.field_off != 0 {
                return false;
            }
            if !check_stride_slot_at_off_node(nodes, num_vars, rc.body_steps, sc.slot_base_node, 0, ss) {
                return false;
            }
            proof {
                assert((ss.max_count as u128) * (ss.stride as u128) <= 0xffff_ffffu128 * 0xffff_ffffu128)
                    by (nonlinear_arith)
                    requires ss.max_count <= 0xffff_ffffu32, ss.stride <= 0xffff_ffffu32;
            }
            (
                sc.start_off as u64,
                (sc.start_off as u64) + ((ss.max_count as u64) * (ss.stride as u64)),
            )
        }
        None => {
            if !sym_node_eq(nodes[sc.slot_base_node as usize], SymNode::Const(sc.start_off as u64)) {
                return false;
            }
            (
                (sc.start_off as u64) + (sc.win_lo as u64),
                (sc.start_off as u64) + (sc.win_hi as u64),
            )
        }
    };
    if sc.slot_cert.is_none() && sc.start_off == 0 {
        if !check_mc_off_eq_node_exec(nodes, num_vars, rc.body_steps, dst_reg, dst_mc, sc.rel_off_node, sc.dst_off_eq_step) {
            return false;
        }
    } else {
        if !check_no_ovf_add64_exec(
            nodes, num_vars, rc.body_steps,
            sc.slot_base_node, sc.rel_off_node, sc.dst_off_add_node, sc.dst_off_no_ovf_step,
        ) || !check_mc_off_eq_node_exec(
            nodes, num_vars, rc.body_steps, dst_reg, dst_mc, sc.dst_off_add_node, sc.dst_off_eq_step,
        ) {
            return false;
        }
    }

    let win_lo_u64 = sc.win_lo as u64;
    if sc.src_win_lo == win_lo_u64 {
        if !check_mc_off_eq_node_exec(nodes, num_vars, rc.body_steps, src_reg, src_mc, sc.rel_off_node, sc.src_align_eq_step) {
            return false;
        }
    } else if sc.src_win_lo > win_lo_u64 {
        let delta = sc.src_win_lo - win_lo_u64;
        if !sym_node_eq(nodes[sc.src_delta_const_node as usize], SymNode::Const(delta))
            || !check_no_ovf_add64_exec(
                nodes, num_vars, rc.body_steps,
                sc.rel_off_node, sc.src_delta_const_node, sc.src_align_add_node, sc.src_align_no_ovf_step,
            )
            || !check_mc_off_eq_node_exec(
                nodes, num_vars, rc.body_steps, src_reg, src_mc, sc.src_align_add_node, sc.src_align_eq_step,
            )
        {
            return false;
        }
    } else {
        let delta = win_lo_u64 - sc.src_win_lo;
        if !sym_node_eq(nodes[sc.src_delta_const_node as usize], SymNode::Const(delta)) {
            return false;
        }
        match src_mc.const_off {
            Some(c_src) => {
                if (c_src as u64) > u64::MAX - delta {
                    return false;
                }
                let Some(rv) = check_node_proves_const_exec(nodes, rc.body_steps, sc.src_align_eq_step, sc.rel_off_node) else {
                    return false;
                };
                if rv != (c_src as u64) + delta {
                    return false;
                }
            }
            None => {
                if (src_mc.off_node as usize) >= nodes.len() {
                    return false;
                }
                if !check_node_sum64_exec(
                    nodes, num_vars, rc.body_steps,
                    src_reg.base_node, src_mc.off_node, src_mc.off_add_node, src_mc.addr_node, src_mc.off_eq_step,
                ) || !check_no_ovf_add64_exec(
                    nodes, num_vars, rc.body_steps,
                    src_mc.off_node, sc.src_delta_const_node, sc.src_align_add_node, sc.src_align_no_ovf_step,
                ) || !check_step_proves_eq(rc.body_steps, sc.src_align_eq_step, sc.src_align_add_node, sc.rel_off_node) {
                    return false;
                }
            }
        }
    }

    if !check_strided_copy_coverage_exec(
        nodes, pub_ranges, *pr_len, src_ridx, sc.win_lo, sc.win_hi, sc.src_win_lo, num_ranges, ranges,
    ) {
        return false;
    }
    if !check_strided_copy_disjoint_invs_exec(func.region_invs, dst_ridx, wipe_lo, wipe_hi) {
        return false;
    }

    let ghost orig_core = *core;
    let ghost orig_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost orig_prs = pub_ranges@.subrange(0, *pr_len as int);

    wipe_region_subrange_exec(
        overrides, ov_len, dst_ridx, wipe_lo, wipe_hi, Ghost(func.regions@), Ghost(nodes@.len() as int),
    );
    drop_pub_ranges_on_region_exec(
        pub_ranges, pr_len, dst_ridx, Ghost(nodes@), Ghost(func.regions@), Ghost(*cur_var),
    );
    if !check_no_param_ov_on_pub_range_regions_exec(overrides, *ov_len, pub_ranges, *pr_len) {
        return false;
    }

    let curr_rip = core.rip;
    let aw_new_rsi = word_from_node_abs(rc.new_rsi_node, nodes.len());
    write_reg_abs_exec(&mut core.regs, 6, Width::W64, true, aw_new_rsi, Ghost(nodes@.len() as int));
    let aw_new_rdi = word_from_node_abs(rc.new_rdi_node, nodes.len());
    write_reg_abs_exec(&mut core.regs, 7, Width::W64, true, aw_new_rdi, Ghost(nodes@.len() as int));
    let aw_new_rcx = word_from_node_abs(rc.new_rcx_node, nodes.len());
    write_reg_abs_exec(&mut core.regs, 1, Width::W64, true, aw_new_rcx, Ghost(nodes@.len() as int));
    core.rip = curr_rip;

    if !check_m3_edge_cert(
        func, Some(m3_func), rdata_base, rdata, nodes, num_vars, rc.body_steps,
        None, empty_hyps, core, overrides, *ov_len, pub_ranges, *pr_len, le, edge2_ranges, &[],
    ) {
        return false;
    }
    if !check_mask_subset_exec(
        m3_func.blocks[le.target_block as usize].entry_untouched_regions,
        clear_region_bit_exec(cur_untouched, dst_mc.region_idx as usize),
    ) {
        return false;
    }

    proof {
        reveal(spec_step_inst_ct);
        reveal(spec_step_rep_ct);
        reveal(spec_word_to_public);
        reveal(spec_read_reg_rel);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let post_ovs = overrides@.subrange(0, *ov_len as int);
        let post_prs = pub_ranges@.subrange(0, *pr_len as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, nodes@,
        );
        assert forall|oi: int, pi: int|
            0 <= oi < orig_ovs.len() && 0 <= pi < orig_prs.len()
                && (#[trigger] orig_ovs[oi]).region_idx == (#[trigger] orig_prs[pi]).region_idx
            implies (match orig_ovs[oi].val { AbsByte::Param(_) | AbsByte::CallerXmm(_) => false, _ => true })
        by {
            if let Some(ab) = spec_lookup_override_opt(orig_ovs, orig_prs[pi].region_idx, orig_ovs[oi].off as int) {
                assert(spec_overrides_wf(orig_ovs, func.regions@.len() as int, nodes@.len() as int));
            }
        };

        assert forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, orig_prs, env,
                spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env),
            )]
            env.vars.len() == (block.num_vars as nat)
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
                spec_step_inst_ct(
                    inst, inst_len,
                    spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_base),
                ).is_some()
            })
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            lemma_eval_const_node(nodes@, rc.zero_node as nat, 0u64, env);
            assert(spec_eval_constraint(nodes@, arm_ne, env));
            assert(spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, env));
            lemma_eval_const_node(nodes@, sc.win_lo_const_node as nat, sc.win_lo as u64, env);
            lemma_eval_const_node(nodes@, sc.win_hi_const_node as nat, sc.win_hi as u64, env);
            let _ = spec_instantiate_word(nodes@, aw_rcx, env);
            let _ = spec_instantiate_word(nodes@, aw_rdi, env);
            let _ = spec_instantiate_word(nodes@, aw_rsi, env);
            assert(spec_mem_access_valid(nodes@, func.regions@, width, *dst_mc, env));
            assert(spec_mem_access_valid(nodes@, func.regions@, width, *src_mc, env));
            let _ = spec_eval_node(nodes@, sc.rel_off_node as nat, env);
            let _ = spec_eval_node(nodes@, sc.rel_end_node as nat, env);
            let _ = spec_eval_node(nodes@, sc.dst_off_add_node as nat, env);
            let _ = spec_eval_node(nodes@, dst_mc.addr_node as nat, env);
            let _ = spec_eval_node(nodes@, src_mc.addr_node as nat, env);
            if sc.src_win_lo != (sc.win_lo as u64) {
                let delta_s: u64 = if sc.src_win_lo > (sc.win_lo as u64) {
                    (sc.src_win_lo - (sc.win_lo as u64)) as u64
                } else {
                    ((sc.win_lo as u64) - sc.src_win_lo) as u64
                };
                lemma_eval_const_node(nodes@, sc.src_delta_const_node as nat, delta_s, env);
                let _ = spec_eval_node(nodes@, sc.src_align_add_node as nat, env);
                if sc.src_win_lo < (sc.win_lo as u64) && src_mc.const_off.is_none() {
                    let _ = spec_eval_node(nodes@, src_mc.off_node as nat, env);
                    if sc.src_align_add_node != sc.rel_off_node {
                        if let Some(aeq) = sc.src_align_eq_step {
                            assert(spec_eval_constraint(nodes@, rc.body_steps@[aeq as int].out, env));
                        }
                    }
                }
            }
            if sc.slot_cert.is_none() {
                lemma_eval_const_node(nodes@, sc.slot_base_node as nat, sc.start_off as u64, env);
                assert(0int * (stride as int) == (spec_eval_node(nodes@, sc.slot_base_node as nat, env) as int) - (sc.start_off as int));
            }
            let _ = lemma_strided_copy_env_step_is_some(
                *func, *block, rdata_base, rdata@, inst, inst_len, width, *rc, *sc,
                orig_core, orig_ovs, orig_prs, aw_rcx, aw_rdi, aw_rsi, arm_ne,
                src_ridx, dst_ridx, stride, num_ranges, ranges, wipe_lo, wipe_hi, env,
            );
        };

        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_post: SpecConcreteState, s2_post: SpecConcreteState|
            #![trigger
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env))).unwrap(), param_env1, s1_post),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env))).unwrap(), param_env2, s2_post)
            ]
            env.vars.len() == (block.num_vars as nat)
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                && ({
                    let rel_base = spec_instantiate_rel(
                        nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env,
                    );
                    let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_base);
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
                && next_b < m3_func.blocks@.len()
                && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                && spec_all_constraints_hold(
                    func.blocks@[next_b].nodes@,
                    func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                    next_env,
                )
                && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                && spec_mask_subset(m3_func.blocks@[next_b].entry_untouched_regions, cur_untouched)
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    m3_func.blocks@[next_b].entry_untouched_regions, next_env, s1_pre, s1_post,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[next_b].nodes@, func.regions@,
                    m3_func.blocks@[next_b].entry_untouched_regions, next_env, s2_pre, s2_post,
                )
                && #[trigger] rel_matches(
                    spec_m3_block_entry_rel(*func, func.blocks@[next_b], m3_func.blocks@[next_b], next_env),
                    param_env1, s1_post,
                )
                && rel_matches(
                    spec_m3_block_entry_rel(*func, func.blocks@[next_b], m3_func.blocks@[next_b], next_env),
                    param_env2, s2_post,
                )
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            lemma_eval_const_node(nodes@, rc.zero_node as nat, 0u64, env);
            assert(spec_eval_constraint(nodes@, arm_ne, env));
            assert(spec_steps_hold_prefix(nodes@, rc.body_steps@, rc.body_steps@.len() as int, env));
            lemma_eval_const_node(nodes@, sc.win_lo_const_node as nat, sc.win_lo as u64, env);
            lemma_eval_const_node(nodes@, sc.win_hi_const_node as nat, sc.win_hi as u64, env);
            let _ = spec_instantiate_word(nodes@, aw_rcx, env);
            let _ = spec_instantiate_word(nodes@, aw_rdi, env);
            let _ = spec_instantiate_word(nodes@, aw_rsi, env);
            assert(spec_mem_access_valid(nodes@, func.regions@, width, *dst_mc, env));
            assert(spec_mem_access_valid(nodes@, func.regions@, width, *src_mc, env));
            let _ = spec_eval_node(nodes@, sc.rel_off_node as nat, env);
            let _ = spec_eval_node(nodes@, sc.rel_end_node as nat, env);
            let _ = spec_eval_node(nodes@, sc.dst_off_add_node as nat, env);
            let _ = spec_eval_node(nodes@, dst_mc.addr_node as nat, env);
            let _ = spec_eval_node(nodes@, src_mc.addr_node as nat, env);
            if sc.src_win_lo != (sc.win_lo as u64) {
                let delta_s: u64 = if sc.src_win_lo > (sc.win_lo as u64) {
                    (sc.src_win_lo - (sc.win_lo as u64)) as u64
                } else {
                    ((sc.win_lo as u64) - sc.src_win_lo) as u64
                };
                lemma_eval_const_node(nodes@, sc.src_delta_const_node as nat, delta_s, env);
                let _ = spec_eval_node(nodes@, sc.src_align_add_node as nat, env);
                if sc.src_win_lo < (sc.win_lo as u64) && src_mc.const_off.is_none() {
                    let _ = spec_eval_node(nodes@, src_mc.off_node as nat, env);
                    if sc.src_align_add_node != sc.rel_off_node {
                        if let Some(aeq) = sc.src_align_eq_step {
                            assert(spec_eval_constraint(nodes@, rc.body_steps@[aeq as int].out, env));
                        }
                    }
                }
            }
            if sc.slot_cert.is_none() {
                lemma_eval_const_node(nodes@, sc.slot_base_node as nat, sc.start_off as u64, env);
                assert(0int * (stride as int) == (spec_eval_node(nodes@, sc.slot_base_node as nat, env) as int) - (sc.start_off as int));
            }
            let (slot_q, rel_off, dst_off, src_off, rsi_ea, rdi_ea) = lemma_strided_copy_env_step_is_some(
                *func, *block, rdata_base, rdata@, inst, inst_len, width, *rc, *sc,
                orig_core, orig_ovs, orig_prs, aw_rcx, aw_rdi, aw_rsi, arm_ne,
                src_ridx, dst_ridx, stride, num_ranges, ranges, wipe_lo, wipe_hi, env,
            );
            let rel_pre = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
            let rel_w_pre = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_pre);
            let rel_w_step = spec_step_inst_ct(inst, inst_len, rel_w_pre).unwrap();
            let e_post_m3 = spec_sync_rw_pub_mem(env, rel_w_step.mem);
            let rel_body_m3 = spec_instantiate_rel(nodes@, func.regions@, core.regs@, core.flags, core.rip, post_ovs, e_post_m3);
            let rel_w_body_m3 = spec_with_pub_ranges(nodes@, func.regions@, post_prs, e_post_m3, rel_body_m3);

            assert(e_post_m3.vars == env.vars && e_post_m3.pub_mem == env.pub_mem);
            lemma_m3_regions_env_valid_same_sym(nodes@, func.regions@, rdata_base, rdata@, env, e_post_m3);
            assert(rel_w_body_m3.mem_readable =~= rel_w_pre.mem_readable) by {
                assert forall|a: u64| true implies (
                    rel_w_body_m3.mem_readable[a] == rel_w_pre.mem_readable[a]
                ) by {
                    lemma_all_u64_contains(a);
                    assert forall|ra: int| 0 <= ra < func.regions@.len() implies (
                        spec_region_base(nodes@, #[trigger] func.regions@[ra], e_post_m3)
                            == spec_region_base(nodes@, func.regions@[ra], env)
                        && spec_region_len(nodes@, func.regions@[ra], e_post_m3)
                            == spec_region_len(nodes@, func.regions@[ra], env)
                    ) by {
                        lemma_eval_node_same_sym(nodes@, func.regions@[ra].base_node as nat, e_post_m3, env);
                        lemma_eval_node_same_sym(nodes@, func.regions@[ra].len_node as nat, e_post_m3, env);
                    };
                };
            };
            lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), e_post_m3, env);
            lemma_constraints_and_steps_same_sym(nodes@, Seq::empty(), rc.body_steps@, e_post_m3, env);
            lemma_regions_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, nodes@,
                func.regions@, rdata_base, rdata@, e_post_m3, env,
            );
            lemma_strided_copy_post_mem_matches(
                nodes@, func.regions@, rdata_base, rdata@,
                orig_core.regs@, orig_core.flags, orig_core.rip,
                orig_ovs, orig_prs, post_prs, post_ovs, *core,
                inst, inst_len, width, src_ridx, dst_ridx, stride, num_ranges, ranges,
                slot_q, sc.start_off, rel_off, sc.win_lo as int, sc.win_hi as int,
                sc.src_win_lo as int, src_off, dst_off, wipe_lo, wipe_hi, rsi_ea, rdi_ea,
                ext, env, e_post_m3, rel_pre, rel_w_pre, rel_w_step, rel_body_m3, rel_w_body_m3,
                param_env1, param_env2, s1_pre, s2_pre, s1_post, s2_post,
            );

            assert(rel_body_m3.regs =~= rel_w_step.regs) by {
                let _ = spec_instantiate_word(nodes@, aw_rcx, env);
                let _ = spec_instantiate_word(nodes@, aw_rdi, env);
                let _ = spec_instantiate_word(nodes@, aw_rsi, env);
                let rsi_v = spec_eval_node(nodes@, rsi_hint.node as nat, env);
                let rdi_v = spec_eval_node(nodes@, rdi_hint.node as nat, env);
                let rcx_v = spec_eval_node(nodes@, rc.rcx_hint.node as nat, env);
                assert(spec_instantiate_regs(nodes@, orig_core.regs@, e_post_m3) =~= spec_instantiate_regs(nodes@, orig_core.regs@, env)) by {
                    assert forall|i: int| 0 <= i < 128 implies
                        spec_instantiate_regs(nodes@, orig_core.regs@, e_post_m3)[i]
                            == spec_instantiate_regs(nodes@, orig_core.regs@, env)[i]
                    by {
                        if let AbsByte::PubExpr { node, .. } = orig_core.regs@[i] {
                            lemma_eval_node_same_sym(nodes@, node as nat, e_post_m3, env);
                        }
                    };
                };
                assert(spec_read_reg_rel(rel_w_pre.regs, 6u8, Width::W64, true) == spec_instantiate_word(nodes@, aw_rsi, env));
                assert(spec_read_reg_rel(rel_w_pre.regs, 7u8, Width::W64, true) == spec_instantiate_word(nodes@, aw_rdi, env));
                assert(spec_read_reg_rel(rel_w_pre.regs, 1u8, Width::W64, true) == spec_instantiate_word(nodes@, aw_rcx, env));
                assert(spec_word_to_public(spec_read_reg_rel(rel_w_pre.regs, 6u8, Width::W64, true), Width::W64) == Some(rsi_v));
                assert(spec_word_to_public(spec_read_reg_rel(rel_w_pre.regs, 7u8, Width::W64, true), Width::W64) == Some(rdi_v));
                assert(spec_word_to_public(spec_read_reg_rel(rel_w_pre.regs, 1u8, Width::W64, true), Width::W64) == Some(rcx_v));
                assert(spec_eval_node(nodes@, rc.new_rsi_node as nat, env) == rsi_v.wrapping_add(wb_u64));
                assert(spec_eval_node(nodes@, rc.new_rdi_node as nat, env) == rdi_v.wrapping_add(wb_u64));
                assert(spec_eval_node(nodes@, rc.new_rcx_node as nat, env) == rcx_v.wrapping_add(0u64.wrapping_sub(1u64)));
                assert(rcx_v.wrapping_add(0u64.wrapping_sub(1u64)) == rcx_v.wrapping_sub(1u64)) by (bit_vector);
                lemma_eval_node_same_sym(nodes@, rc.new_rsi_node as nat, e_post_m3, env);
                lemma_eval_node_same_sym(nodes@, rc.new_rdi_node as nat, e_post_m3, env);
                lemma_eval_node_same_sym(nodes@, rc.new_rcx_node as nat, e_post_m3, env);
                let _ = spec_instantiate_word(nodes@, aw_new_rsi, e_post_m3);
                let _ = spec_instantiate_word(nodes@, aw_new_rdi, e_post_m3);
                let _ = spec_instantiate_word(nodes@, aw_new_rcx, e_post_m3);
            };
            assert forall|i: int| 0 <= i < 128 implies
                sec_byte_subsumes(#[trigger] rel_body_m3.regs[i], rel_w_step.regs[i])
            by {};
            if let AbsFlag::Sym(n) = orig_core.flags.cf { lemma_eval_node_same_sym(nodes@, n as nat, e_post_m3, env); }
            if let AbsFlag::Sym(n) = orig_core.flags.pf { lemma_eval_node_same_sym(nodes@, n as nat, e_post_m3, env); }
            if let AbsFlag::Sym(n) = orig_core.flags.af { lemma_eval_node_same_sym(nodes@, n as nat, e_post_m3, env); }
            if let AbsFlag::Sym(n) = orig_core.flags.zf { lemma_eval_node_same_sym(nodes@, n as nat, e_post_m3, env); }
            if let AbsFlag::Sym(n) = orig_core.flags.sf { lemma_eval_node_same_sym(nodes@, n as nat, e_post_m3, env); }
            if let AbsFlag::Sym(n) = orig_core.flags.of { lemma_eval_node_same_sym(nodes@, n as nat, e_post_m3, env); }
            if let AbsFlag::Sym(n) = orig_core.flags.df { lemma_eval_node_same_sym(nodes@, n as nat, e_post_m3, env); }
            if let AbsFlag::Sym(n) = orig_core.flags.if_flag { lemma_eval_node_same_sym(nodes@, n as nat, e_post_m3, env); }
            assert(rel_body_m3.flags == rel_w_step.flags);
            assert(rel_body_m3.if_flag == rel_w_step.if_flag);
            assert(rel_body_m3.rip == rel_w_step.rip);
            assert(rel_body_m3.irq_handler_rip == rel_w_step.irq_handler_rip);
            assert(rel_body_m3.mem_readable == rel_w_step.mem_readable);
            assert(rel_body_m3.mem_writable == rel_w_step.mem_writable);
            assert(rel_body_m3.mem_sink == rel_w_step.mem_sink);
            assert(rel_body_m3.mem_dma == rel_w_step.mem_dma);
            assert(rel_w_body_m3.regs == rel_body_m3.regs && rel_w_body_m3.flags == rel_body_m3.flags);
            assert(rel_w_body_m3.if_flag == rel_body_m3.if_flag && rel_w_body_m3.rip == rel_body_m3.rip);
            assert(rel_w_body_m3.irq_handler_rip == rel_body_m3.irq_handler_rip);
            assert(rel_w_body_m3.mem_readable == rel_body_m3.mem_readable);
            assert(rel_w_body_m3.mem_writable == rel_body_m3.mem_writable);
            assert(rel_w_body_m3.mem_sink == rel_body_m3.mem_sink);
            assert(rel_w_body_m3.mem_dma == rel_body_m3.mem_dma);
            assert(rel_matches(rel_w_body_m3, param_env1, s1_post));
            assert(rel_matches(rel_w_body_m3, param_env2, s2_post));

            assert(empty_hyps@ =~= Seq::empty());
            assert(spec_all_constraints_hold(nodes@, empty_hyps@, e_post_m3));
            let env_s = spec_sync_rw_pub_mem(e_post_m3, rel_body_m3.mem);
            let nb = le.target_block as int;
            let dst = func.blocks@[nb];
            let m3_dst = m3_func.blocks@[nb];
            let nenv = spec_canonical_block_env(*func, dst, spec_subst_env(nodes@, le.var_subst@, env_s));
            lemma_rel_subsumes_matches(
                spec_eff_m3_block_entry_rel(*func, dst, Some(*m3_func), nb, nenv),
                rel_w_body_m3, param_env1, s1_post,
            );
            lemma_rel_subsumes_matches(
                spec_eff_m3_block_entry_rel(*func, dst, Some(*m3_func), nb, nenv),
                rel_w_body_m3, param_env2, s2_post,
            );

            lemma_strided_copy_preserves_invs(
                nodes@, func.regions@, func.region_invs@, rdata_base, rdata@,
                dst_ridx, wipe_lo, wipe_hi, dst_off, rdi_ea, width,
                env, e_post_m3, s1_pre, s1_post,
            );
            lemma_strided_copy_preserves_invs(
                nodes@, func.regions@, func.region_invs@, rdata_base, rdata@,
                dst_ridx, wipe_lo, wipe_hi, dst_off, rdi_ea, width,
                env, e_post_m3, s2_pre, s2_post,
            );
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, dst.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@,
                rdata_base, rdata@, e_post_m3, nenv, s1_post,
            );
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, nodes@, dst.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@,
                rdata_base, rdata@, e_post_m3, nenv, s2_post,
            );
            reveal(spec_step_obs_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_rep_obs_ct);
            lemma_m3_rep_nonzero_untouched_preserved(
                *func, Some(*m3_func), *block, rdata_base, rdata@,
                inst, inst_len, width, ext, spec_step_obs_ct(inst, inst_len, rel_w_pre), *dst_mc,
                cur_untouched, nb, env, env, nenv, rdi_ea, s1_pre, s2_pre, s1_post, s2_post,
            );
        };
    }

    true
}

/// Dispatches the non-zero arm of `check_m3_term_rep` between mixed strided-copy (`Rule B5`),
/// `PubMemRange`-source (`RepMovs`), and standard mode.
#[verifier::rlimit(60)]
pub(crate) fn check_m3_term_rep_nonzero_exec(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    is_movs: bool,
    width: Width,
    df_b: bool,
    term_pub_range_load: Option<PubRangeAccessCert>,
    term_pub_range_write: Option<PubRangeWriteCert>,
    term_rep_strided_copy: Option<M3RepStridedCopyCert>,
    rc: &RepCert<'_>,
    edge2_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_block_header_wf(*func, *block),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        block.num_vars < 65535,
        block.nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        old(core).flags.df == AbsFlag::Const(df_b),
        (is_movs && inst == (X86Inst::RepMovs { width })) || (!is_movs && inst == (X86Inst::RepStos { width })),
        (rc.zero_node as nat) < block.nodes@.len(),
        block.nodes@[rc.zero_node as int] == SymNode::Const(0),
        (rc.rcx_hint.node as nat) < block.nodes@.len(),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), func.regions@, block.nodes@.len() as int),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                    spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_step_inst_ct(
                        inst, inst_len,
                        spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        ),
                    ).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                #![trigger
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env1, s1_post),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env2, s2_post)
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(*func, *block, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                    && ({
                        let rel_base = spec_instantiate_rel(
                            block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_pre = spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        );
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                    })
                ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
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
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post))
        ),
{
    if let Some(sc) = term_rep_strided_copy {
        let Some(mf) = m3_func else { return false; };
        if !is_movs || df_b || term_pub_range_load.is_some() || term_pub_range_write.is_some() {
            return false;
        }
        let ok = check_m3_term_rep_nonzero_strided_copy_exec(
            func, mf, block, rdata_base, rdata, var_bounds, cur_var, core, overrides, ov_len,
            pub_ranges, pr_len, cur_untouched, inst, inst_len, width, &sc, rc, edge2_ranges,
        );
        proof {
            if ok {
                let mf_opt = spec_m3_func_opt_of_ref(m3_func);
                assert(mf_opt == Some(*mf));
                assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                        s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                        s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                    #![trigger
                        rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env1, s1_pre),
                        rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env2, s2_pre),
                        eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                        rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env1, s1_post),
                        rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env2, s2_post)
                    ]
                    env.vars.len() == (block.num_vars as nat)
                        && spec_env_rdata_ok(rdata_base, rdata@, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                        && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                        && spec_block_fresh_invs_ok(*func, *block, env)
                        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                        && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                        && ({
                            let rel_base = spec_instantiate_rel(
                                block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            );
                            let rel_pre = spec_with_pub_ranges(
                                block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                            );
                            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                            rel_matches(rel_pre, param_env1, s1_pre)
                                && rel_matches(rel_pre, param_env2, s2_pre)
                                && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                                && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                                && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                    == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                    == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                && rel_matches(rel_step, param_env1, s1_post)
                                && rel_matches(rel_step, param_env2, s2_post)
                        })
                    implies exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < func.blocks@.len()
                        && spec_m3_func_opt_block_lt(mf_opt, next_b)
                        && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                        && spec_all_constraints_hold(
                            func.blocks@[next_b].nodes@,
                            func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                        && spec_mask_subset(spec_eff_m3_untouched(mf_opt, next_b), cur_untouched)
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@, func.regions@,
                            spec_eff_m3_untouched(mf_opt, next_b), next_env, s1_pre, s1_post,
                        )
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@, func.regions@,
                            spec_eff_m3_untouched(mf_opt, next_b), next_env, s2_pre, s2_post,
                        )
                        && #[trigger] rel_matches(
                            spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], mf_opt, next_b, next_env),
                            param_env1, s1_post,
                        )
                        && rel_matches(
                            spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], mf_opt, next_b, next_env),
                            param_env2, s2_post,
                        )
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
                by {
                    let (nb, ne) = choose|nb: int, ne: PubEnv|
                        0 <= nb < func.blocks@.len()
                        && nb < mf.blocks@.len()
                        && ne.vars.len() >= (func.blocks@[nb].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, ne, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, ne)
                        && spec_all_constraints_hold(
                            func.blocks@[nb].nodes@,
                            func.blocks@[nb].assumptions@.subrange(0, func.blocks@[nb].num_entry_assumptions as int),
                            ne,
                        )
                        && spec_regions_env_valid(func.blocks@[nb].nodes@, func.regions@, rdata_base, rdata@, ne)
                        && spec_mask_subset(mf.blocks@[nb].entry_untouched_regions, cur_untouched)
                        && spec_untouched_mem_holds(func.blocks@[nb].nodes@, func.regions@, mf.blocks@[nb].entry_untouched_regions, ne, s1_pre, s1_post)
                        && spec_untouched_mem_holds(func.blocks@[nb].nodes@, func.regions@, mf.blocks@[nb].entry_untouched_regions, ne, s2_pre, s2_post)
                        && #[trigger] rel_matches(spec_m3_block_entry_rel(*func, func.blocks@[nb], mf.blocks@[nb], ne), param_env1, s1_post)
                        && rel_matches(spec_m3_block_entry_rel(*func, func.blocks@[nb], mf.blocks@[nb], ne), param_env2, s2_post)
                        && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s1_post)
                        && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s2_post);
                    assert(spec_eff_m3_untouched(mf_opt, nb) == mf.blocks@[nb].entry_untouched_regions);
                    assert(spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], mf_opt, nb, ne)
                        == spec_m3_block_entry_rel(*func, func.blocks@[nb], mf.blocks@[nb], ne));
                };
                assert forall|nb: int| 0 <= nb < mf.blocks@.len() implies
                    spec_m3_func_opt_block_lt(mf_opt, nb)
                    && #[trigger] spec_eff_m3_untouched(mf_opt, nb) == mf.blocks@[nb].entry_untouched_regions
                    && (forall|ne: PubEnv| #[trigger] spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], mf_opt, nb, ne)
                        == spec_m3_block_entry_rel(*func, func.blocks@[nb], mf.blocks@[nb], ne))
                by {};

            }
        }
        return ok;
    }
    match term_pub_range_load {
        Some(prac) => {
            let Some(mf) = m3_func else { return false; };
            if !is_movs || df_b {
                return false;
            }
            let ok = check_m3_term_rep_nonzero_pub_src_exec(
                func, mf, block, rdata_base, rdata, var_bounds, cur_var, core, overrides, ov_len,
                pub_ranges, pr_len, cur_untouched, inst, inst_len, width, prac, term_pub_range_write, rc, edge2_ranges,
            );
            proof {
                if ok {
                    let mf_opt = spec_m3_func_opt_of_ref(m3_func);
                    assert(mf_opt == Some(*mf));
                assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                        s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                        s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                    #![trigger
                        rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env1, s1_pre),
                        rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env2, s2_pre),
                        eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                        rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env1, s1_post),
                        rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env2, s2_post)
                    ]
                    env.vars.len() == (block.num_vars as nat)
                        && spec_env_rdata_ok(rdata_base, rdata@, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                        && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                        && spec_block_fresh_invs_ok(*func, *block, env)
                        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                        && spec_eval_node(block.nodes@, rc.rcx_hint.node as nat, env) != 0u64
                        && ({
                            let rel_base = spec_instantiate_rel(
                                block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                                old(overrides)@.subrange(0, *old(ov_len) as int), env,
                            );
                            let rel_pre = spec_with_pub_ranges(
                                block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                            );
                            let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                            rel_matches(rel_pre, param_env1, s1_pre)
                                && rel_matches(rel_pre, param_env2, s2_pre)
                                && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                                && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                                && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                    == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                    == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                                && rel_matches(rel_step, param_env1, s1_post)
                                && rel_matches(rel_step, param_env2, s2_post)
                        })
                    implies exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < func.blocks@.len()
                        && spec_m3_func_opt_block_lt(mf_opt, next_b)
                        && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                        && spec_all_constraints_hold(
                            func.blocks@[next_b].nodes@,
                            func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata@, next_env)
                        && spec_mask_subset(spec_eff_m3_untouched(mf_opt, next_b), cur_untouched)
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@, func.regions@,
                            spec_eff_m3_untouched(mf_opt, next_b), next_env, s1_pre, s1_post,
                        )
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@, func.regions@,
                            spec_eff_m3_untouched(mf_opt, next_b), next_env, s2_pre, s2_post,
                        )
                        && #[trigger] rel_matches(
                            spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], mf_opt, next_b, next_env),
                            param_env1, s1_post,
                        )
                        && rel_matches(
                            spec_eff_m3_block_entry_rel(*func, func.blocks@[next_b], mf_opt, next_b, next_env),
                            param_env2, s2_post,
                        )
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_post)
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post)
                by {
                    let (nb, ne) = choose|nb: int, ne: PubEnv|
                        0 <= nb < func.blocks@.len()
                        && nb < mf.blocks@.len()
                        && ne.vars.len() >= (func.blocks@[nb].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, ne, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, ne)
                        && spec_all_constraints_hold(
                            func.blocks@[nb].nodes@,
                            func.blocks@[nb].assumptions@.subrange(0, func.blocks@[nb].num_entry_assumptions as int),
                            ne,
                        )
                        && spec_regions_env_valid(func.blocks@[nb].nodes@, func.regions@, rdata_base, rdata@, ne)
                        && spec_mask_subset(mf.blocks@[nb].entry_untouched_regions, cur_untouched)
                        && spec_untouched_mem_holds(func.blocks@[nb].nodes@, func.regions@, mf.blocks@[nb].entry_untouched_regions, ne, s1_pre, s1_post)
                        && spec_untouched_mem_holds(func.blocks@[nb].nodes@, func.regions@, mf.blocks@[nb].entry_untouched_regions, ne, s2_pre, s2_post)
                        && #[trigger] rel_matches(spec_m3_block_entry_rel(*func, func.blocks@[nb], mf.blocks@[nb], ne), param_env1, s1_post)
                        && rel_matches(spec_m3_block_entry_rel(*func, func.blocks@[nb], mf.blocks@[nb], ne), param_env2, s2_post)
                        && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s1_post)
                        && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s2_post);
                    assert(spec_eff_m3_untouched(mf_opt, nb) == mf.blocks@[nb].entry_untouched_regions);
                    assert(spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], mf_opt, nb, ne)
                        == spec_m3_block_entry_rel(*func, func.blocks@[nb], mf.blocks@[nb], ne));
                };
                assert forall|nb: int| 0 <= nb < mf.blocks@.len() implies
                    spec_m3_func_opt_block_lt(mf_opt, nb)
                    && #[trigger] spec_eff_m3_untouched(mf_opt, nb) == mf.blocks@[nb].entry_untouched_regions
                    && (forall|ne: PubEnv| #[trigger] spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], mf_opt, nb, ne)
                        == spec_m3_block_entry_rel(*func, func.blocks@[nb], mf.blocks@[nb], ne))
                by {};

                }
            }
            ok
        }
        None => check_m3_term_rep_nonzero_std_exec(
            func, m3_func, block, rdata_base, rdata, var_bounds, cur_var, core, overrides, ov_len,
            pub_ranges, pr_len, cur_untouched, inst, inst_len, is_movs, width, df_b, term_pub_range_write, rc, edge2_ranges,
        ),
    }
}

/// Checks `RepMovs` / `RepStos` terminator in M3 (using a 3-block proxy when `PubMemRange`s are empty,
/// and preserving surviving ranges outside `[RDI, RDI+w)` on the general path).
#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
pub(crate) fn check_m3_term_rep(
    func: &FuncCert<'_>,
    m3_func: Option<&M3FuncCert<'_>>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    cur_var: &mut u16,
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    pub_ranges: &mut [PubMemRange; MAX_PUB_RANGES],
    pr_len: &mut usize,
    cur_untouched: u64,
    inst: X86Inst,
    inst_len: u64,
    term_pub_range_load: Option<PubRangeAccessCert>,
    term_pub_range_write: Option<PubRangeWriteCert>,
    term_rep_strided_copy: Option<M3RepStridedCopyCert>,
    rc: &RepCert<'_>,
    edge_ranges: &[M3EdgeRangeMap],
    edge2_ranges: &[M3EdgeRangeMap],
) -> (ok: bool)
    requires
        !func.uses_simd,
        spec_func_wf(*func, rdata_base, rdata@),
        spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
        spec_block_header_wf(*func, *block),
        spec_untouched_mask_wf(cur_untouched, func.regions@),
        block.num_vars < 65535,
        block.nodes@.len() <= MAX_BLOCK_NODES,
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, block.nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(pr_len) <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(old(pub_ranges)@.subrange(0, *old(pr_len) as int), func.regions@, block.nodes@.len() as int),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        final(pub_ranges)@.len() == MAX_PUB_RANGES,
        ok ==> (
            (forall|env: PubEnv|
                #![trigger spec_with_pub_ranges(
                    block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env,
                    spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    ),
                )]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(*func, *block, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_base = spec_instantiate_rel(
                        block.nodes@, func.regions@,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_step_inst_ct(
                        inst, inst_len,
                        spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        ),
                    ).is_some()
                }))
            && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                    s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                    s1_post: SpecConcreteState, s2_post: SpecConcreteState|
                #![trigger
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env1, s1_pre),
                    rel_matches(spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env)), param_env2, s2_pre),
                    eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env1, s1_post),
                    rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, spec_instantiate_rel(block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip, old(overrides)@.subrange(0, *old(ov_len) as int), env))).unwrap(), param_env2, s2_post)
                ]
                env.vars.len() == (block.num_vars as nat)
                    && spec_env_rdata_ok(rdata_base, rdata@, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                    && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                    && spec_block_fresh_invs_ok(*func, *block, env)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                    && ({
                        let rel_base = spec_instantiate_rel(
                            block.nodes@, func.regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_pre = spec_with_pub_ranges(
                            block.nodes@, func.regions@, old(pub_ranges)@.subrange(0, *old(pr_len) as int), env, rel_base,
                        );
                        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
                        rel_matches(rel_pre, param_env1, s1_pre)
                            && rel_matches(rel_pre, param_env2, s2_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1_pre)
                            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2_pre)
                            && eval_inst_ext_spec(inst, inst_len, ext, s1_pre)
                                == Some((s1_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && eval_inst_ext_spec(inst, inst_len, ext, s2_pre)
                                == Some((s2_post, spec_step_obs_ct(inst, inst_len, rel_pre)))
                            && rel_matches(rel_step, param_env1, s1_post)
                            && rel_matches(rel_step, param_env2, s2_post)
                    })
                ==> exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < func.blocks@.len()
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
                    && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_post))
        ),
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let steps = block.steps;
    let (is_movs, width) = match inst {
        X86Inst::RepMovs { width } => (true, width),
        X86Inst::RepStos { width } => (false, width),
        _ => return false,
    };
    let df_b = match core.flags.df {
        AbsFlag::Const(b) => b,
        _ => return false,
    };
    if term_pub_range_load.is_some() && (!is_movs || df_b) {
        return false;
    }
    if term_pub_range_write.is_some() && df_b {
        return false;
    }
    if term_rep_strided_copy.is_some()
        && (!is_movs || df_b || term_pub_range_load.is_some() || term_pub_range_write.is_some())
    {
        return false;
    }
    let curr_rip = core.rip;
    let fallthrough = curr_rip.wrapping_add(inst_len);
    let ghost orig_core = *core;
    let ghost orig_ovs = overrides@.subrange(0, *ov_len as int);
    let ghost orig_prs = pub_ranges@.subrange(0, *pr_len as int);

    // General path: verify both `rcx == 0` arm (`done_edge`) and `rcx != 0` arm (`loop_edge`) preserving `pub_ranges`.
    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@,
            func.func_nodes@.subrange(0, func.entry_func_node_len as int),
            func.precond_steps@, nodes@,
        );
    }
    let aw_rcx = read_reg_abs_exec(&core.regs, 1, Width::W64, true, Ghost(nodes@.len() as int));
    if !check_word_pub_masked(nodes, num_vars, steps, aw_rcx, Width::W64, rc.rcx_hint) {
        return false;
    }
    if (rc.zero_node as usize) >= nodes.len() || !sym_node_eq(nodes[rc.zero_node as usize], SymNode::Const(0)) {
        return false;
    }
    let rcx_const = check_step_proves_const(nodes, steps, None, rc.rcx_hint.node);
    let empty_hyps: &[Constraint] = &[];
    let can_be_zero = match rcx_const {
        Some(c) => c == 0,
        None => true,
    };
    if can_be_zero {
        let Some(ref de) = rc.done_edge else { return false; };
        let done_core = SymCoreState { rip: fallthrough, ..*core };
        let arm_eq = Constraint::Eq { a: rc.rcx_hint.node, b: rc.zero_node };
        if !check_m3_edge_cert(
            func, m3_func, rdata_base, rdata, nodes, num_vars, steps,
            Some(arm_eq), empty_hyps, &done_core, overrides, *ov_len, pub_ranges, *pr_len, de, edge_ranges, &[],
        ) {
            return false;
        }
        if !check_mask_subset_exec(
            m3_block_or_empty(m3_func, de.target_block as usize).entry_untouched_regions,
            cur_untouched,
        ) {
            return false;
        }
    }
    let can_be_nonzero = match rcx_const {
        Some(c) => c != 0,
        None => true,
    };
    if can_be_nonzero {
        if !check_m3_term_rep_nonzero_exec(
            func, m3_func, block, rdata_base, rdata, var_bounds, cur_var, core, overrides, ov_len,
            pub_ranges, pr_len, cur_untouched, inst, inst_len, is_movs, width, df_b,
            term_pub_range_load, term_pub_range_write, term_rep_strided_copy, rc, edge2_ranges,
        ) {
            return false;
        }
    }

    proof {
        reveal(spec_step_inst_ct);
        reveal(spec_step_rep_ct);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        assert forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                nodes@, func.regions@, orig_prs, env,
                spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env),
            )]
            env.vars.len() == (block.num_vars as nat)
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
            implies ({
                let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
                spec_step_inst_ct(
                    inst, inst_len,
                    spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_base),
                ).is_some()
            })
        by {
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
            let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_base);
            let _ = spec_instantiate_word(nodes@, aw_rcx, env);
            let rcx_v = spec_eval_node(nodes@, rc.rcx_hint.node as nat, env);
            assert(spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 1u8, Width::W64, true), Width::W64) == Some(rcx_v));
            if rcx_v == 0u64 {
                assert(can_be_zero);
            } else {
                assert(can_be_nonzero);
            }
        };

        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_post: SpecConcreteState, s2_post: SpecConcreteState|
            #![trigger
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(inst, inst_len, ext, s1_pre),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env))).unwrap(), param_env1, s1_post),
                rel_matches(spec_step_inst_ct(inst, inst_len, spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env))).unwrap(), param_env2, s2_post)
            ]
            env.vars.len() == (block.num_vars as nat)
                && spec_env_rdata_ok(rdata_base, rdata@, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                && spec_block_fresh_invs_ok(*func, *block, env)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                && ({
                    let rel_base = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
                    let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_base);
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
            assert(spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env));
            let _ = spec_instantiate_word(nodes@, aw_rcx, env);
            let rcx_v = spec_eval_node(nodes@, rc.rcx_hint.node as nat, env);
            if rcx_v == 0u64 {
                assert(can_be_zero);
                let de = rc.done_edge.unwrap();
                lemma_eval_const_node(nodes@, rc.zero_node as nat, 0u64, env);
                let arm_eq = Constraint::Eq { a: rc.rcx_hint.node, b: rc.zero_node };
                assert(spec_eval_constraint(nodes@, arm_eq, env));
                assert(spec_all_constraints_hold(nodes@, empty_hyps@, env));
                let rel_pre_b = spec_instantiate_rel(nodes@, func.regions@, orig_core.regs@, orig_core.flags, orig_core.rip, orig_ovs, env);
                let rel_pre = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_pre_b);
                let done_core = SymCoreState { rip: fallthrough, ..orig_core };
                let rel_done_b = spec_instantiate_rel(nodes@, func.regions@, done_core.regs@, done_core.flags, done_core.rip, orig_ovs, env);
                let rel_done = spec_with_pub_ranges(nodes@, func.regions@, orig_prs, env, rel_done_b);
                assert(rel_done_b.mem == rel_pre_b.mem);
                lemma_with_pub_ranges_same_mem(nodes@, func.regions@, orig_prs, env, rel_pre_b, rel_done_b);
                assert(rel_done == SpecRelState { rip: fallthrough, ..rel_pre });
                assert(spec_step_inst_ct(inst, inst_len, rel_pre) == Some(rel_done));
                let env_s = spec_sync_rw_pub_mem(env, rel_done_b.mem);
                let nb = de.target_block as int;
                let nenv = spec_canonical_block_env(*func, func.blocks@[nb], spec_subst_env(nodes@, de.var_subst@, env_s));
                lemma_rel_subsumes_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                    rel_done, param_env1, s1_post,
                );
                lemma_rel_subsumes_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                    rel_done, param_env2, s2_post,
                );
                reveal(spec_step_obs_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_rep_obs_ct);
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
                assert(spec_block_header_wf(*func, func.blocks@[nb]));
                lemma_region_invs_prefix_env_invariant(
                    entry_fn, func.num_func_vars as nat, nodes@, func.blocks@[nb].nodes@,
                    func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, nenv, s1_post,
                );
                lemma_region_invs_prefix_env_invariant(
                    entry_fn, func.num_func_vars as nat, nodes@, func.blocks@[nb].nodes@,
                    func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata@, env, nenv, s2_post,
                );
                assert(spec_mask_subset(spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), nb), cur_untouched));
                assert(spec_untouched_mem_holds(
                    func.blocks@[nb].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), nb), nenv, s1_pre, s1_post,
                ));
                assert(spec_untouched_mem_holds(
                    func.blocks@[nb].nodes@, func.regions@,
                    spec_eff_m3_untouched(spec_m3_func_opt_of_ref(m3_func), nb), nenv, s2_pre, s2_post,
                ));
                assert(rel_matches(
                    spec_eff_m3_block_entry_rel(*func, func.blocks@[nb], spec_m3_func_opt_of_ref(m3_func), nb, nenv),
                    param_env1, s1_post,
                ));
            } else {
                assert(can_be_nonzero);
            }
        };
    }
    true
}


#[verifier::rlimit(40)]
proof fn lemma_sync_rw_pub_mem_eq_rel_two_mems(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    regs: Seq<AbsByte>,
    sf: SymFlags,
    rip: u64,
    overrides: Seq<TrackedMemByte>,
    env: PubEnv,
    m_ex: Map<u64, SecByte>,
    rel_step: SpecRelState,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        ({
            let env_sync = spec_sync_rw_pub_mem(env, m_ex);
            let rel_sync = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env_sync);
            rel_subsumes(rel_sync, rel_step)
                && (forall|a: u64| #[trigger] rel_sync.mem_readable[a] ==> sec_byte_subsumes(rel_sync.mem[a], m_ex[a]))
        }),
    ensures
        ({
            let env_sync = spec_sync_rw_pub_mem(env, m_ex);
            let env_m3 = spec_sync_rw_pub_mem(env, rel_step.mem);
            let rel_sync = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env_sync);
            let rel_m3 = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env_m3);
            rel_m3 == rel_sync
                && env_m3.vars == env.vars
                && env_m3.pub_mem == env.pub_mem
        }),
{
    let env_sync = spec_sync_rw_pub_mem(env, m_ex);
    let env_m3 = spec_sync_rw_pub_mem(env, rel_step.mem);
    let rel_sync = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env_sync);
    let rel_m3 = spec_instantiate_rel(nodes, regions, regs, sf, rip, overrides, env_m3);
    assert forall|i: int| 0 <= i < 128 implies #[trigger] rel_m3.regs[i] == rel_sync.regs[i] by {
        if let AbsByte::PubExpr { node, .. } = regs[i] {
            lemma_eval_node_same_sym(nodes, node as nat, env_m3, env_sync);
        }
    };
    if let AbsFlag::Sym(n) = sf.cf { lemma_eval_node_same_sym(nodes, n as nat, env_m3, env_sync); }
    if let AbsFlag::Sym(n) = sf.pf { lemma_eval_node_same_sym(nodes, n as nat, env_m3, env_sync); }
    if let AbsFlag::Sym(n) = sf.af { lemma_eval_node_same_sym(nodes, n as nat, env_m3, env_sync); }
    if let AbsFlag::Sym(n) = sf.zf { lemma_eval_node_same_sym(nodes, n as nat, env_m3, env_sync); }
    if let AbsFlag::Sym(n) = sf.sf { lemma_eval_node_same_sym(nodes, n as nat, env_m3, env_sync); }
    if let AbsFlag::Sym(n) = sf.of { lemma_eval_node_same_sym(nodes, n as nat, env_m3, env_sync); }
    if let AbsFlag::Sym(n) = sf.df { lemma_eval_node_same_sym(nodes, n as nat, env_m3, env_sync); }
    if let AbsFlag::Sym(n) = sf.if_flag { lemma_eval_node_same_sym(nodes, n as nat, env_m3, env_sync); }
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env_m3) == spec_region_base(nodes, regions[r], env_sync)
        && spec_region_len(nodes, regions[r], env_m3) == spec_region_len(nodes, regions[r], env_sync)
    ) by {
        assert(spec_region_wf(regions[r], nodes.len() as int));
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_m3, env_sync);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_m3, env_sync);
    };
    assert forall|a: u64|
        spec_region_addr_readable(nodes, regions, env_m3, a) == spec_region_addr_readable(nodes, regions, env_sync, a)
        && spec_region_addr_writable(nodes, regions, env_m3, a) == spec_region_addr_writable(nodes, regions, env_sync, a)
        && spec_region_addr_sink(nodes, regions, env_m3, a) == spec_region_addr_sink(nodes, regions, env_sync, a)
        && spec_region_addr_dma(nodes, regions, env_m3, a) == spec_region_addr_dma(nodes, regions, env_sync, a)
    by {
        if spec_region_addr_readable(nodes, regions, env_m3, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env_m3), spec_region_len(nodes, regions[r], env_m3), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_sync), spec_region_len(nodes, regions[r], env_sync), a));
        }
        if spec_region_addr_readable(nodes, regions, env_sync, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env_sync), spec_region_len(nodes, regions[r], env_sync), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_m3), spec_region_len(nodes, regions[r], env_m3), a));
        }
        if spec_region_addr_writable(nodes, regions, env_m3, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env_m3), spec_region_len(nodes, regions[r], env_m3), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_sync), spec_region_len(nodes, regions[r], env_sync), a));
        }
        if spec_region_addr_writable(nodes, regions, env_sync, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env_sync), spec_region_len(nodes, regions[r], env_sync), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_m3), spec_region_len(nodes, regions[r], env_m3), a));
        }
        if spec_region_addr_sink(nodes, regions, env_m3, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env_m3), spec_region_len(nodes, regions[r], env_m3), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_sync), spec_region_len(nodes, regions[r], env_sync), a));
        }
        if spec_region_addr_sink(nodes, regions, env_sync, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env_sync), spec_region_len(nodes, regions[r], env_sync), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_m3), spec_region_len(nodes, regions[r], env_m3), a));
        }
        if spec_region_addr_dma(nodes, regions, env_m3, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env_m3), spec_region_len(nodes, regions[r], env_m3), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_sync), spec_region_len(nodes, regions[r], env_sync), a));
        }
        if spec_region_addr_dma(nodes, regions, env_sync, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env_sync), spec_region_len(nodes, regions[r], env_sync), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_m3), spec_region_len(nodes, regions[r], env_m3), a));
        }
    };
    assert forall|a: u64| #[trigger] spec_all_u64_set().contains(a) implies
        spec_scan_region_byte(nodes, regions, overrides, env_m3, a, 0)
            == spec_scan_region_byte(nodes, regions, overrides, env_sync, a, 0)
    by {
        lemma_all_u64_contains(a);
        if rel_sync.mem_readable[a] {
            assert(sec_byte_subsumes(rel_sync.mem[a], rel_step.mem[a]));
            assert(sec_byte_subsumes(rel_sync.mem[a], m_ex[a]));
            if let SecByte::Public(v) = rel_sync.mem[a] {
                assert(env_m3.rw_pub_mem[a] == v && env_sync.rw_pub_mem[a] == v);
            }
        } else {
            lemma_unreadable_scan_region_byte_secret(nodes, regions, overrides, env_sync, a, 0);
        }
        lemma_scan_region_byte_rw_pointwise(nodes, regions, overrides, env_sync, env_m3, a, 0);
    };
    assert(rel_m3.regs =~= rel_sync.regs);
    assert(rel_m3.mem_readable =~= rel_sync.mem_readable);
    assert(rel_m3.mem_writable =~= rel_sync.mem_writable);
    assert(rel_m3.mem_sink =~= rel_sync.mem_sink);
    assert(rel_m3.mem_dma =~= rel_sync.mem_dma);
    assert(rel_m3.mem =~= rel_sync.mem);
}


} // verus!
