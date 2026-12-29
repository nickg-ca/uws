//! Stack, port I/O, atomic RMW transformers, top-level `step_sym_inst`, external, and HW RNG steps.

use super::bit_mul::*;
use super::mem::*;
use super::mov_alu::*;
use super::operands::*;
use super::state::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use crate::symbolic::domain::*;
use vstd::prelude::*;

verus! {

pub fn check_node_is_offset64(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    base_node: u16,
    disp: u64,
    raw_node: u16,
    target_node: u16,
    eq_step: Option<u16>,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (base_node as usize) < nodes.len(),
    ensures
        ok ==> (
            (target_node as nat) < nodes@.len()
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==>
                    #[trigger] spec_eval_node(nodes@, target_node as nat, env)
                        == spec_eval_node(nodes@, base_node as nat, env).wrapping_add(disp))
        ),
{
    if (raw_node as usize) >= nodes.len() || (target_node as usize) >= nodes.len() {
        return false;
    }
    if !check_step_proves_eq(steps, eq_step, raw_node, target_node) {
        return false;
    }
    let neg_disp = 0u64.wrapping_sub(disp);
    let raw_ok = match nodes[raw_node as usize] {
        SymNode::AddrVal { base: Some(bn), index: None, scale: 1, disp: d, mask: u64::MAX } =>
            bn == base_node && d == disp,
        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
            a == base_node && (b as usize) < nodes.len() && sym_node_eq(nodes[b as usize], SymNode::Const(disp)),
        SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } =>
            a == base_node && (b as usize) < nodes.len() && sym_node_eq(nodes[b as usize], SymNode::Const(neg_disp)),
        _ => false,
    };
    if !raw_ok {
        return false;
    }
    proof {
        assert forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            implies #[trigger] spec_eval_node(nodes@, target_node as nat, env)
                == spec_eval_node(nodes@, base_node as nat, env).wrapping_add(disp)
        by {
            let vb = spec_eval_node(nodes@, base_node as nat, env);
            if raw_node != target_node {
                assert(spec_eval_constraint(nodes@, steps@[eq_step.unwrap() as int].out, env));
            }
            match nodes@[raw_node as int] {
                SymNode::AddrVal { base: Some(bn), index: None, scale: 1, disp: d, mask: u64::MAX } => {
                    lemma_eval_addr_val_node(nodes@, num_vars as int, raw_node as nat, Some(bn), None, 1, d, u64::MAX, env);
                    assert((vb.wrapping_add(0u64).wrapping_add(disp) & 0xffff_ffff_ffff_ffffu64) == vb.wrapping_add(disp)) by (bit_vector);
                }
                SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                    lemma_eval_const_node(nodes@, b as nat, disp, env);
                    lemma_eval_alu_val_node(nodes@, num_vars as int, raw_node as nat, AluOp::Add, Width::W64, a, b, false, env);
                    lemma_alu_w64_val_props(vb, disp);
                }
                SymNode::AluVal { bin_op: AluOp::Sub, w: Width::W64, a, b, cf_in: AbsFlagPub::Const(false) } => {
                    lemma_eval_const_node(nodes@, b as nat, neg_disp, env);
                    lemma_eval_alu_val_node(nodes@, num_vars as int, raw_node as nat, AluOp::Sub, Width::W64, a, b, false, env);
                    lemma_alu_w64_val_props(vb, neg_disp);
                    assert(vb.wrapping_sub(0u64.wrapping_sub(disp)) == vb.wrapping_add(disp)) by (bit_vector);
                }
                _ => {}
            }
        };
    }
    true
}

pub proof fn lemma_instantiate_rel_sync_core_and_perms(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    regs: Seq<AbsByte>,
    sf: SymFlags,
    rip: u64,
    old_regs: Seq<AbsByte>,
    old_sf: SymFlags,
    old_rip: u64,
    old_ovs: Seq<TrackedMemByte>,
    new_ovs: Seq<TrackedMemByte>,
    env: PubEnv,
    m_ex: Map<u64, SecByte>,
)
    ensures
        ({
            let env_post = spec_sync_rw_pub_mem(env, m_ex);
            let rel_pre = spec_instantiate_rel(nodes, regions, old_regs, old_sf, old_rip, old_ovs, env);
            let rel_mem_only = spec_instantiate_rel(nodes, regions, old_regs, old_sf, old_rip, new_ovs, env_post);
            let rel_post = spec_instantiate_rel(nodes, regions, regs, sf, rip, new_ovs, env_post);
            let rel_post_env = spec_instantiate_rel(nodes, regions, regs, sf, rip, new_ovs, env);
            rel_post.regs == rel_post_env.regs
                && rel_post.flags == rel_post_env.flags
                && rel_post.if_flag == rel_post_env.if_flag
                && rel_post.mem_readable == rel_pre.mem_readable
                && rel_post.mem_writable == rel_pre.mem_writable
                && rel_post.mem_sink == rel_pre.mem_sink
                && rel_post.mem_dma == rel_pre.mem_dma
                && rel_post.mem == rel_mem_only.mem
        }),
{
    let env_post = spec_sync_rw_pub_mem(env, m_ex);
    let rel_pre = spec_instantiate_rel(nodes, regions, old_regs, old_sf, old_rip, old_ovs, env);
    let rel_post = spec_instantiate_rel(nodes, regions, regs, sf, rip, new_ovs, env_post);
    let rel_post_env = spec_instantiate_rel(nodes, regions, regs, sf, rip, new_ovs, env);

    assert forall|i: int| 0 <= i < 128 implies #[trigger] rel_post.regs[i] == rel_post_env.regs[i] by {
        if let AbsByte::PubExpr { node, .. } = regs[i] {
            lemma_eval_node_same_sym(nodes, node as nat, env_post, env);
        }
    };
    if let AbsFlag::Sym(n) = sf.cf { lemma_eval_node_same_sym(nodes, n as nat, env_post, env); }
    if let AbsFlag::Sym(n) = sf.pf { lemma_eval_node_same_sym(nodes, n as nat, env_post, env); }
    if let AbsFlag::Sym(n) = sf.af { lemma_eval_node_same_sym(nodes, n as nat, env_post, env); }
    if let AbsFlag::Sym(n) = sf.zf { lemma_eval_node_same_sym(nodes, n as nat, env_post, env); }
    if let AbsFlag::Sym(n) = sf.sf { lemma_eval_node_same_sym(nodes, n as nat, env_post, env); }
    if let AbsFlag::Sym(n) = sf.of { lemma_eval_node_same_sym(nodes, n as nat, env_post, env); }
    if let AbsFlag::Sym(n) = sf.df { lemma_eval_node_same_sym(nodes, n as nat, env_post, env); }
    if let AbsFlag::Sym(n) = sf.if_flag { lemma_eval_node_same_sym(nodes, n as nat, env_post, env); }

    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env_post) == spec_region_base(nodes, regions[r], env)
        && spec_region_len(nodes, regions[r], env_post) == spec_region_len(nodes, regions[r], env)
    ) by {
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_post, env);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_post, env);
    };
    assert forall|a: u64|
        spec_region_addr_readable(nodes, regions, env_post, a) == spec_region_addr_readable(nodes, regions, env, a)
        && spec_region_addr_writable(nodes, regions, env_post, a) == spec_region_addr_writable(nodes, regions, env, a)
        && spec_region_addr_sink(nodes, regions, env_post, a) == spec_region_addr_sink(nodes, regions, env, a)
        && spec_region_addr_dma(nodes, regions, env_post, a) == spec_region_addr_dma(nodes, regions, env, a)
    by {
        if spec_region_addr_readable(nodes, regions, env_post, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env_post), spec_region_len(nodes, regions[r], env_post), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_readable(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_contains(spec_region_base(nodes, #[trigger] regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_post), spec_region_len(nodes, regions[r], env_post), a));
        }
        if spec_region_addr_writable(nodes, regions, env_post, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env_post), spec_region_len(nodes, regions[r], env_post), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_writable(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && spec_region_is_writable((#[trigger] regions[r]).kind) && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_post), spec_region_len(nodes, regions[r], env_post), a));
        }
        if spec_region_addr_sink(nodes, regions, env_post, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env_post), spec_region_len(nodes, regions[r], env_post), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_sink(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_sink && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_post), spec_region_len(nodes, regions[r], env_post), a));
        }
        if spec_region_addr_dma(nodes, regions, env_post, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env_post), spec_region_len(nodes, regions[r], env_post), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a));
        }
        if spec_region_addr_dma(nodes, regions, env, a) {
            let r = choose|r: int| 0 <= r < regions.len() && (#[trigger] regions[r]).is_dma && spec_region_contains(spec_region_base(nodes, regions[r], env), spec_region_len(nodes, regions[r], env), a);
            assert(spec_region_contains(spec_region_base(nodes, regions[r], env_post), spec_region_len(nodes, regions[r], env_post), a));
        }
    };
    assert(rel_post.regs =~= rel_post_env.regs);
    assert(rel_post.mem_readable =~= rel_pre.mem_readable);
    assert(rel_post.mem_writable =~= rel_pre.mem_writable);
    assert(rel_post.mem_sink =~= rel_pre.mem_sink);
    assert(rel_post.mem_dma =~= rel_pre.mem_dma);
}

#[verifier::rlimit(50)]
fn step_sym_stack_nonterm(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(bound_load) == None,
        matches!(inst, X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
            )
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), *final(bound_load), env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_stack_branch_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Push { src_op } => {
            let aw_rsp = read_reg_abs_exec(&core.regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
            let Some(h_rsp) = hint.op1_pub else { return false; };
            if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, h_rsp) {
                return false;
            }
            let Some(aw_val) = read_operand_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, src_op, Width::W64, true, fallthrough, hint.mem_src) else {
                return false;
            };
            let Some(mc_push) = hint.mem_dst else { return false; };
            let minus_8 = 0u64.wrapping_sub(8u64);
            if !check_node_is_offset64(nodes, num_vars, steps, h_rsp.node, minus_8, mc_push.raw_addr_node, mc_push.addr_node, mc_push.addr_eq_step) {
                return false;
            }
            if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, Width::W64, &mc_push) {
                return false;
            }
            if !write_mem_abs_exec(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, overrides, ov_len, Width::W64, aw_val, &mc_push) {
                return false;
            }
            let new_rsp_aw = word_from_node_abs(mc_push.addr_node, nodes.len());
            write_reg_abs_exec(&mut core.regs, 4, Width::W64, true, new_rsp_aw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_stack_branch_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_stack_branch_obs_ct);
                assert forall|u: u64| #[trigger] u.wrapping_add(0u64.wrapping_sub(8u64)) == u.wrapping_sub(8u64) by {
                    assert(u.wrapping_add(0u64.wrapping_sub(8u64)) == u.wrapping_sub(8u64)) by (bit_vector);
                };
                let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                let new_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, *final(core), new_ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_stack_branch_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, Width::W64, mc_push, env));
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
                    let _ = spec_instantiate_word(nodes@, aw_rsp, env);
                    let sw_ex = spec_read_operand_ct(rel_pre, src_op, Width::W64, true, fallthrough).unwrap().0;
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_val, env), sw_ex, Width::W64));
                    let vrsp = spec_eval_node(nodes@, h_rsp.node as nat, env);
                    let new_rsp = spec_eval_node(nodes@, mc_push.addr_node as nat, env);
                    assert(new_rsp == vrsp.wrapping_add(minus_8));
                    assert(new_rsp == vrsp.wrapping_sub(8u64));
                    let rel_step = spec_step_stack_branch_ct(inst, inst_len, rel_pre).unwrap();
                    let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
                    lemma_instantiate_rel_sync_core_and_perms(
                        nodes@, regions@,
                        final(core).regs@, final(core).flags, final(core).rip,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old_ovs, new_ovs, env, rel_step.mem,
                    );
                    let _ = spec_instantiate_word(nodes@, new_rsp_aw, env);
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, 4u8, Width::W64, true,
                        spec_word_from_public(new_rsp), spec_word_from_public(new_rsp),
                    );
                    lemma_mem_write_preserves_invs(
                        nodes@, regions@, bctx.region_invs@, env, env_post,
                        rel_pre, rel_step, inst, inst_len, new_rsp, Width::W64,
                    );
                };
            }
            true
        }
        X86Inst::Pop { dst_reg } => {
            if dst_reg >= 16 {
                return false;
            }
            let aw_rsp = read_reg_abs_exec(&core.regs, 4, Width::W64, true, Ghost(nodes@.len() as int));
            let (Some(h_rsp), Some(mc_pop), Some(rn)) = (hint.op1_pub, hint.mem_src, hint.res_node) else {
                return false;
            };
            if !check_word_pub_masked(nodes, num_vars, steps, aw_rsp, Width::W64, h_rsp) {
                return false;
            }
            if (mc_pop.addr_node as usize) >= nodes.len()
                || !check_step_proves_eq(steps, mc_pop.addr_eq_step, h_rsp.node, mc_pop.addr_node)
            {
                return false;
            }
            if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, Width::W64, &mc_pop) {
                return false;
            }
            let Some(aw_pop) = read_mem_abs_exec(nodes, num_vars, regions, steps, rdata_base, rdata, overrides, *ov_len, bctx, cur_var, bound_load, Width::W64, &mc_pop) else {
                return false;
            };
            let raw_add = match hint.aux_node { Some(an) => an, None => rn };
            if !check_node_is_offset64(nodes, num_vars, steps, h_rsp.node, 8u64, raw_add, rn, hint.aux_step) {
                return false;
            }
            let new_rsp_aw = word_from_node_abs(rn, nodes.len());
            write_reg_abs_exec(&mut core.regs, 4, Width::W64, true, new_rsp_aw, Ghost(nodes@.len() as int));
            write_reg_abs_exec(&mut core.regs, dst_reg, Width::W64, true, aw_pop, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_stack_branch_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_stack_branch_obs_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, *final(core), ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_stack_branch_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let _ = spec_instantiate_word(nodes@, aw_rsp, env);
                    let vrsp = spec_eval_node(nodes@, h_rsp.node as nat, env);
                    if h_rsp.node != mc_pop.addr_node {
                        assert(spec_eval_constraint(nodes@, steps@[mc_pop.addr_eq_step.unwrap() as int].out, env));
                    }
                    let ea = spec_eval_node(nodes@, mc_pop.addr_node as nat, env);
                    assert(ea == vrsp);
                    let sw_ex = spec_read_mem_rel(rel_pre, vrsp, Width::W64).unwrap();
                    assert forall|k: int| 0 <= k < 8 implies
                        sec_byte_subsumes(#[trigger] spec_instantiate_word(nodes@, aw_pop, env).bytes[k], sw_ex.bytes[k])
                    by {};
                    let new_rsp = spec_eval_node(nodes@, rn as nat, env);
                    let _ = spec_instantiate_word(nodes@, new_rsp_aw, env);
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, 4u8, Width::W64, true,
                        spec_word_from_public(new_rsp), spec_word_from_public(new_rsp),
                    );
                    let rg1 = spec_write_reg_rel(rel_pre.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp));
                    lemma_write_reg_rel_subsumes(
                        rg1, rg1, dst_reg, Width::W64, true,
                        spec_instantiate_word(nodes@, aw_pop, env), sw_ex,
                    );
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                        inst, inst_len, env, spec_step_stack_branch_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        X86Inst::Leave => {
            let aw_rbp = read_reg_abs_exec(&core.regs, 5, Width::W64, true, Ghost(nodes@.len() as int));
            let (Some(h_rbp), Some(mc_lv), Some(rn)) = (hint.op1_pub, hint.mem_src, hint.res_node) else {
                return false;
            };
            if !check_word_pub_masked(nodes, num_vars, steps, aw_rbp, Width::W64, h_rbp) {
                return false;
            }
            if (mc_lv.addr_node as usize) >= nodes.len()
                || !check_step_proves_eq(steps, mc_lv.addr_eq_step, h_rbp.node, mc_lv.addr_node)
            {
                return false;
            }
            if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, Width::W64, &mc_lv) {
                return false;
            }
            let Some(aw_saved_rbp) = read_mem_abs_exec(nodes, num_vars, regions, steps, rdata_base, rdata, overrides, *ov_len, bctx, cur_var, bound_load, Width::W64, &mc_lv) else {
                return false;
            };
            let raw_add = match hint.aux_node { Some(an) => an, None => rn };
            if !check_node_is_offset64(nodes, num_vars, steps, h_rbp.node, 8u64, raw_add, rn, hint.aux_step) {
                return false;
            }
            let new_rsp_aw = word_from_node_abs(rn, nodes.len());
            write_reg_abs_exec(&mut core.regs, 4, Width::W64, true, new_rsp_aw, Ghost(nodes@.len() as int));
            write_reg_abs_exec(&mut core.regs, 5, Width::W64, true, aw_saved_rbp, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_stack_branch_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_stack_branch_obs_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, *final(core), ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_stack_branch_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let _ = spec_instantiate_word(nodes@, aw_rbp, env);
                    let vrbp = spec_eval_node(nodes@, h_rbp.node as nat, env);
                    if h_rbp.node != mc_lv.addr_node {
                        assert(spec_eval_constraint(nodes@, steps@[mc_lv.addr_eq_step.unwrap() as int].out, env));
                    }
                    let ea = spec_eval_node(nodes@, mc_lv.addr_node as nat, env);
                    assert(ea == vrbp);
                    let sw_ex = spec_read_mem_rel(rel_pre, vrbp, Width::W64).unwrap();
                    assert forall|k: int| 0 <= k < 8 implies
                        sec_byte_subsumes(#[trigger] spec_instantiate_word(nodes@, aw_saved_rbp, env).bytes[k], sw_ex.bytes[k])
                    by {};
                    let new_rsp = spec_eval_node(nodes@, rn as nat, env);
                    let _ = spec_instantiate_word(nodes@, new_rsp_aw, env);
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, 4u8, Width::W64, true,
                        spec_word_from_public(new_rsp), spec_word_from_public(new_rsp),
                    );
                    let rg1 = spec_write_reg_rel(rel_pre.regs, 4u8, Width::W64, true, spec_word_from_public(new_rsp));
                    lemma_write_reg_rel_subsumes(
                        rg1, rg1, 5u8, Width::W64, true,
                        spec_instantiate_word(nodes@, aw_saved_rbp, env), sw_ex,
                    );
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                        inst, inst_len, env, spec_step_stack_branch_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        _ => false,
    }
}

#[verifier::rlimit(35)]
fn step_sym_port_out(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(bound_load) == None,
        matches!(inst, X86Inst::PortOut { .. }),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
            )
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), *final(bound_load), env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_port_out_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    let X86Inst::PortOut { width, port } = inst else {
        return false;
    };
    if matches!(width, Width::W64) {
        return false;
    }
    let aw_dx = read_reg_abs_exec(&core.regs, 2, Width::W16, true, Ghost(nodes@.len() as int));
    if let PortOperand::Dx = port {
        let Some(h_dx) = hint.op1_pub else {
            return false;
        };
        if !check_word_pub_masked(nodes, num_vars, steps, aw_dx, Width::W16, h_dx) {
            return false;
        }
    }
    let aw_val = read_reg_abs_exec(&core.regs, 0, width, true, Ghost(nodes@.len() as int));
    let Some(h_val) = hint.op2_pub else {
        return false;
    };
    if !check_word_pub_masked(nodes, num_vars, steps, aw_val, width, h_val) {
        return false;
    }
    core.rip = fallthrough;
    proof {
        reveal(spec_step_port_out_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_port_io_obs_ct);
        let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
        assert forall|env: PubEnv|
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                );
                spec_rel_step_post_ok(
                    nodes@, regions@, bctx.region_invs@, *final(core), ovs,
                    inst, inst_len, env, rel_pre,
                    spec_step_port_out_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            if let PortOperand::Dx = port {
                let _ = spec_instantiate_word(nodes@, aw_dx, env);
            }
            let _ = spec_instantiate_word(nodes@, aw_val, env);
            lemma_lift_non_mem_write_step(
                nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                inst, inst_len, env, spec_step_port_out_ct(inst, inst_len, rel_pre),
            );
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
fn step_sym_xchg(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(bound_load) == None,
        matches!(inst, X86Inst::Xchg { .. }),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
            )
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), *final(bound_load), env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_rmw_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    let X86Inst::Xchg { width, has_rex, reg, rm } = inst else { return false; };
    if reg >= 16 {
        return false;
    }
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, rm, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let aw_reg = read_reg_abs_exec(&core.regs, reg, width, has_rex, Ghost(nodes@.len() as int));
    let Some(aw_rm) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, has_rex) else {
        return false;
    };
    match loc {
        SymDstLoc::Reg(r2) => {
            write_reg_abs_exec(&mut core.regs, r2, width, has_rex, aw_reg, Ghost(nodes@.len() as int));
            write_reg_abs_exec(&mut core.regs, reg, width, has_rex, aw_rm, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_rmw_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_rmw_obs_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, *final(core), ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_rmw_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let _ = spec_resolve_rm_ct(rel_pre, rm, width, fallthrough);
                    let sw_rm_ex = spec_read_loc_ct(rel_pre, DstLoc::RegLoc(r2), width, has_rex).unwrap();
                    let sw_reg_ex = spec_read_reg_rel(rel_pre.regs, reg, width, has_rex);
                    let _ = spec_instantiate_word(nodes@, aw_reg, env);
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_reg, env), sw_reg_ex, width));
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_rm, env), sw_rm_ex, width));
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, r2, width, has_rex,
                        spec_instantiate_word(nodes@, aw_reg, env), sw_reg_ex,
                    );
                    let rg1_g = spec_write_reg_rel(rel_pre.regs, r2, width, has_rex, spec_instantiate_word(nodes@, aw_reg, env));
                    let rg1_s = spec_write_reg_rel(rel_pre.regs, r2, width, has_rex, sw_reg_ex);
                    lemma_write_reg_rel_subsumes(
                        rg1_g, rg1_s, reg, width, has_rex,
                        spec_instantiate_word(nodes@, aw_rm, env), sw_rm_ex,
                    );
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                        inst, inst_len, env, spec_step_rmw_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        SymDstLoc::Mem(mc) => {
            if !write_mem_abs_exec(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, overrides, ov_len, width, aw_reg, &mc) {
                return false;
            }
            write_reg_abs_exec(&mut core.regs, reg, width, has_rex, aw_rm, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_rmw_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_rmw_obs_ct);
                reveal(spec_write_loc_ct);
                reveal(spec_write_mem_rel);
                let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                let new_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, *final(core), new_ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_rmw_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, width, mc, env));
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let _ = spec_resolve_rm_ct(rel_pre, rm, width, fallthrough);
                    let sw_rm_ex = spec_read_loc_ct(rel_pre, DstLoc::MemLoc(ea), width, has_rex).unwrap();
                    let sw_reg_ex = spec_read_reg_rel(rel_pre.regs, reg, width, has_rex);
                    let _ = spec_instantiate_word(nodes@, aw_reg, env);
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_reg, env), sw_reg_ex, width));
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_rm, env), sw_rm_ex, width));
                    let rel_reg = SpecRelState {
                        regs: spec_write_reg_rel(rel_pre.regs, reg, width, has_rex, sw_rm_ex),
                        ..rel_pre
                    };
                    assert(spec_write_mem_rel(rel_reg, ea, width, sw_reg_ex) == spec_write_mem_rel(rel_pre, ea, width, sw_reg_ex));
                    let rel_step = spec_step_rmw_ct(inst, inst_len, rel_pre).unwrap();
                    let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
                    lemma_instantiate_rel_sync_core_and_perms(
                        nodes@, regions@,
                        final(core).regs@, final(core).flags, final(core).rip,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old_ovs, new_ovs, env, rel_step.mem,
                    );
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, reg, width, has_rex,
                        spec_instantiate_word(nodes@, aw_rm, env), sw_rm_ex,
                    );
                    lemma_mem_write_preserves_invs(
                        nodes@, regions@, bctx.region_invs@, env, env_post,
                        rel_pre, rel_step, inst, inst_len, ea, width,
                    );
                };
            }
            true
        }
    }
}

fn build_alu_flags_sym_exec(
    nodes: &[SymNode],
    Ghost(num_vars): Ghost<int>,
    flag_nodes: [Option<u16>; 6],
    bin_op: AluOp,
    w: Width,
    a: u16,
    b: u16,
    cf_in: AbsFlagPub,
    df: AbsFlag,
    if_flag: AbsFlag,
) -> (sf: SymFlags)
    requires
        spec_nodes_wf(nodes@, num_vars),
        spec_abs_flag_wf(df, nodes@.len() as int),
        spec_abs_flag_wf(if_flag, nodes@.len() as int),
    ensures
        spec_sym_flags_wf(sf, nodes@.len() as int),
        sf.df == df,
        sf.if_flag == if_flag,
        forall|env: PubEnv, df_b: SecBit|
            #[trigger] sec_bit_subsumes(spec_instantiate_flag(nodes@, df, env), df_b) ==> ({
                let f_ex = spec_compute_alu(
                    bin_op,
                    w,
                    spec_eval_node(nodes@, a as nat, env),
                    spec_eval_node(nodes@, b as nat, env),
                    spec_eval_abs_flag_pub(nodes@, cf_in, env),
                    false,
                ).1;
                rel_flags_subsumes(
                    spec_instantiate_flags(nodes@, sf, env),
                    RelFlags {
                        cf: SecBit::Public(f_ex.cf),
                        pf: SecBit::Public(f_ex.pf),
                        af: SecBit::Public(f_ex.af),
                        zf: SecBit::Public(f_ex.zf),
                        sf: SecBit::Public(f_ex.sf),
                        of: SecBit::Public(f_ex.of),
                        df: df_b,
                    },
                )
            }),
{
    let cf = check_opt_alu_flag(nodes, Ghost(num_vars), flag_nodes[0], bin_op, w, a, b, cf_in, FlagId::Cf);
    let pf = check_opt_alu_flag(nodes, Ghost(num_vars), flag_nodes[1], bin_op, w, a, b, cf_in, FlagId::Pf);
    let af = check_opt_alu_flag(nodes, Ghost(num_vars), flag_nodes[2], bin_op, w, a, b, cf_in, FlagId::Af);
    let zf = check_opt_alu_flag(nodes, Ghost(num_vars), flag_nodes[3], bin_op, w, a, b, cf_in, FlagId::Zf);
    let sf_f = check_opt_alu_flag(nodes, Ghost(num_vars), flag_nodes[4], bin_op, w, a, b, cf_in, FlagId::Sf);
    let of = check_opt_alu_flag(nodes, Ghost(num_vars), flag_nodes[5], bin_op, w, a, b, cf_in, FlagId::Of);
    let sf = SymFlags { cf, pf, af, zf, sf: sf_f, of, df, if_flag };
    proof {
        assert forall|env: PubEnv, df_b: SecBit|
            #[trigger] sec_bit_subsumes(spec_instantiate_flag(nodes@, df, env), df_b)
            implies ({
                let f_ex = spec_compute_alu(
                    bin_op,
                    w,
                    spec_eval_node(nodes@, a as nat, env),
                    spec_eval_node(nodes@, b as nat, env),
                    spec_eval_abs_flag_pub(nodes@, cf_in, env),
                    false,
                ).1;
                rel_flags_subsumes(
                    spec_instantiate_flags(nodes@, sf, env),
                    RelFlags {
                        cf: SecBit::Public(f_ex.cf),
                        pf: SecBit::Public(f_ex.pf),
                        af: SecBit::Public(f_ex.af),
                        zf: SecBit::Public(f_ex.zf),
                        sf: SecBit::Public(f_ex.sf),
                        of: SecBit::Public(f_ex.of),
                        df: df_b,
                    },
                )
            })
        by {
            let _ = spec_instantiate_flag(nodes@, sf.cf, env);
            let _ = spec_instantiate_flag(nodes@, sf.pf, env);
            let _ = spec_instantiate_flag(nodes@, sf.af, env);
            let _ = spec_instantiate_flag(nodes@, sf.zf, env);
            let _ = spec_instantiate_flag(nodes@, sf.sf, env);
            let _ = spec_instantiate_flag(nodes@, sf.of, env);
        };
    }
    sf
}

#[verifier::spinoff_prover]
fn merge_abs_regs_exec(
    r1: &[AbsByte; 128],
    r2: &[AbsByte; 128],
    Ghost(num_nodes): Ghost<int>,
) -> (out: [AbsByte; 128])
    requires
        spec_abs_regs_wf(r1@, num_nodes),
        spec_abs_regs_wf(r2@, num_nodes),
    ensures
        spec_abs_regs_wf(out@, num_nodes),
        forall|nodes: Seq<SymNode>, env: PubEnv, i: int|
            0 <= i < 128 ==> (
                sec_byte_subsumes(
                    #[trigger] spec_instantiate_regs(nodes, out@, env)[i],
                    spec_instantiate_regs(nodes, r1@, env)[i],
                )
                && sec_byte_subsumes(
                    spec_instantiate_regs(nodes, out@, env)[i],
                    spec_instantiate_regs(nodes, r2@, env)[i],
                )
            ),
{
    let mut out = [AbsByte::Secret; 128];
    let mut k: usize = 0;
    while k < 128
        invariant
            0 <= k <= 128,
            spec_abs_regs_wf(r1@, num_nodes),
            spec_abs_regs_wf(r2@, num_nodes),
            forall|j: int| 0 <= j < k ==> (
                #[trigger] spec_abs_byte_wf(out@[j], num_nodes)
                && (forall|nodes: Seq<SymNode>, env: PubEnv|
                    sec_byte_subsumes(
                        #[trigger] spec_instantiate_byte(nodes, out@[j], env),
                        spec_instantiate_byte(nodes, r1@[j], env),
                    )
                    && sec_byte_subsumes(
                        spec_instantiate_byte(nodes, out@[j], env),
                        spec_instantiate_byte(nodes, r2@[j], env),
                    ))
            ),
        decreases 128 - k,
    {
        let b = cmov_merge_abs_byte(r1[k], r2[k]);
        proof {
            assert(spec_abs_byte_wf(r1@[k as int], num_nodes));
            assert(spec_abs_byte_wf(r2@[k as int], num_nodes));
        }
        out[k] = b;
        k += 1;
    }
    proof {
        assert forall|nodes: Seq<SymNode>, env: PubEnv, i: int|
            0 <= i < 128
            implies (
                sec_byte_subsumes(
                    #[trigger] spec_instantiate_regs(nodes, out@, env)[i],
                    spec_instantiate_regs(nodes, r1@, env)[i],
                )
                && sec_byte_subsumes(
                    spec_instantiate_regs(nodes, out@, env)[i],
                    spec_instantiate_regs(nodes, r2@, env)[i],
                )
            )
        by {
            assert(spec_abs_byte_wf(out@[i], num_nodes));
        };
    }
    out
}

proof fn lemma_sec_byte_subsumes_trans(a: SecByte, b: SecByte, c: SecByte)
    requires
        sec_byte_subsumes(a, b),
        sec_byte_subsumes(b, c),
    ensures
        sec_byte_subsumes(a, c),
{
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn step_sym_xadd_reg(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(bound_load) == None,
        matches!(inst, X86Inst::Xadd { dst: RegOrMem::Reg(_), .. }),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
            )
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), *final(bound_load), env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_rmw_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    let X86Inst::Xadd { width, has_rex, dst: RegOrMem::Reg(r), src_reg } = inst else { return false; };
    if r >= 16 || src_reg >= 16 {
        return false;
    }
    let aw_s = read_reg_abs_exec(&core.regs, src_reg, width, has_rex, Ghost(nodes@.len() as int));
    let aw_d = read_reg_abs_exec(&core.regs, r, width, has_rex, Ghost(nodes@.len() as int));

    let mut pub_ok = false;
    let mut hd_node: u16 = 0;
    let mut hs_node: u16 = 0;
    let mut res_ok = false;
    let mut aw_sum = word_secret_abs();

    let sf_out = match (hint.op1_pub, hint.op2_pub) {
        (Some(hd), Some(hs)) => {
            if !check_word_pub_masked(nodes, num_vars, steps, aw_d, width, hd)
                || !check_word_pub_masked(nodes, num_vars, steps, aw_s, width, hs)
            {
                return false;
            }
            pub_ok = true;
            hd_node = hd.node;
            hs_node = hs.node;
            if let Some(rn) = hint.res_node {
                if (rn as usize) < nodes.len()
                    && sym_node_eq(
                        nodes[rn as usize],
                        SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: width,
                            a: hd.node,
                            b: hs.node,
                            cf_in: AbsFlagPub::Const(false),
                        },
                    )
                {
                    res_ok = true;
                    aw_sum = word_from_node_abs(rn, nodes.len());
                }
            }
            build_alu_flags_sym_exec(
                nodes,
                Ghost(num_vars as int),
                hint.flag_nodes,
                AluOp::Add,
                width,
                hd.node,
                hs.node,
                AbsFlagPub::Const(false),
                core.flags.df,
                core.flags.if_flag,
            )
        }
        (None, None) => SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        },
        _ => return false,
    };

    write_reg_abs_exec(&mut core.regs, src_reg, width, has_rex, aw_d, Ghost(nodes@.len() as int));
    write_reg_abs_exec(&mut core.regs, r, width, has_rex, aw_sum, Ghost(nodes@.len() as int));
    core.flags = sf_out;
    core.rip = fallthrough;
    let post_core = *core;
    proof {
        reveal(spec_step_rmw_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_rmw_obs_ct);
        reveal(spec_write_loc_ct);
        let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
        assert forall|env: PubEnv|
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                );
                spec_rel_step_post_ok(
                    nodes@, regions@, bctx.region_invs@, post_core, ovs,
                    inst, inst_len, env, rel_pre,
                    spec_step_rmw_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let sw_d_ex = spec_read_reg_rel(rel_pre.regs, r, width, has_rex);
            let sw_s_ex = spec_read_reg_rel(rel_pre.regs, src_reg, width, has_rex);
            let _ = spec_instantiate_word(nodes@, aw_s, env);
            let _ = spec_instantiate_word(nodes@, aw_d, env);
            let rel_step = spec_step_rmw_ct(inst, inst_len, rel_pre).unwrap();
            if pub_ok {
                lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_d, env), sw_d_ex, width);
                lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_s, env), sw_s_ex, width);
                let vd = spec_word_to_public(sw_d_ex, width).unwrap();
                let vs = spec_word_to_public(sw_s_ex, width).unwrap();
                let nd = spec_eval_node(nodes@, hd_node as nat, env);
                let ns = spec_eval_node(nodes@, hs_node as nat, env);
                lemma_isa_width_mask_invariance(width, vd, nd, vs, ns);
                assert(spec_compute_alu(AluOp::Add, width, vd, vs, false, false) == spec_compute_alu(AluOp::Add, width, nd, ns, false, false));
                if res_ok {
                    let rn = hint.res_node.unwrap();
                    lemma_eval_alu_val_any_cf_node(nodes@, num_vars as int, rn as nat, AluOp::Add, width, hd_node, hs_node, AbsFlagPub::Const(false), env);
                }
                assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, old(core).flags.df, env), rel_pre.flags.df));
                let _ = rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rel_step.flags);
            }
            let sw_sum_ex = match (spec_word_to_public(sw_d_ex, width), spec_word_to_public(sw_s_ex, width)) {
                (Some(vd), Some(vs)) => spec_word_from_public(spec_compute_alu(AluOp::Add, width, vd, vs, false, false).0),
                _ => spec_word_secret(),
            };
            assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_sum, env), sw_sum_ex, width));
            lemma_write_reg_rel_subsumes(
                rel_pre.regs, rel_pre.regs, src_reg, width, has_rex,
                spec_instantiate_word(nodes@, aw_d, env), sw_d_ex,
            );
            let rg1_g = spec_write_reg_rel(rel_pre.regs, src_reg, width, has_rex, spec_instantiate_word(nodes@, aw_d, env));
            let rg1_s = spec_write_reg_rel(rel_pre.regs, src_reg, width, has_rex, sw_d_ex);
            lemma_write_reg_rel_subsumes(
                rg1_g, rg1_s, r, width, has_rex,
                spec_instantiate_word(nodes@, aw_sum, env), sw_sum_ex,
            );
            assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rel_step.flags));
            lemma_lift_non_mem_write_step(
                nodes@, regions@, bctx.region_invs@, *old(core), post_core, ovs,
                inst, inst_len, env, spec_step_rmw_ct(inst, inst_len, rel_pre),
            );
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn step_sym_xadd_mem(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(bound_load) == None,
        matches!(inst, X86Inst::Xadd { dst: RegOrMem::Mem(_), .. }),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
            )
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), *final(bound_load), env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_rmw_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    let X86Inst::Xadd { width, has_rex, dst, src_reg } = inst else { return false; };
    if src_reg >= 16 {
        return false;
    }
    let Some(SymDstLoc::Mem(mc)) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let aw_s = read_reg_abs_exec(&core.regs, src_reg, width, has_rex, Ghost(nodes@.len() as int));
    let Some(aw_d) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, SymDstLoc::Mem(mc), width, has_rex) else {
        return false;
    };

    let mut pub_ok = false;
    let mut hd_node: u16 = 0;
    let mut hs_node: u16 = 0;
    let mut res_ok = false;
    let mut aw_sum = word_secret_abs();

    let sf_out = match (hint.op1_pub, hint.op2_pub) {
        (Some(hd), Some(hs)) => {
            if !check_word_pub_masked(nodes, num_vars, steps, aw_d, width, hd)
                || !check_word_pub_masked(nodes, num_vars, steps, aw_s, width, hs)
            {
                return false;
            }
            pub_ok = true;
            hd_node = hd.node;
            hs_node = hs.node;
            if let Some(rn) = hint.res_node {
                if (rn as usize) < nodes.len()
                    && sym_node_eq(
                        nodes[rn as usize],
                        SymNode::AluVal {
                            bin_op: AluOp::Add,
                            w: width,
                            a: hd.node,
                            b: hs.node,
                            cf_in: AbsFlagPub::Const(false),
                        },
                    )
                {
                    res_ok = true;
                    aw_sum = word_from_node_abs(rn, nodes.len());
                }
            }
            build_alu_flags_sym_exec(
                nodes,
                Ghost(num_vars as int),
                hint.flag_nodes,
                AluOp::Add,
                width,
                hd.node,
                hs.node,
                AbsFlagPub::Const(false),
                core.flags.df,
                core.flags.if_flag,
            )
        }
        (None, None) => SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        },
        _ => return false,
    };

    if !write_mem_abs_exec(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, overrides, ov_len, width, aw_sum, &mc) {
        return false;
    }
    write_reg_abs_exec(&mut core.regs, src_reg, width, has_rex, aw_d, Ghost(nodes@.len() as int));
    core.flags = sf_out;
    core.rip = fallthrough;
    let post_core = *core;
    let post_ov_len = *ov_len;
    proof {
        reveal(spec_step_rmw_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_rmw_obs_ct);
        reveal(spec_write_loc_ct);
        reveal(spec_write_mem_rel);
        let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
        let new_ovs = overrides@.subrange(0, post_ov_len as int);
        assert forall|env: PubEnv|
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, *final(bound_load), env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                );
                spec_rel_step_post_ok(
                    nodes@, regions@, bctx.region_invs@, post_core, new_ovs,
                    inst, inst_len, env, rel_pre,
                    spec_step_rmw_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            assert(spec_mem_access_valid(nodes@, regions@, width, mc, env));
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_d_ex = spec_read_loc_ct(rel_pre, DstLoc::MemLoc(ea), width, has_rex).unwrap();
            let sw_s_ex = spec_read_reg_rel(rel_pre.regs, src_reg, width, has_rex);
            let _ = spec_instantiate_word(nodes@, aw_s, env);
            let _ = spec_instantiate_word(nodes@, aw_d, env);
            if pub_ok {
                lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_d, env), sw_d_ex, width);
                lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_s, env), sw_s_ex, width);
                let vd = spec_word_to_public(sw_d_ex, width).unwrap();
                let vs = spec_word_to_public(sw_s_ex, width).unwrap();
                let nd = spec_eval_node(nodes@, hd_node as nat, env);
                let ns = spec_eval_node(nodes@, hs_node as nat, env);
                lemma_isa_width_mask_invariance(width, vd, nd, vs, ns);
                assert(spec_compute_alu(AluOp::Add, width, vd, vs, false, false) == spec_compute_alu(AluOp::Add, width, nd, ns, false, false));
                if res_ok {
                    let rn = hint.res_node.unwrap();
                    lemma_eval_alu_val_any_cf_node(nodes@, num_vars as int, rn as nat, AluOp::Add, width, hd_node, hs_node, AbsFlagPub::Const(false), env);
                }
            }
            let sw_sum_ex = match (spec_word_to_public(sw_d_ex, width), spec_word_to_public(sw_s_ex, width)) {
                (Some(vd), Some(vs)) => spec_word_from_public(spec_compute_alu(AluOp::Add, width, vd, vs, false, false).0),
                _ => spec_word_secret(),
            };
            assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_sum, env), sw_sum_ex, width));
            let rel_src = SpecRelState {
                regs: spec_write_reg_rel(rel_pre.regs, src_reg, width, has_rex, sw_d_ex),
                ..rel_pre
            };
            assert(spec_write_mem_rel(rel_src, ea, width, sw_sum_ex) == spec_write_mem_rel(rel_pre, ea, width, sw_sum_ex));
            let rel_step = spec_step_rmw_ct(inst, inst_len, rel_pre).unwrap();
            let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
            lemma_instantiate_rel_sync_core_and_perms(
                nodes@, regions@,
                post_core.regs@, post_core.flags, post_core.rip,
                old(core).regs@, old(core).flags, old(core).rip,
                old_ovs, new_ovs, env, rel_step.mem,
            );
            lemma_write_reg_rel_subsumes(
                rel_pre.regs, rel_pre.regs, src_reg, width, has_rex,
                spec_instantiate_word(nodes@, aw_d, env), sw_d_ex,
            );
            if pub_ok {
                assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, old(core).flags.df, env), rel_pre.flags.df));
                let _ = rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rel_step.flags);
            }
            assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rel_step.flags));
            lemma_mem_write_preserves_invs(
                nodes@, regions@, bctx.region_invs@, env, env_post,
                rel_pre, rel_step, inst, inst_len, ea, width,
            );
        };
    }
    true
}

fn step_sym_xadd(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(bound_load) == None,
        matches!(inst, X86Inst::Xadd { .. }),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
            )
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), *final(bound_load), env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_rmw_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    match inst {
        X86Inst::Xadd { dst: RegOrMem::Reg(_), .. } =>
            step_sym_xadd_reg(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Xadd { dst: RegOrMem::Mem(_), .. } =>
            step_sym_xadd_mem(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        _ => false,
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
fn step_sym_cmpxchg(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(bound_load) == None,
        matches!(inst, X86Inst::Cmpxchg { .. }),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
            )
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), *final(bound_load), env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_rmw_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    let X86Inst::Cmpxchg { width, has_rex, dst, src_reg } = inst else { return false; };
    if src_reg >= 16 {
        return false;
    }
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let aw_acc = read_reg_abs_exec(&core.regs, 0, width, true, Ghost(nodes@.len() as int));
    let aw_s = read_reg_abs_exec(&core.regs, src_reg, width, has_rex, Ghost(nodes@.len() as int));
    let Some(aw_d) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, has_rex) else {
        return false;
    };
    let (Some(h_acc), Some(h_d)) = (hint.op1_pub, hint.op2_pub) else {
        return false;
    };
    if !check_word_pub_masked(nodes, num_vars, steps, aw_acc, width, h_acc)
        || !check_word_pub_masked(nodes, num_vars, steps, aw_d, width, h_d)
    {
        return false;
    }
    let sf_out = build_alu_flags_sym_exec(
        nodes,
        Ghost(num_vars as int),
        hint.flag_nodes,
        AluOp::Cmp,
        width,
        h_acc.node,
        h_d.node,
        AbsFlagPub::Const(false),
        core.flags.df,
        core.flags.if_flag,
    );

    match loc {
        SymDstLoc::Reg(r) => {
            let mut regs_eq = core.regs;
            write_reg_abs_exec(&mut regs_eq, r, width, has_rex, aw_s, Ghost(nodes@.len() as int));
            let mut regs_ne = core.regs;
            write_reg_abs_exec(&mut regs_ne, 0, width, true, aw_d, Ghost(nodes@.len() as int));
            let ghost regs_ne_acc = regs_ne@;
            write_reg_abs_exec(&mut regs_ne, r, width, has_rex, aw_d, Ghost(nodes@.len() as int));
            core.regs = merge_abs_regs_exec(&regs_eq, &regs_ne, Ghost(nodes@.len() as int));
            core.flags = sf_out;
            core.rip = fallthrough;
            let post_core = *core;
            proof {
                reveal(spec_step_rmw_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_rmw_obs_ct);
                reveal(spec_write_loc_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, post_core, ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_rmw_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
                    let sw_d_ex = spec_read_loc_ct(rel_pre, DstLoc::RegLoc(r), width, has_rex).unwrap();
                    let sw_s_ex = spec_read_reg_rel(rel_pre.regs, src_reg, width, has_rex);
                    let sw_acc_ex = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
                    let _ = spec_instantiate_word(nodes@, aw_acc, env);
                    let _ = spec_instantiate_word(nodes@, aw_d, env);
                    let _ = spec_instantiate_word(nodes@, aw_s, env);
                    lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_acc, env), sw_acc_ex, width);
                    lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_d, env), sw_d_ex, width);
                    let v_acc = spec_word_to_public(sw_acc_ex, width).unwrap();
                    let vd = spec_word_to_public(sw_d_ex, width).unwrap();
                    let n_acc = spec_eval_node(nodes@, h_acc.node as nat, env);
                    let nd = spec_eval_node(nodes@, h_d.node as nat, env);
                    lemma_isa_width_mask_invariance(width, v_acc, n_acc, vd, nd);
                    assert(spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, false) == spec_compute_alu(AluOp::Cmp, width, n_acc, nd, false, false));
                    let (_, f_out) = spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, false);
                    let eq = f_out.zf;
                    let rel_step = spec_step_rmw_ct(inst, inst_len, rel_pre).unwrap();
                    assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, old(core).flags.df, env), rel_pre.flags.df));
                    let _ = rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rel_step.flags);
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, r, width, has_rex,
                        spec_instantiate_word(nodes@, aw_s, env), sw_s_ex,
                    );
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, 0u8, width, true,
                        spec_instantiate_word(nodes@, aw_d, env), sw_d_ex,
                    );
                    let inst_ne_acc_regs = spec_instantiate_regs(nodes@, regs_ne_acc, env);
                    let rel_ne_acc_regs = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, sw_d_ex);
                    lemma_write_reg_rel_subsumes(
                        inst_ne_acc_regs, rel_ne_acc_regs, r, width, has_rex,
                        spec_instantiate_word(nodes@, aw_d, env), sw_d_ex,
                    );
                    let inst_post_regs = spec_instantiate_regs(nodes@, post_core.regs@, env);
                    let inst_eq_regs = spec_instantiate_regs(nodes@, regs_eq@, env);
                    let inst_ne_regs = spec_instantiate_regs(nodes@, regs_ne@, env);
                    assert forall|i: int| 0 <= i < 128 implies #[trigger] sec_byte_subsumes(inst_post_regs[i], rel_step.regs[i]) by {
                        if eq {
                            lemma_sec_byte_subsumes_trans(inst_post_regs[i], inst_eq_regs[i], rel_step.regs[i]);
                        } else {
                            lemma_sec_byte_subsumes_trans(inst_post_regs[i], inst_ne_regs[i], rel_step.regs[i]);
                        }
                    };
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), post_core, ovs,
                        inst, inst_len, env, spec_step_rmw_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        SymDstLoc::Mem(mc) => {
            let mut ite_ok = false;
            let mut hs_node: u16 = 0;
            let mut zf_node: u16 = 0;
            let mut aw_mem_val = word_secret_abs();
            if let (Some(h_s), Some(rn), AbsFlag::Sym(zfn)) = (hint.op3_pub, hint.res_node, sf_out.zf) {
                if check_word_pub_masked(nodes, num_vars, steps, aw_s, width, h_s)
                    && (rn as usize) < nodes.len()
                    && sym_node_eq(
                        nodes[rn as usize],
                        SymNode::Ite {
                            cond: AbsFlagPub::Sym(zfn),
                            t_val: h_s.node,
                            f_val: h_d.node,
                        },
                    )
                {
                    ite_ok = true;
                    hs_node = h_s.node;
                    zf_node = zfn;
                    aw_mem_val = word_from_node_abs(rn, nodes.len());
                }
            }
            if !write_mem_abs_exec(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, overrides, ov_len, width, aw_mem_val, &mc) {
                return false;
            }
            let regs_eq = core.regs;
            let mut regs_ne = core.regs;
            write_reg_abs_exec(&mut regs_ne, 0, width, true, aw_d, Ghost(nodes@.len() as int));
            core.regs = merge_abs_regs_exec(&regs_eq, &regs_ne, Ghost(nodes@.len() as int));
            core.flags = sf_out;
            core.rip = fallthrough;
            let post_core = *core;
            let post_ov_len = *ov_len;
            proof {
                reveal(spec_step_rmw_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_rmw_obs_ct);
                reveal(spec_write_loc_ct);
                reveal(spec_write_mem_rel);
                let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                let new_ovs = overrides@.subrange(0, post_ov_len as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, post_core, new_ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_rmw_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    assert(spec_mem_access_valid(nodes@, regions@, width, mc, env));
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
                    let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                    let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
                    let sw_d_ex = spec_read_loc_ct(rel_pre, DstLoc::MemLoc(ea), width, has_rex).unwrap();
                    let sw_s_ex = spec_read_reg_rel(rel_pre.regs, src_reg, width, has_rex);
                    let sw_acc_ex = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
                    let _ = spec_instantiate_word(nodes@, aw_acc, env);
                    let _ = spec_instantiate_word(nodes@, aw_d, env);
                    let _ = spec_instantiate_word(nodes@, aw_s, env);
                    lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_acc, env), sw_acc_ex, width);
                    lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_d, env), sw_d_ex, width);
                    let v_acc = spec_word_to_public(sw_acc_ex, width).unwrap();
                    let vd = spec_word_to_public(sw_d_ex, width).unwrap();
                    let n_acc = spec_eval_node(nodes@, h_acc.node as nat, env);
                    let nd = spec_eval_node(nodes@, h_d.node as nat, env);
                    lemma_isa_width_mask_invariance(width, v_acc, n_acc, vd, nd);
                    assert(spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, false) == spec_compute_alu(AluOp::Cmp, width, n_acc, nd, false, false));
                    let (_, f_out) = spec_compute_alu(AluOp::Cmp, width, v_acc, vd, false, false);
                    let eq = f_out.zf;
                    let rf_cmp = RelFlags {
                        cf: SecBit::Public(f_out.cf),
                        pf: SecBit::Public(f_out.pf),
                        af: SecBit::Public(f_out.af),
                        zf: SecBit::Public(f_out.zf),
                        sf: SecBit::Public(f_out.sf),
                        of: SecBit::Public(f_out.of),
                        df: rel_pre.flags.df,
                    };
                    assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, old(core).flags.df, env), rel_pre.flags.df));
                    assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_cmp));
                    let sw_w_ex = if eq { sw_s_ex } else { sw_d_ex };
                    if ite_ok {
                        lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_s, env), sw_s_ex, width);
                        let vs = spec_word_to_public(sw_s_ex, width).unwrap();
                        let rn = hint.res_node.unwrap();
                        lemma_eval_ite_node(nodes@, num_vars as int, rn as nat, AbsFlagPub::Sym(zf_node), hs_node, h_d.node, env);
                        assert(spec_instantiate_flag(nodes@, sf_out.zf, env) == SecBit::Public(spec_eval_abs_flag_pub(nodes@, AbsFlagPub::Sym(zf_node), env)));
                        assert(spec_eval_abs_flag_pub(nodes@, AbsFlagPub::Sym(zf_node), env) == eq);
                        let n_ite = spec_eval_node(nodes@, rn as nat, env);
                        if eq {
                            lemma_public_masked_eq_word_subsumes(sw_s_ex, vs, n_ite, width);
                        } else {
                            lemma_public_masked_eq_word_subsumes(sw_d_ex, vd, n_ite, width);
                        }
                    }
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_mem_val, env), sw_w_ex, width));
                    let regs_acc = if eq {
                        rel_pre.regs
                    } else {
                        spec_write_reg_rel(rel_pre.regs, 0u8, width, true, sw_d_ex)
                    };
                    let rel_acc = SpecRelState { regs: regs_acc, ..rel_pre };
                    assert(spec_write_mem_rel(rel_acc, ea, width, sw_w_ex) == spec_write_mem_rel(rel_pre, ea, width, sw_w_ex));
                    let rel_step = spec_step_rmw_ct(inst, inst_len, rel_pre).unwrap();
                    let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
                    lemma_instantiate_rel_sync_core_and_perms(
                        nodes@, regions@,
                        post_core.regs@, post_core.flags, post_core.rip,
                        old(core).regs@, old(core).flags, old(core).rip,
                        old_ovs, new_ovs, env, rel_step.mem,
                    );
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, 0u8, width, true,
                        spec_instantiate_word(nodes@, aw_d, env), sw_d_ex,
                    );
                    let inst_post_regs = spec_instantiate_regs(nodes@, post_core.regs@, env);
                    let inst_eq_regs = spec_instantiate_regs(nodes@, regs_eq@, env);
                    let inst_ne_regs = spec_instantiate_regs(nodes@, regs_ne@, env);
                    assert forall|i: int| 0 <= i < 128 implies #[trigger] sec_byte_subsumes(inst_post_regs[i], rel_step.regs[i]) by {
                        if eq {
                            assert(inst_eq_regs[i] == rel_pre.regs[i]);
                            assert(rel_step.regs[i] == rel_pre.regs[i]);
                        } else {
                            lemma_sec_byte_subsumes_trans(inst_post_regs[i], inst_ne_regs[i], rel_step.regs[i]);
                        }
                    };
                    assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rel_step.flags));
                    lemma_mem_write_preserves_invs(
                        nodes@, regions@, bctx.region_invs@, env, env_post,
                        rel_pre, rel_step, inst, inst_len, ea, width,
                    );
                };
            }
            true
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(160)]
pub(crate) fn step_sym_bmi2_adx(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(bound_load) == None,
        matches!(inst, X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. }),
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
            )
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), *final(bound_load), env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_bmi2_adx_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Mulx { width, dst_hi, dst_lo, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_hi >= 16 || dst_lo >= 16 {
                return false;
            }
            let Some(_loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, src, width, fallthrough, hint.mem_src) else {
                return false;
            };
            let Some(_aw_b) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, _loc, width, true) else {
                return false;
            };
            write_reg_abs_exec(&mut core.regs, dst_lo, width, true, word_secret_abs(), Ghost(nodes@.len() as int));
            write_reg_abs_exec(&mut core.regs, dst_hi, width, true, word_secret_abs(), Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_bmi2_adx_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_bmi2_adx_obs_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, *final(core), ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_bmi2_adx_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let r_pre = rel_pre.regs;
                    let (sw_lo, sw_hi) = match (spec_word_to_public(spec_read_reg_rel(r_pre, 2u8, width, true), width), spec_word_to_public(spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, _loc, env), width, true).unwrap(), width)) {
                        (Some(va), Some(vb)) => {
                            let (lo, hi, _) = spec_compute_mul128(false, width, va, vb);
                            (spec_word_from_public(lo), spec_word_from_public(hi))
                        }
                        _ => (spec_word_secret(), spec_word_secret()),
                    };
                    lemma_write_reg_rel_subsumes(r_pre, r_pre, dst_lo, width, true, spec_word_secret(), sw_lo);
                    lemma_write_reg_rel_subsumes(spec_write_reg_rel(r_pre, dst_lo, width, true, spec_word_secret()), spec_write_reg_rel(r_pre, dst_lo, width, true, sw_lo), dst_hi, width, true, spec_word_secret(), sw_hi);
                    lemma_lift_non_mem_write_step(nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs, inst, inst_len, env, spec_step_bmi2_adx_ct(inst, inst_len, rel_pre));
                };
            }
            true
        }
        X86Inst::Adcx { width, dst_reg, src } | X86Inst::Adox { width, dst_reg, src } => {
            if !matches!(width, Width::W32 | Width::W64) || dst_reg >= 16 {
                return false;
            }
            let Some(_loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, src, width, fallthrough, hint.mem_src) else {
                return false;
            };
            let Some(_aw_b) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, _loc, width, true) else {
                return false;
            };
            write_reg_abs_exec(&mut core.regs, dst_reg, width, true, word_secret_abs(), Ghost(nodes@.len() as int));
            if matches!(inst, X86Inst::Adcx { .. }) {
                core.flags = SymFlags { cf: AbsFlag::Secret, ..core.flags };
            } else {
                core.flags = SymFlags { of: AbsFlag::Secret, ..core.flags };
            }
            core.rip = fallthrough;
            proof {
                reveal(spec_step_bmi2_adx_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_bmi2_adx_obs_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, *final(core), ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_bmi2_adx_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let r_pre = rel_pre.regs;
                    let sw_ex = spec_step_bmi2_adx_ct(inst, inst_len, rel_pre).unwrap();
                    let sw_d = spec_read_reg_rel(r_pre, dst_reg, width, true);
                    let sw_s = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, _loc, env), width, true).unwrap();
                    let sw_res = match (
                        spec_word_to_public(sw_d, width),
                        spec_word_to_public(sw_s, width),
                        if matches!(inst, X86Inst::Adcx { .. }) { rel_pre.flags.cf } else { rel_pre.flags.of },
                    ) {
                        (Some(vd), Some(vs), SecBit::Public(cin)) => {
                            let (r, _) = crate::isa::model::spec_compute_adcx_adox(vd, vs, cin, width);
                            spec_word_from_public(r)
                        }
                        _ => spec_word_secret(),
                    };
                    lemma_write_reg_rel_subsumes(r_pre, r_pre, dst_reg, width, true, spec_word_secret(), sw_res);
                    lemma_lift_non_mem_write_step(nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs, inst, inst_len, env, Some(sw_ex));
                };
            }
            true
        }
        _ => false,
    }
}

/// Verified symbolic abstract transformer for all non-terminator `X86Inst` variants
/// whose outputs do not read `ExtStepInput`.
pub fn step_sym_inst(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    bound_load: &mut Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        *old(bound_load) == None,
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && spec_load_bind_step_ok(
                nodes@, regions@, rdata_base, rdata@, steps@,
                old(overrides)@.subrange(0, *old(ov_len) as int),
                bctx, *old(cur_var), *final(cur_var), *old(bound_load), *final(bound_load),
            )
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), *final(bound_load), env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_inst_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let ok = match inst {
        X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
        | X86Inst::Mov { .. } | X86Inst::Movzx { .. } =>
            step_sym_mov_basic(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. } =>
            step_sym_sext_lea(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::AluBin { .. } =>
            step_sym_alu_bin(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::AluUnary { .. } =>
            step_sym_alu_unary(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Shift { .. } =>
            step_sym_shift(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. } =>
            step_sym_dshift_bt(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Mul { .. } | X86Inst::Div { .. } =>
            step_sym_mul_div(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Mulx { .. } | X86Inst::Adcx { .. } | X86Inst::Adox { .. } =>
            step_sym_bmi2_adx(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. } =>
            step_sym_misc_cond(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Push { .. } | X86Inst::Pop { .. } | X86Inst::Leave =>
            step_sym_stack_nonterm(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::PortOut { .. } =>
            step_sym_port_out(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Xchg { .. } =>
            step_sym_xchg(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Xadd { .. } =>
            step_sym_xadd(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Cmpxchg { .. } =>
            step_sym_cmpxchg(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        _ => false,
    };
    if ok {
        proof {
            reveal(spec_step_inst_ct);
        }
    }
    ok
}

// ============================================================================
// External Hardware Input Symbolic Transformer (`PortIn`, `Rdrand`, `Cpuid`, `Rdtsc`)
// ============================================================================

pub proof fn lemma_eval_var_node(nodes: Seq<SymNode>, id: nat, fv: u16, env: PubEnv)
    requires
        id < nodes.len(),
        nodes[id as int] == SymNode::Var(fv),
        (fv as int) < env.vars.len(),
    ensures
        spec_eval_node(nodes, id, env) == env.vars[fv as int],
{
    reveal(spec_eval_node);
}

pub open spec fn spec_is_ext_nonterm_inst(inst: X86Inst) -> bool {
    matches!(
        inst,
        X86Inst::PortIn { .. }
        | X86Inst::Rdrand { .. }
        | X86Inst::Rdseed { .. }
        | X86Inst::Cpuid
        | X86Inst::Rdtsc
    )
}

pub fn is_ext_nonterm_inst(inst: X86Inst) -> (b: bool)
    ensures
        b == spec_is_ext_nonterm_inst(inst),
{
    matches!(
        inst,
        X86Inst::PortIn { .. }
        | X86Inst::Rdrand { .. }
        | X86Inst::Rdseed { .. }
        | X86Inst::Cpuid
        | X86Inst::Rdtsc
    )
}

#[verifier::opaque]
pub open spec fn spec_ext_step_vals(inst: X86Inst, bound_count: nat, ext: ExtStepInput) -> Seq<u64> {
    match inst {
        X86Inst::PortIn { width, .. } =>
            if bound_count == 1 {
                seq![(ext.port_in_val as u64) & spec_width_mask(width)]
            } else {
                Seq::empty()
            },
        X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } =>
            if bound_count == 1 {
                seq![if ext.rng_ok { 1u64 } else { 0u64 }]
            } else {
                Seq::empty()
            },
        X86Inst::Cpuid =>
            if bound_count == 4 {
                seq![
                    ext.cpuid_out.0 as u64,
                    ext.cpuid_out.1 as u64,
                    ext.cpuid_out.2 as u64,
                    ext.cpuid_out.3 as u64,
                ]
            } else {
                Seq::empty()
            },
        X86Inst::Rdtsc =>
            if bound_count == 2 {
                seq![
                    ext.rdtsc_val & 0xffff_ffffu64,
                    (ext.rdtsc_val >> 32u64) & 0xffff_ffffu64,
                ]
            } else {
                Seq::empty()
            },
        _ => Seq::empty(),
    }
}

pub open spec fn spec_bind_ext_vars_env(env: PubEnv, start_var: u16, vals: Seq<u64>) -> PubEnv {
    PubEnv {
        vars: Seq::new(
            env.vars.len(),
            |i: int|
                if (start_var as int) <= i && i < (start_var as int) + (vals.len() as int) {
                    vals[i - (start_var as int)]
                } else {
                    env.vars[i]
                },
        ),
        ..env
    }
}

pub open spec fn spec_ext_vars_decl_ok(
    bctx: StepBlockCtx<'_>,
    old_cur_var: u16,
    new_cur_var: u16,
) -> bool {
    let k = (new_cur_var as int) - (old_cur_var as int);
    0 <= k && k <= 4
    && (k > 0 ==> (
        (bctx.num_entry_vars as int) <= (old_cur_var as int)
        && (new_cur_var as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
        && (forall|t: int| 0 <= t < k ==>
            #[trigger] bctx.fresh_vars@[(old_cur_var as int) - (bctx.num_entry_vars as int) + t]
                == FreshVarDecl::Unconstrained)
    ))
}

pub open spec fn spec_ext_env_ok(
    start_var: u16,
    bound_count: nat,
    inst: X86Inst,
    ext: ExtStepInput,
    env: PubEnv,
) -> bool {
    let vals = spec_ext_step_vals(inst, bound_count, ext);
    vals.len() == bound_count
        && (bound_count > 0 ==> (start_var as int) + (bound_count as int) <= env.vars.len())
        && (forall|t: int| 0 <= t < (bound_count as int) ==>
            #[trigger] env.vars[(start_var as int) + t] == vals[t])
}

pub fn alloc_ext_unconstrained_var_exec(
    nodes: &[SymNode],
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    vn: u16,
) -> (ok: bool)
    ensures
        ok ==> (
            (*final(cur_var) as int) == (*old(cur_var) as int) + 1
            && (bctx.num_entry_vars as int) <= (*old(cur_var) as int)
            && (*final(cur_var) as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && bctx.fresh_vars@[(*old(cur_var) as int) - (bctx.num_entry_vars as int)] == FreshVarDecl::Unconstrained
            && (vn as nat) < nodes@.len()
            && nodes@[vn as int] == SymNode::Var(*old(cur_var))
        ),
{
    let fv = *cur_var;
    if fv < bctx.num_entry_vars || fv == u16::MAX {
        return false;
    }
    let fi = (fv - bctx.num_entry_vars) as usize;
    if fi >= bctx.fresh_vars.len() {
        return false;
    }
    if !matches!(bctx.fresh_vars[fi], FreshVarDecl::Unconstrained) {
        return false;
    }
    if (vn as usize) >= nodes.len() {
        return false;
    }
    match nodes[vn as usize] {
        SymNode::Var(v) => {
            if v != fv {
                return false;
            }
        }
        _ => return false,
    }
    *cur_var = fv + 1;
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(55)]
fn step_sym_cpuid_ext(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
    ensures
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && spec_ext_vars_decl_ok(bctx, *old(cur_var), *final(cur_var))
            && ({
                let k_bound = ((*final(cur_var) as int) - (*old(cur_var) as int)) as nat;
                let ovs = overrides@.subrange(0, ov_len as int);
                spec_ext_step_vals(X86Inst::Cpuid, k_bound, spec_default_ext_input()).len() == k_bound
                && (forall|ext: ExtStepInput| #[trigger] spec_ext_step_vals(X86Inst::Cpuid, k_bound, ext).len() == k_bound)
                && (forall|env: PubEnv, ext: ExtStepInput|
                    #![trigger spec_step_inst_ext_ct(
                        X86Inst::Cpuid, inst_len, ext,
                        spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
                    )]
                    (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_ext_env_ok(*old(cur_var), k_bound, X86Inst::Cpuid, ext, env))
                    ==> ({
                        let rel_pre = spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        let opt_step = spec_step_inst_ext_ct(X86Inst::Cpuid, inst_len, ext, rel_pre);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, ovs, env,
                        );
                        opt_step.is_some()
                            && opt_step.unwrap().mem == rel_pre.mem
                            && spec_step_obs_raw_ct(X86Inst::Cpuid, inst_len, rel_pre).mem_write.is_none()
                            && rel_subsumes(rel_post, opt_step.unwrap())
                    }))
            })
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    let aw_eax = read_reg_abs_exec(&core.regs, 0, Width::W32, true, Ghost(nodes@.len() as int));
    let aw_ecx = read_reg_abs_exec(&core.regs, 1, Width::W32, true, Ghost(nodes@.len() as int));
    let Some(h_eax) = hint.op1_pub else {
        return false;
    };
    if !check_word_pub_masked(nodes, num_vars, steps, aw_eax, Width::W32, h_eax) {
        return false;
    }
    let mut const_leaf_ignores_ecx = false;
    let mut const_leaf_u64: u64 = 0;
    if let SymNode::Const(c) = nodes[h_eax.node as usize] {
        if !cpuid_leaf_uses_ecx((c & 0xffff_ffffu64) as u32) {
            const_leaf_ignores_ecx = true;
            const_leaf_u64 = c;
        }
    }
    if !const_leaf_ignores_ecx {
        let Some(h_ecx) = hint.op2_pub else {
            return false;
        };
        if !check_word_pub_masked(nodes, num_vars, steps, aw_ecx, Width::W32, h_ecx) {
            return false;
        }
    }

    let fv0 = *cur_var;
    let (aw0, aw1, aw2, aw3) = match (
        hint.flag_nodes[0],
        hint.flag_nodes[1],
        hint.flag_nodes[2],
        hint.flag_nodes[3],
    ) {
        (Some(n0), Some(n1), Some(n2), Some(n3)) => {
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, n0) {
                return false;
            }
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, n1) {
                return false;
            }
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, n2) {
                return false;
            }
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, n3) {
                return false;
            }
            (
                word_from_node_width_abs(n0, Width::W32, nodes.len()),
                word_from_node_width_abs(n1, Width::W32, nodes.len()),
                word_from_node_width_abs(n2, Width::W32, nodes.len()),
                word_from_node_width_abs(n3, Width::W32, nodes.len()),
            )
        }
        (None, None, None, None) => (
            word_secret_width_abs(Width::W32),
            word_secret_width_abs(Width::W32),
            word_secret_width_abs(Width::W32),
            word_secret_width_abs(Width::W32),
        ),
        _ => return false,
    };

    write_reg_abs_exec(&mut core.regs, 0, Width::W32, true, aw0, Ghost(nodes@.len() as int));
    write_reg_abs_exec(&mut core.regs, 3, Width::W32, true, aw1, Ghost(nodes@.len() as int));
    write_reg_abs_exec(&mut core.regs, 1, Width::W32, true, aw2, Ghost(nodes@.len() as int));
    write_reg_abs_exec(&mut core.regs, 2, Width::W32, true, aw3, Ghost(nodes@.len() as int));
    core.rip = fallthrough;
    let post_core = *core;
    proof {
        reveal(spec_ext_step_vals);
        reveal(spec_step_inst_ext_ct);
        reveal(spec_step_cpuid_rdtsc_ext_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_cpuid_rdtsc_obs_ct);
        let k_bound = ((*cur_var as int) - (*old(cur_var) as int)) as nat;
        let ovs = overrides@.subrange(0, ov_len as int);
        assert forall|ext: ExtStepInput| #[trigger] spec_ext_step_vals(X86Inst::Cpuid, k_bound, ext).len() == k_bound by {};
        assert forall|env: PubEnv, ext: ExtStepInput|
            #![trigger spec_step_inst_ext_ct(
                X86Inst::Cpuid, inst_len, ext,
                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
            )]
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_ext_env_ok(*old(cur_var), k_bound, X86Inst::Cpuid, ext, env)
            implies ({
                let rel_pre = spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                );
                let opt_step = spec_step_inst_ext_ct(X86Inst::Cpuid, inst_len, ext, rel_pre);
                let rel_post = spec_instantiate_rel(
                    nodes@, regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env,
                );
                opt_step.is_some()
                    && opt_step.unwrap().mem == rel_pre.mem
                    && spec_step_obs_raw_ct(X86Inst::Cpuid, inst_len, rel_pre).mem_write.is_none()
                    && rel_subsumes(rel_post, opt_step.unwrap())
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let _ = spec_instantiate_word(nodes@, aw_eax, env);
            if const_leaf_ignores_ecx {
                lemma_eval_const_node(nodes@, h_eax.node as nat, const_leaf_u64, env);
            } else {
                let _ = spec_instantiate_word(nodes@, aw_ecx, env);
            }
            let v0 = ext.cpuid_out.0 as u64;
            let v1 = ext.cpuid_out.1 as u64;
            let v2 = ext.cpuid_out.2 as u64;
            let v3 = ext.cpuid_out.3 as u64;
            let sw0_s = spec_word_from_public(v0);
            let sw1_s = spec_word_from_public(v1);
            let sw2_s = spec_word_from_public(v2);
            let sw3_s = spec_word_from_public(v3);
            let sw0_g = spec_instantiate_word(nodes@, aw0, env);
            let sw1_g = spec_instantiate_word(nodes@, aw1, env);
            let sw2_g = spec_instantiate_word(nodes@, aw2, env);
            let sw3_g = spec_instantiate_word(nodes@, aw3, env);
            if let (Some(n0), Some(n1), Some(n2), Some(n3)) = (
                hint.flag_nodes[0],
                hint.flag_nodes[1],
                hint.flag_nodes[2],
                hint.flag_nodes[3],
            ) {
                assert(k_bound == 4);
                let vals = spec_ext_step_vals(X86Inst::Cpuid, k_bound, ext);
                assert(env.vars[(fv0 as int) + 0] == vals[0]);
                assert(env.vars[(fv0 as int) + 1] == vals[1]);
                assert(env.vars[(fv0 as int) + 2] == vals[2]);
                assert(env.vars[(fv0 as int) + 3] == vals[3]);
                lemma_eval_var_node(nodes@, n0 as nat, fv0, env);
                lemma_eval_var_node(nodes@, n1 as nat, (fv0 + 1) as u16, env);
                lemma_eval_var_node(nodes@, n2 as nat, (fv0 + 2) as u16, env);
                lemma_eval_var_node(nodes@, n3 as nat, (fv0 + 3) as u16, env);
            }
            assert forall|k: int| 0 <= k < 4 implies sec_byte_subsumes(#[trigger] sw0_g.bytes[k], sw0_s.bytes[k]) by {};
            assert forall|k: int| 0 <= k < 4 implies sec_byte_subsumes(#[trigger] sw1_g.bytes[k], sw1_s.bytes[k]) by {};
            assert forall|k: int| 0 <= k < 4 implies sec_byte_subsumes(#[trigger] sw2_g.bytes[k], sw2_s.bytes[k]) by {};
            assert forall|k: int| 0 <= k < 4 implies sec_byte_subsumes(#[trigger] sw3_g.bytes[k], sw3_s.bytes[k]) by {};
            lemma_write_reg_rel_subsumes(rel_pre.regs, rel_pre.regs, 0u8, Width::W32, true, sw0_g, sw0_s);
            let r1_g = spec_write_reg_rel(rel_pre.regs, 0u8, Width::W32, true, sw0_g);
            let r1_s = spec_write_reg_rel(rel_pre.regs, 0u8, Width::W32, true, sw0_s);
            lemma_write_reg_rel_subsumes(r1_g, r1_s, 3u8, Width::W32, true, sw1_g, sw1_s);
            let r2_g = spec_write_reg_rel(r1_g, 3u8, Width::W32, true, sw1_g);
            let r2_s = spec_write_reg_rel(r1_s, 3u8, Width::W32, true, sw1_s);
            lemma_write_reg_rel_subsumes(r2_g, r2_s, 1u8, Width::W32, true, sw2_g, sw2_s);
            let r3_g = spec_write_reg_rel(r2_g, 1u8, Width::W32, true, sw2_g);
            let r3_s = spec_write_reg_rel(r2_s, 1u8, Width::W32, true, sw2_s);
            lemma_write_reg_rel_subsumes(r3_g, r3_s, 2u8, Width::W32, true, sw3_g, sw3_s);
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
fn step_sym_rdtsc_ext(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
    ensures
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && spec_ext_vars_decl_ok(bctx, *old(cur_var), *final(cur_var))
            && ({
                let k_bound = ((*final(cur_var) as int) - (*old(cur_var) as int)) as nat;
                let ovs = overrides@.subrange(0, ov_len as int);
                spec_ext_step_vals(X86Inst::Rdtsc, k_bound, spec_default_ext_input()).len() == k_bound
                && (forall|ext: ExtStepInput| #[trigger] spec_ext_step_vals(X86Inst::Rdtsc, k_bound, ext).len() == k_bound)
                && (forall|env: PubEnv, ext: ExtStepInput|
                    #![trigger spec_step_inst_ext_ct(
                        X86Inst::Rdtsc, inst_len, ext,
                        spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
                    )]
                    (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_ext_env_ok(*old(cur_var), k_bound, X86Inst::Rdtsc, ext, env))
                    ==> ({
                        let rel_pre = spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        let opt_step = spec_step_inst_ext_ct(X86Inst::Rdtsc, inst_len, ext, rel_pre);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, ovs, env,
                        );
                        opt_step.is_some()
                            && opt_step.unwrap().mem == rel_pre.mem
                            && spec_step_obs_raw_ct(X86Inst::Rdtsc, inst_len, rel_pre).mem_write.is_none()
                            && rel_subsumes(rel_post, opt_step.unwrap())
                    }))
            })
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    let fv0 = *cur_var;
    let (aw_lo, aw_hi) = match (hint.res_node, hint.res_hi_node) {
        (Some(n_lo), Some(n_hi)) => {
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, n_lo) {
                return false;
            }
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, n_hi) {
                return false;
            }
            (
                word_from_node_width_abs(n_lo, Width::W32, nodes.len()),
                word_from_node_width_abs(n_hi, Width::W32, nodes.len()),
            )
        }
        (None, None) => (
            word_secret_width_abs(Width::W32),
            word_secret_width_abs(Width::W32),
        ),
        _ => return false,
    };

    write_reg_abs_exec(&mut core.regs, 0, Width::W32, true, aw_lo, Ghost(nodes@.len() as int));
    write_reg_abs_exec(&mut core.regs, 2, Width::W32, true, aw_hi, Ghost(nodes@.len() as int));
    core.rip = fallthrough;
    let post_core = *core;
    proof {
        reveal(spec_ext_step_vals);
        reveal(spec_step_inst_ext_ct);
        reveal(spec_step_cpuid_rdtsc_ext_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_cpuid_rdtsc_obs_ct);
        let k_bound = ((*cur_var as int) - (*old(cur_var) as int)) as nat;
        let ovs = overrides@.subrange(0, ov_len as int);
        assert forall|ext: ExtStepInput| #[trigger] spec_ext_step_vals(X86Inst::Rdtsc, k_bound, ext).len() == k_bound by {};
        assert forall|env: PubEnv, ext: ExtStepInput|
            #![trigger spec_step_inst_ext_ct(
                X86Inst::Rdtsc, inst_len, ext,
                spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
            )]
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_ext_env_ok(*old(cur_var), k_bound, X86Inst::Rdtsc, ext, env)
            implies ({
                let rel_pre = spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                );
                let opt_step = spec_step_inst_ext_ct(X86Inst::Rdtsc, inst_len, ext, rel_pre);
                let rel_post = spec_instantiate_rel(
                    nodes@, regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env,
                );
                opt_step.is_some()
                    && opt_step.unwrap().mem == rel_pre.mem
                    && spec_step_obs_raw_ct(X86Inst::Rdtsc, inst_len, rel_pre).mem_write.is_none()
                    && rel_subsumes(rel_post, opt_step.unwrap())
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let lo = ext.rdtsc_val & 0xffff_ffffu64;
            let hi = (ext.rdtsc_val >> 32u64) & 0xffff_ffffu64;
            let sw_lo_s = spec_word_from_public(lo);
            let sw_hi_s = spec_word_from_public(hi);
            let sw_lo_g = spec_instantiate_word(nodes@, aw_lo, env);
            let sw_hi_g = spec_instantiate_word(nodes@, aw_hi, env);
            if let (Some(n_lo), Some(n_hi)) = (hint.res_node, hint.res_hi_node) {
                assert(k_bound == 2);
                let vals = spec_ext_step_vals(X86Inst::Rdtsc, k_bound, ext);
                assert(env.vars[(fv0 as int) + 0] == vals[0]);
                assert(env.vars[(fv0 as int) + 1] == vals[1]);
                lemma_eval_var_node(nodes@, n_lo as nat, fv0, env);
                lemma_eval_var_node(nodes@, n_hi as nat, (fv0 + 1) as u16, env);
            }
            assert forall|k: int| 0 <= k < 4 implies sec_byte_subsumes(#[trigger] sw_lo_g.bytes[k], sw_lo_s.bytes[k]) by {};
            assert forall|k: int| 0 <= k < 4 implies sec_byte_subsumes(#[trigger] sw_hi_g.bytes[k], sw_hi_s.bytes[k]) by {};
            lemma_write_reg_rel_subsumes(rel_pre.regs, rel_pre.regs, 0u8, Width::W32, true, sw_lo_g, sw_lo_s);
            let r1_g = spec_write_reg_rel(rel_pre.regs, 0u8, Width::W32, true, sw_lo_g);
            let r1_s = spec_write_reg_rel(rel_pre.regs, 0u8, Width::W32, true, sw_lo_s);
            lemma_write_reg_rel_subsumes(r1_g, r1_s, 2u8, Width::W32, true, sw_hi_g, sw_hi_s);
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn step_sym_ext_inst(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(bctx.region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
        spec_is_ext_nonterm_inst(inst),
    ensures
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && spec_ext_vars_decl_ok(bctx, *old(cur_var), *final(cur_var))
            && ({
                let k_bound = ((*final(cur_var) as int) - (*old(cur_var) as int)) as nat;
                let ovs = overrides@.subrange(0, ov_len as int);
                spec_ext_step_vals(inst, k_bound, spec_default_ext_input()).len() == k_bound
                && (forall|ext: ExtStepInput| #[trigger] spec_ext_step_vals(inst, k_bound, ext).len() == k_bound)
                && (forall|env: PubEnv, ext: ExtStepInput|
                    #![trigger spec_step_inst_ext_ct(
                        inst, inst_len, ext,
                        spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
                    )]
                    (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_ext_env_ok(*old(cur_var), k_bound, inst, ext, env))
                    ==> ({
                        let rel_pre = spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        let opt_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, ovs, env,
                        );
                        opt_step.is_some()
                            && opt_step.unwrap().mem == rel_pre.mem
                            && spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write.is_none()
                            && rel_subsumes(rel_post, opt_step.unwrap())
                    }))
            })
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::PortIn { width, port } => {
            if matches!(width, Width::W64) {
                return false;
            }
            let aw_dx = read_reg_abs_exec(&core.regs, 2, Width::W16, true, Ghost(nodes@.len() as int));
            if let PortOperand::Dx = port {
                let Some(h_dx) = hint.op1_pub else {
                    return false;
                };
                if !check_word_pub_masked(nodes, num_vars, steps, aw_dx, Width::W16, h_dx) {
                    return false;
                }
            }
            let fv0 = *cur_var;
            let aw_in = match hint.res_node {
                Some(vn) => {
                    if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, vn) {
                        return false;
                    }
                    word_from_node_width_abs(vn, width, nodes.len())
                }
                None => word_secret_width_abs(width),
            };
            write_reg_abs_exec(&mut core.regs, 0, width, true, aw_in, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_ext_step_vals);
                reveal(spec_step_inst_ext_ct);
                reveal(spec_step_port_in_ext_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_port_io_obs_ct);
                let k_bound = ((*cur_var as int) - (*old(cur_var) as int)) as nat;
                let post_core = *core;
                let ovs = overrides@.subrange(0, ov_len as int);
                assert forall|ext: ExtStepInput| #[trigger] spec_ext_step_vals(inst, k_bound, ext).len() == k_bound by {};
                assert forall|env: PubEnv, ext: ExtStepInput|
                    #![trigger spec_step_inst_ext_ct(
                        inst, inst_len, ext,
                        spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
                    )]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_ext_env_ok(*old(cur_var), k_bound, inst, ext, env)
                    implies ({
                        let rel_pre = spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        let opt_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env,
                        );
                        opt_step.is_some()
                            && opt_step.unwrap().mem == rel_pre.mem
                            && spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write.is_none()
                            && rel_subsumes(rel_post, opt_step.unwrap())
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    if let PortOperand::Dx = port {
                        let _ = spec_instantiate_word(nodes@, aw_dx, env);
                    }
                    let in_val = (ext.port_in_val as u64) & spec_width_mask(width);
                    let sw_spec = spec_word_from_public(in_val);
                    let sw_gen = spec_instantiate_word(nodes@, aw_in, env);
                    if let Some(vn) = hint.res_node {
                        assert(k_bound == 1);
                        assert(env.vars[(fv0 as int) + 0] == spec_ext_step_vals(inst, k_bound, ext)[0]);
                        lemma_eval_var_node(nodes@, vn as nat, fv0, env);
                        assert(spec_eval_node(nodes@, vn as nat, env) == in_val);
                        assert forall|k: int| 0 <= k < width.spec_bytes() implies
                            sec_byte_subsumes(#[trigger] sw_gen.bytes[k], sw_spec.bytes[k])
                        by {};
                    } else {
                        assert forall|k: int| 0 <= k < width.spec_bytes() implies
                            sec_byte_subsumes(#[trigger] sw_gen.bytes[k], sw_spec.bytes[k])
                        by {};
                    }
                    lemma_write_reg_rel_subsumes(rel_pre.regs, rel_pre.regs, 0u8, width, true, sw_gen, sw_spec);
                };
            }
            true
        }
        X86Inst::Rdrand { width, dst_reg } | X86Inst::Rdseed { width, dst_reg } => {
            if matches!(width, Width::W8) || dst_reg >= 16 {
                return false;
            }
            let fv0 = *cur_var;
            let new_cf = match hint.res_node {
                Some(vn) => {
                    if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, vn) {
                        return false;
                    }
                    AbsFlag::Sym(vn)
                }
                None => AbsFlag::Secret,
            };
            let aw_sec = word_secret_abs();
            write_reg_abs_exec(&mut core.regs, dst_reg, width, true, aw_sec, Ghost(nodes@.len() as int));
            core.flags = SymFlags {
                cf: new_cf,
                pf: AbsFlag::Const(false),
                af: AbsFlag::Const(false),
                zf: AbsFlag::Const(false),
                sf: AbsFlag::Const(false),
                of: AbsFlag::Const(false),
                df: core.flags.df,
                if_flag: core.flags.if_flag,
            };
            core.rip = fallthrough;
            proof {
                reveal(spec_ext_step_vals);
                reveal(spec_step_inst_ext_ct);
                reveal(spec_step_hw_rng_ext_ct);
                reveal(spec_step_obs_raw_ct);
                let k_bound = ((*cur_var as int) - (*old(cur_var) as int)) as nat;
                let post_core = *core;
                let ovs = overrides@.subrange(0, ov_len as int);
                assert forall|ext: ExtStepInput| #[trigger] spec_ext_step_vals(inst, k_bound, ext).len() == k_bound by {};
                assert forall|env: PubEnv, ext: ExtStepInput|
                    #![trigger spec_step_inst_ext_ct(
                        inst, inst_len, ext,
                        spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
                    )]
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_ext_env_ok(*old(cur_var), k_bound, inst, ext, env)
                    implies ({
                        let rel_pre = spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        let opt_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env,
                        );
                        opt_step.is_some()
                            && opt_step.unwrap().mem == rel_pre.mem
                            && spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write.is_none()
                            && rel_subsumes(rel_post, opt_step.unwrap())
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let sw_gen = spec_instantiate_word(nodes@, aw_sec, env);
                    if let Some(vn) = hint.res_node {
                        assert(k_bound == 1);
                        assert(env.vars[(fv0 as int) + 0] == spec_ext_step_vals(inst, k_bound, ext)[0]);
                        lemma_eval_var_node(nodes@, vn as nat, fv0, env);
                        assert(spec_eval_flag_node(nodes@, vn as nat, env) == ext.rng_ok);
                    }
                    assert forall|k: int| 0 <= k < width.spec_bytes() implies
                        sec_byte_subsumes(#[trigger] sw_gen.bytes[k], spec_word_secret().bytes[k])
                    by {};
                    lemma_write_reg_rel_subsumes(rel_pre.regs, rel_pre.regs, dst_reg, width, true, sw_gen, spec_word_secret());
                };
            }
            true
        }
        X86Inst::Cpuid => step_sym_cpuid_ext(
            nodes, num_vars, regions, steps, rdata_base, rdata,
            core, overrides, ov_len, bctx, cur_var, inst_len, hint,
        ),
        X86Inst::Rdtsc => step_sym_rdtsc_ext(
            nodes, num_vars, regions, steps, rdata_base, rdata,
            core, overrides, ov_len, bctx, cur_var, inst_len, hint,
        ),
        _ => false,
    }
}

/// Single-trace concrete external values for `Rdrand`/`Rdseed` (M2 safety only, `s1 == s2`).
/// Binds `CF = ext.rng_ok` (optional) and/or `dst_reg = raw_val` (optional) as fresh public vars.
#[verifier::opaque]
pub open spec fn spec_hw_rng_st_vals(
    inst: X86Inst,
    has_cf_var: bool,
    has_val_var: bool,
    ext: ExtStepInput,
    s: SpecConcreteState,
) -> Seq<u64> {
    match inst {
        X86Inst::Rdrand { width, .. } | X86Inst::Rdseed { width, .. } => {
            let ok_u64 = if ext.rng_ok { 1u64 } else { 0u64 };
            let raw_val = if ext.rng_ok {
                s.rng_tape[s.rng_pos] & spec_width_mask(width)
            } else {
                0u64
            };
            if has_cf_var && has_val_var {
                seq![ok_u64, raw_val]
            } else if has_cf_var {
                seq![ok_u64]
            } else if has_val_var {
                seq![raw_val]
            } else {
                Seq::empty()
            }
        }
        _ => Seq::empty(),
    }
}

pub open spec fn spec_hw_rng_st_env_ok(
    start_var: u16,
    inst: X86Inst,
    has_cf_var: bool,
    has_val_var: bool,
    ext: ExtStepInput,
    s: SpecConcreteState,
    env: PubEnv,
) -> bool {
    let vals = spec_hw_rng_st_vals(inst, has_cf_var, has_val_var, ext, s);
    (vals.len() > 0 ==> (start_var as int) + (vals.len() as int) <= env.vars.len())
        && (forall|t: int| 0 <= t < vals.len() ==>
            #[trigger] env.vars[(start_var as int) + t] == vals[t])
}

/// Single-trace M2-only symbolic step for `Rdrand` / `Rdseed` when `hint.res_hi_node` is `Some(vn_val)`.
/// Never used in M1 or M3 (where `s1.rng_tape` and `s2.rng_tape` may differ).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn step_sym_hw_rng_single_trace(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &[TrackedMemByte],
    ov_len: usize,
    bctx: StepBlockCtx<'_>,
    cur_var: &mut u16,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, ov_len as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, overrides@.subrange(0, ov_len as int)),
        matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }),
    ensures
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && spec_ext_vars_decl_ok(bctx, *old(cur_var), *final(cur_var))
            && ({
                let k_bound = ((*final(cur_var) as int) - (*old(cur_var) as int)) as nat;
                let has_cf = hint.res_node.is_some();
                let has_val = hint.res_hi_node.is_some();
                let ovs = overrides@.subrange(0, ov_len as int);
                (forall|ext: ExtStepInput, s: SpecConcreteState|
                    #[trigger] spec_hw_rng_st_vals(inst, has_cf, has_val, ext, s).len() == k_bound)
                && (forall|env: PubEnv, param_env: Seq<u8>, ext: ExtStepInput, s: SpecConcreteState|
                    #![trigger
                        eval_inst_ext_spec(inst, inst_len, ext, s),
                        rel_matches(
                            spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
                            param_env,
                            s,
                        )
                    ]
                    (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                        && spec_hw_rng_st_env_ok(*old(cur_var), inst, has_cf, has_val, ext, s, env)
                        && rel_matches(
                            spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
                            param_env,
                            s,
                        ))
                    ==> ({
                        let opt_c = eval_inst_ext_spec(inst, inst_len, ext, s);
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, ovs, env,
                        );
                        opt_c.is_some()
                            && opt_c.unwrap().0.mem == s.mem
                            && opt_c.unwrap().0.mem_readable == s.mem_readable
                            && opt_c.unwrap().0.mem_writable == s.mem_writable
                            && opt_c.unwrap().0.mem_sink == s.mem_sink
                            && opt_c.unwrap().0.mem_dma == s.mem_dma
                            && opt_c.unwrap().1.mem_write.is_none()
                            && rel_matches(rel_post, param_env, opt_c.unwrap().0)
                    }))
            })
        ),
{
    let (width, dst_reg) = match inst {
        X86Inst::Rdrand { width, dst_reg } | X86Inst::Rdseed { width, dst_reg } => (width, dst_reg),
        _ => return false,
    };
    if matches!(width, Width::W8) || dst_reg >= 16 {
        return false;
    }
    let fallthrough = core.rip.wrapping_add(inst_len);
    let fv_cf = *cur_var;
    let new_cf = match hint.res_node {
        Some(vn) => {
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, vn) {
                return false;
            }
            AbsFlag::Sym(vn)
        }
        None => AbsFlag::Secret,
    };
    let fv_val = *cur_var;
    let aw_dst = match hint.res_hi_node {
        Some(vn_val) => {
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, vn_val) {
                return false;
            }
            word_from_node_width_abs(vn_val, width, nodes.len())
        }
        None => word_secret_abs(),
    };
    write_reg_abs_exec(&mut core.regs, dst_reg, width, true, aw_dst, Ghost(nodes@.len() as int));
    core.flags = SymFlags {
        cf: new_cf,
        pf: AbsFlag::Const(false),
        af: AbsFlag::Const(false),
        zf: AbsFlag::Const(false),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    core.rip = fallthrough;
    proof {
        reveal(spec_hw_rng_st_vals);
        reveal(eval_inst_ext_spec);
        reveal(eval_hw_rng_spec);
        reveal(spec_attach_sink_obs_concrete);
        let k_bound = ((*cur_var as int) - (*old(cur_var) as int)) as nat;
        let has_cf = hint.res_node.is_some();
        let has_val = hint.res_hi_node.is_some();
        let post_core = *core;
        let ovs = overrides@.subrange(0, ov_len as int);
        assert forall|ext: ExtStepInput, s: SpecConcreteState|
            #[trigger] spec_hw_rng_st_vals(inst, has_cf, has_val, ext, s).len() == k_bound
        by {};
        assert forall|env: PubEnv, param_env: Seq<u8>, ext: ExtStepInput, s: SpecConcreteState|
            #![trigger
                eval_inst_ext_spec(inst, inst_len, ext, s),
                rel_matches(
                    spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
                    param_env,
                    s,
                )
            ]
            (spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                && spec_hw_rng_st_env_ok(*old(cur_var), inst, has_cf, has_val, ext, s, env)
                && rel_matches(
                    spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env),
                    param_env,
                    s,
                ))
            implies ({
                let opt_c = eval_inst_ext_spec(inst, inst_len, ext, s);
                let rel_post = spec_instantiate_rel(
                    nodes@, regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env,
                );
                opt_c.is_some()
                    && opt_c.unwrap().0.mem == s.mem
                    && opt_c.unwrap().0.mem_readable == s.mem_readable
                    && opt_c.unwrap().0.mem_writable == s.mem_writable
                    && opt_c.unwrap().0.mem_sink == s.mem_sink
                    && opt_c.unwrap().0.mem_dma == s.mem_dma
                    && opt_c.unwrap().1.mem_write.is_none()
                    && rel_matches(rel_post, param_env, opt_c.unwrap().0)
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let rel_post = spec_instantiate_rel(nodes@, regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env);
            let vals = spec_hw_rng_st_vals(inst, has_cf, has_val, ext, s);
            let raw_val = if ext.rng_ok {
                s.rng_tape[s.rng_pos] & spec_width_mask(width)
            } else {
                0u64
            };
            if let Some(vn) = hint.res_node {
                assert(env.vars[(*old(cur_var) as int) + 0] == vals[0]);
                lemma_eval_var_node(nodes@, vn as nat, fv_cf, env);
                assert(spec_eval_flag_node(nodes@, vn as nat, env) == ext.rng_ok);
            }
            let sw = spec_instantiate_word(nodes@, aw_dst, env);
            if let Some(vn_val) = hint.res_hi_node {
                let v_idx: int = if has_cf { 1int } else { 0int };
                assert(fv_val as int == (*old(cur_var) as int) + v_idx);
                assert(env.vars[(*old(cur_var) as int) + v_idx] == vals[v_idx]);
                lemma_eval_var_node(nodes@, vn_val as nat, fv_val, env);
                assert(spec_eval_node(nodes@, vn_val as nat, env) == raw_val);
                assert forall|k: int| 0 <= k < width.spec_bytes() implies
                    sec_byte_matches(#[trigger] sw.bytes[k], param_env, spec_extract_byte(raw_val, k))
                by {
                    assert(sw.bytes[k] == SecByte::Public(spec_extract_byte(spec_eval_node(nodes@, vn_val as nat, env), k)));
                };
            } else {
                assert forall|k: int| 0 <= k < width.spec_bytes() implies
                    sec_byte_matches(#[trigger] sw.bytes[k], param_env, spec_extract_byte(raw_val, k))
                by {};
            }
            lemma_write_reg_rel_sound(rel_pre.regs, param_env, s.regs, dst_reg, width, true, sw, raw_val);
            let s_next = eval_inst_ext_spec(inst, inst_len, ext, s).unwrap().0;
            assert(rel_post.regs =~= spec_write_reg_rel(rel_pre.regs, dst_reg, width, true, sw));
            assert(s_next.regs == spec_write_reg_concrete(s.regs, dst_reg, width, true, raw_val));
            assert(flags_match(rel_post.flags, s_next.flags));
            assert(sec_bit_matches(rel_post.if_flag, s_next.if_flag));
            assert(rel_post.mem == rel_pre.mem);
            assert(rel_post.mem_readable == rel_pre.mem_readable);
            assert(rel_post.mem_writable == rel_pre.mem_writable);
            assert(rel_post.mem_sink == rel_pre.mem_sink);
            assert(rel_post.mem_dma == rel_pre.mem_dma);
        };
    }
    true
}

} // verus!
