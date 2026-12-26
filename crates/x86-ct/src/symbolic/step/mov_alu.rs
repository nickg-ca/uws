//! Symbolic transformers for `Mov`, sign-extension, `Lea`, binary ALU, and unary ALU instructions.

use super::mem::*;
use super::operands::*;
use super::state::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use crate::symbolic::domain::*;
use vstd::prelude::*;

verus! {

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn step_sym_mov_reg_from_mem_exec(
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
    width: Width,
    has_rex: bool,
    dst_r: u8,
    src_addr: MemAddr,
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
        inst == (X86Inst::Mov { width, has_rex, dst: RegOrMem::Reg(dst_r), src_op: Operand::Mem(src_addr) }),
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
                        spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    if dst_r >= 16 {
        return false;
    }
    let Some(mc) = hint.mem_src else {
        return false;
    };
    let fallthrough = core.rip.wrapping_add(inst_len);
    if !check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, src_addr, fallthrough, &mc) {
        return false;
    }
    if !check_mem_access_in_bounds(nodes, num_vars, regions, rdata_base, rdata, steps, width, &mc) {
        return false;
    }
    let Some(aw) = read_mem_abs_exec(
        nodes, num_vars, regions, steps, rdata_base, rdata,
        overrides, *ov_len, bctx, cur_var, bound_load, width, &mc,
    ) else {
        return false;
    };
    if let Some(flb) = *bound_load {
        memoize_fresh_load_overrides_exec(
            nodes, num_vars, regions, steps, rdata_base, rdata,
            overrides, ov_len, width, aw, &mc, flb,
        );
    }
    write_reg_abs_exec(&mut core.regs, dst_r, width, has_rex, aw, Ghost(nodes@.len() as int));
    core.rip = fallthrough;
    proof {
        reveal(spec_step_mov_basic_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_mov_basic_obs_ct);
        reveal(spec_write_loc_ct);
        let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
        let final_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
        assert forall|env: PubEnv|
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, *final(bound_load), env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                );
                spec_rel_step_post_ok(
                    nodes@, regions@, bctx.region_invs@, *final(core), final_ovs,
                    inst, inst_len, env, rel_pre,
                    spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
            assert(spec_eval_addr_ct(rel_pre, src_addr, fallthrough) == Some(ea));
            assert(spec_resolve_rm_ct(rel_pre, RegOrMem::Reg(dst_r), width, fallthrough) == Some((DstLoc::RegLoc(dst_r), None)));
            assert(spec_read_mem_rel(rel_pre, ea, width).is_some());
            let sw_exact = spec_read_mem_rel(rel_pre, ea, width).unwrap();
            assert(spec_read_operand_ct(rel_pre, Operand::Mem(src_addr), width, has_rex, fallthrough) == Some((sw_exact, Some((ea, spec_width_u8(width))))));
            let opt_step = spec_step_mov_basic_ct(inst, inst_len, rel_pre);
            assert(opt_step.is_some());
            let rel_step = opt_step.unwrap();
            let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
            lemma_sync_rw_pub_mem_unchanged(
                nodes@, regions@,
                final(core).regs@, final(core).flags, final(core).rip,
                old(core).regs@, old(core).flags, old(core).rip,
                old_ovs, env,
            );
            lemma_write_reg_rel_subsumes(
                rel_pre.regs, rel_pre.regs, dst_r, width, has_rex,
                spec_instantiate_word(nodes@, aw, env), sw_exact,
            );
            let rel_post = spec_instantiate_rel(
                nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, final_ovs, env_post,
            );
            let rel_post_env = spec_instantiate_rel(
                nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, final_ovs, env,
            );
            let rel_pre_same_regs = spec_instantiate_rel(
                nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, old_ovs, env,
            );
            assert(rel_post.rip == rel_step.rip);
            assert(rel_post.irq_handler_rip == rel_step.irq_handler_rip);
            assert(rel_post.flags == rel_step.flags);
            assert(rel_post.if_flag == rel_step.if_flag);
            assert(rel_post.mem_readable == rel_step.mem_readable);
            assert(rel_post.mem_writable == rel_step.mem_writable);
            assert(rel_post.mem_sink == rel_step.mem_sink);
            assert(rel_post.mem_dma == rel_step.mem_dma);
            assert forall|i: int| 0 <= i < 128 implies sec_byte_subsumes(#[trigger] rel_post.regs[i], rel_step.regs[i]) by {
                assert(rel_post.regs[i] == spec_write_reg_rel(rel_pre.regs, dst_r, width, has_rex, spec_instantiate_word(nodes@, aw, env))[i]);
            };
            assert forall|a: u64| #[trigger] rel_step.mem_readable[a] implies
                sec_byte_subsumes(rel_post.mem[a], rel_step.mem[a])
            by {
                lemma_all_u64_contains(a);
                assert(rel_pre.mem_readable[a]);
                assert(rel_step.mem[a] == rel_pre.mem[a]);
                if final(bound_load).is_some() {
                    let ra = choose|ra: int| 0 <= ra < regions@.len() && spec_region_contains(
                        spec_region_base(nodes@, #[trigger] regions@[ra], env),
                        spec_region_len(nodes@, regions@[ra], env),
                        a,
                    );
                    assert forall|j: int| 0 <= j < regions@.len() implies (
                        spec_region_base(nodes@, #[trigger] regions@[j], env_post) == spec_region_base(nodes@, regions@[j], env)
                        && spec_region_len(nodes@, regions@[j], env_post) == spec_region_len(nodes@, regions@[j], env)
                    ) by {
                        lemma_eval_node_same_sym(nodes@, regions@[j].base_node as nat, env_post, env);
                        lemma_eval_node_same_sym(nodes@, regions@[j].len_node as nat, env_post, env);
                    };
                    lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, old_ovs, env, ra, a, 0);
                    lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, final_ovs, env_post, ra, a, 0);
                    lemma_scan_region_byte_exact(nodes@, regions@, rdata_base, rdata@, final_ovs, env, ra, a, 0);
                    let reg = regions@[ra];
                    let base = spec_region_base(nodes@, reg, env);
                    if spec_region_uses_overrides(reg.kind) {
                        let qo = (a as int) - (base as int);
                        if spec_lookup_override_opt(final_ovs, ra as u8, qo)
                            != spec_lookup_override_opt(old_ovs, ra as u8, qo)
                        {
                            match spec_lookup_override_opt(final_ovs, ra as u8, qo) {
                                Some(ab) => {
                                    if let AbsByte::PubExpr { node, .. } = ab {
                                        lemma_eval_node_same_sym(nodes@, node as nat, env_post, env);
                                    }
                                    assert(rel_post.mem[a] == rel_post_env.mem[a]);
                                    assert(rel_pre_same_regs.mem_readable == rel_pre.mem_readable);
                                    assert(rel_pre_same_regs.mem[a] == rel_pre.mem[a]);
                                    assert(sec_byte_subsumes(rel_post_env.mem[a], rel_pre_same_regs.mem[a]));
                                }
                                None => {
                                    assert(false);
                                }
                            }
                        } else if let Some(ab) = spec_lookup_override_opt(final_ovs, ra as u8, qo) {
                            if let AbsByte::PubExpr { node, .. } = ab {
                                lemma_eval_node_same_sym(nodes@, node as nat, env_post, env);
                            }
                            assert(rel_post.mem[a] == rel_pre.mem[a]);
                        } else if spec_region_default_is_pub(reg.default_class, qo) {
                            assert(rel_pre.mem[a] == SecByte::Public(env.rw_pub_mem[a]));
                            assert(env_post.rw_pub_mem[a] == env.rw_pub_mem[a]);
                            assert(rel_post.mem[a] == rel_pre.mem[a]);
                        } else {
                            assert(rel_post.mem[a] == rel_pre.mem[a]);
                        }
                    } else if let RegionKind::StackRetAddr { ret_node } = reg.kind {
                        lemma_eval_node_same_sym(nodes@, ret_node as nat, env_post, env);
                        assert(rel_post.mem[a] == rel_pre.mem[a]);
                    } else {
                        assert(rel_post.mem[a] == rel_pre.mem[a]);
                    }
                } else {
                    assert(final_ovs == old_ovs);
                    assert(rel_post.mem[a] == rel_pre.mem[a]);
                }
            };
            lemma_no_mem_write_preserves_invs(
                nodes@, regions@, bctx.region_invs@, env, env_post, rel_pre, rel_step, inst, inst_len,
            );
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) fn step_sym_mov_basic(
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
        matches!(
            inst,
            X86Inst::Nop | X86Inst::Lfence | X86Inst::Cld | X86Inst::Std | X86Inst::Cli | X86Inst::Sti
            | X86Inst::Mov { .. } | X86Inst::Movzx { .. }
        ),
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
                        spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Nop | X86Inst::Lfence => {
            core.rip = fallthrough;
            proof {
                reveal(spec_step_mov_basic_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_mov_basic_obs_ct);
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
                            spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                        inst, inst_len, env, spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        X86Inst::Cld => {
            core.flags = SymFlags { df: AbsFlag::Const(false), ..core.flags };
            core.rip = fallthrough;
            proof {
                reveal(spec_step_mov_basic_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_mov_basic_obs_ct);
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
                            spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                        inst, inst_len, env, spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        X86Inst::Std => {
            core.flags = SymFlags { df: AbsFlag::Const(true), ..core.flags };
            core.rip = fallthrough;
            proof {
                reveal(spec_step_mov_basic_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_mov_basic_obs_ct);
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
                            spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                        inst, inst_len, env, spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        X86Inst::Cli => {
            core.flags = SymFlags { if_flag: AbsFlag::Const(false), ..core.flags };
            core.rip = fallthrough;
            let post_core = *core;
            let post_bound_load = *bound_load;
            proof {
                reveal(spec_step_mov_basic_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_mov_basic_obs_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, post_bound_load, env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, post_core, ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), post_core, ovs,
                        inst, inst_len, env, spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        X86Inst::Sti => {
            core.flags = SymFlags { if_flag: AbsFlag::Const(true), ..core.flags };
            core.rip = fallthrough;
            let post_core = *core;
            let post_bound_load = *bound_load;
            proof {
                reveal(spec_step_mov_basic_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_mov_basic_obs_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, post_bound_load, env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, post_core, ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), post_core, ovs,
                        inst, inst_len, env, spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        X86Inst::Mov { width, has_rex, dst, src_op } => {
            if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
                return false;
            }
            if let (RegOrMem::Reg(dst_r), Operand::Mem(src_addr)) = (dst, src_op) {
                return step_sym_mov_reg_from_mem_exec(
                    nodes, num_vars, regions, steps, rdata_base, rdata,
                    core, overrides, ov_len, bctx, cur_var, bound_load,
                    width, has_rex, dst_r, src_addr, inst, inst_len, hint,
                );
            }
            let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, width, fallthrough, hint.mem_dst) else {
                return false;
            };
            let Some(aw) = read_operand_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, src_op, width, has_rex, fallthrough, hint.mem_src) else {
                return false;
            };
            let sf = core.flags;
            if !write_loc_sym(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, aw, sf, fallthrough) {
                return false;
            }
            proof {
                reveal(spec_step_mov_basic_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_mov_basic_obs_ct);
                let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                let final_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                        );
                        spec_rel_step_post_ok(
                            nodes@, regions@, bctx.region_invs@, *final(core), final_ovs,
                            inst, inst_len, env, rel_pre,
                            spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
                    let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
                    let sw_exact = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap().0;
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, width));
                    assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf, env), rel_pre.flags));
                };
            }
            true
        }
        X86Inst::Movzx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16 || src_width.byte_len() >= dst_width.byte_len() {
                return false;
            }
            let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, src, src_width, fallthrough, hint.mem_src) else {
                return false;
            };
            let Some(aw) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, src_width, src_has_rex) else {
                return false;
            };
            let zaw = zero_extend_abs(aw, src_width, Ghost(nodes@.len() as int));
            write_reg_abs_exec(&mut core.regs, dst_reg, dst_width, true, zaw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_mov_basic_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_mov_basic_obs_ct);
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
                            spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let _ = spec_resolve_rm_ct(rel_pre, src, src_width, fallthrough);
                    let sw_exact = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), src_width, src_has_rex).unwrap();
                    lemma_zero_extend_subsumes(spec_instantiate_word(nodes@, aw, env), sw_exact, src_width, dst_width);
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs,
                        rel_pre.regs,
                        dst_reg,
                        dst_width,
                        true,
                        spec_instantiate_word(nodes@, zaw, env),
                        spec_zero_extend_rel(sw_exact, src_width),
                    );
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                        inst, inst_len, env, spec_step_mov_basic_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        _ => false,
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(45)]
fn step_sym_sext_only(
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
        matches!(inst, X86Inst::Movsx { .. } | X86Inst::Cdqe { .. }),
    ensures
        final(overrides)@ == old(overrides)@,
        *final(ov_len) == *old(ov_len),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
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
                    let rel_post = spec_instantiate_rel(
                        nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip,
                        final(overrides)@.subrange(0, *final(ov_len) as int), env,
                    );
                    spec_step_sext_lea_ct(inst, inst_len, rel_pre).is_some()
                        && rel_subsumes(rel_post, spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap())
                        && spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Movsx { dst_width, src_width, src_has_rex, dst_reg, src } => {
            if dst_reg >= 16 || src_width.byte_len() >= dst_width.byte_len() {
                return false;
            }
            let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, src, src_width, fallthrough, hint.mem_src) else {
                return false;
            };
            let Some(aw) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, src_width, src_has_rex) else {
                return false;
            };
            let mut pub_ok = false;
            let mut out_aw = word_secret_abs();
            if let (Some(h1), Some(rn)) = (hint.op1_pub, hint.res_node) {
                if check_word_pub_masked(nodes, num_vars, steps, aw, src_width, h1)
                    && (rn as usize) < nodes.len()
                    && sym_node_eq(nodes[rn as usize], SymNode::SignExt { src_w: src_width, dst_w: dst_width, a: h1.node })
                {
                    pub_ok = true;
                    out_aw = word_from_node_abs(rn, nodes.len());
                }
            }
            write_reg_abs_exec(&mut core.regs, dst_reg, dst_width, true, out_aw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_sext_lea_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, ovs, env,
                        );
                        spec_step_sext_lea_ct(inst, inst_len, rel_pre).is_some()
                            && rel_subsumes(rel_post, spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap())
                            && spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let _ = spec_resolve_rm_ct(rel_pre, src, src_width, fallthrough);
                    let sw_exact = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), src_width, src_has_rex).unwrap();
                    let exact_out = match spec_word_to_public(sw_exact, src_width) {
                        Some(v) => spec_word_from_public(spec_sign_extend(v, src_width, dst_width)),
                        None => spec_word_secret(),
                    };
                    if pub_ok {
                        let h1 = hint.op1_pub.unwrap();
                        let rn = hint.res_node.unwrap();
                        let sw_gen = spec_instantiate_word(nodes@, aw, env);
                        lemma_subsumes_word_to_public(sw_gen, sw_exact, src_width);
                        let va = spec_word_to_public(sw_exact, src_width).unwrap();
                        let vn = spec_eval_node(nodes@, h1.node as nat, env);
                        lemma_isa_width_mask_invariance(src_width, va, vn, 0u64, 0u64);
                        lemma_eval_sign_ext_node(nodes@, num_vars as int, rn as nat, src_width, dst_width, h1.node, env);
                        assert(spec_sign_extend(va, src_width, dst_width) == spec_eval_node(nodes@, rn as nat, env));
                    }
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, dst_reg, dst_width, true,
                        spec_instantiate_word(nodes@, out_aw, env), exact_out,
                    );
                };
            }
            true
        }
        X86Inst::Cdqe { width } => {
            if matches!(width, Width::W8) {
                return false;
            }
            let src_w = match width {
                Width::W16 => Width::W8,
                Width::W32 => Width::W16,
                _ => Width::W32,
            };
            let aw = read_reg_abs_exec(&core.regs, 0, src_w, true, Ghost(nodes@.len() as int));
            let mut pub_ok = false;
            let mut out_aw = word_secret_abs();
            if let (Some(h1), Some(rn)) = (hint.op1_pub, hint.res_node) {
                if check_word_pub_masked(nodes, num_vars, steps, aw, src_w, h1)
                    && (rn as usize) < nodes.len()
                    && sym_node_eq(nodes[rn as usize], SymNode::SignExt { src_w, dst_w: width, a: h1.node })
                {
                    pub_ok = true;
                    out_aw = word_from_node_abs(rn, nodes.len());
                }
            }
            write_reg_abs_exec(&mut core.regs, 0, width, true, out_aw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_sext_lea_ct);
                let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                assert forall|env: PubEnv|
                    spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                        );
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, ovs, env,
                        );
                        spec_step_sext_lea_ct(inst, inst_len, rel_pre).is_some()
                            && rel_subsumes(rel_post, spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap())
                            && spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let sw_exact = spec_read_reg_rel(rel_pre.regs, 0u8, src_w, true);
                    let exact_out = match spec_word_to_public(sw_exact, src_w) {
                        Some(v) => spec_word_from_public(spec_sign_extend(v, src_w, width)),
                        None => spec_word_secret(),
                    };
                    if pub_ok {
                        let h1 = hint.op1_pub.unwrap();
                        let rn = hint.res_node.unwrap();
                        let _ = spec_instantiate_word(nodes@, aw, env);
                        let va = spec_word_to_public(sw_exact, src_w).unwrap();
                        let vn = spec_eval_node(nodes@, h1.node as nat, env);
                        lemma_isa_width_mask_invariance(src_w, va, vn, 0u64, 0u64);
                        lemma_eval_sign_ext_node(nodes@, num_vars as int, rn as nat, src_w, width, h1.node, env);
                        assert(spec_sign_extend(va, src_w, width) == spec_eval_node(nodes@, rn as nat, env));
                    }
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, 0u8, width, true,
                        spec_instantiate_word(nodes@, out_aw, env), exact_out,
                    );
                };
            }
            true
        }
        _ => false,
    }
}

fn step_sym_cqo_lea(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        matches!(inst, X86Inst::Cqo { .. } | X86Inst::Lea { .. }),
    ensures
        final(overrides)@ == old(overrides)@,
        *final(ov_len) == *old(ov_len),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    let rel_post = spec_instantiate_rel(
                        nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip,
                        final(overrides)@.subrange(0, *final(ov_len) as int), env,
                    );
                    spec_step_sext_lea_ct(inst, inst_len, rel_pre).is_some()
                        && rel_subsumes(rel_post, spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap())
                        && spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Cqo { width } => {
            if matches!(width, Width::W8) {
                return false;
            }
            let aw = read_reg_abs_exec(&core.regs, 0, width, true, Ghost(nodes@.len() as int));
            let mut pub_ok = false;
            let mut out_aw = word_secret_abs();
            if let (Some(h1), Some(rn)) = (hint.op1_pub, hint.res_node) {
                if check_word_pub_masked(nodes, num_vars, steps, aw, width, h1)
                    && (rn as usize) < nodes.len()
                    && sym_node_eq(nodes[rn as usize], SymNode::CqoVal { w: width, a: h1.node })
                {
                    pub_ok = true;
                    out_aw = word_from_node_abs(rn, nodes.len());
                }
            }
            write_reg_abs_exec(&mut core.regs, 2, width, true, out_aw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_sext_lea_ct);
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip,
                            final(overrides)@.subrange(0, *final(ov_len) as int), env,
                        );
                        spec_step_sext_lea_ct(inst, inst_len, rel_pre).is_some()
                            && rel_subsumes(rel_post, spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap())
                            && spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                    })
                by {
                    let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let sw_exact = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
                    let exact_out = match spec_word_to_public(sw_exact, width) {
                        Some(v) => {
                            let neg = (v & spec_width_sign_bit(width)) != 0u64;
                            spec_word_from_public(if neg { spec_width_mask(width) } else { 0u64 })
                        }
                        None => spec_word_secret(),
                    };
                    if pub_ok {
                        let h1 = hint.op1_pub.unwrap();
                        let rn = hint.res_node.unwrap();
                        let _ = spec_instantiate_word(nodes@, aw, env);
                        let va = spec_word_to_public(sw_exact, width).unwrap();
                        let vn = spec_eval_node(nodes@, h1.node as nat, env);
                        lemma_isa_width_mask_invariance(width, va, vn, 0u64, 0u64);
                        lemma_eval_cqo_val_node(nodes@, num_vars as int, rn as nat, width, h1.node, env);
                    }
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, 2u8, width, true,
                        spec_instantiate_word(nodes@, out_aw, env), exact_out,
                    );
                };
            }
            true
        }
        X86Inst::Lea { width, dst_reg, addr } => {
            if dst_reg >= 16 || (!matches!(width, Width::W32) && !matches!(width, Width::W64)) {
                return false;
            }
            let addr_regs_ok = if addr.rip_rel {
                true
            } else {
                let bok = match addr.base { None => true, Some(b) => b < 16 };
                let iok = match addr.index { None => true, Some((ix, sc)) => ix < 16 && (sc == 1 || sc == 2 || sc == 4 || sc == 8) };
                bok && iok
            };
            if !addr_regs_ok {
                return false;
            }
            let mut pub_ok = false;
            let mut out_aw = word_secret_abs();
            if let Some(mc) = hint.mem_src {
                if check_mem_addr_is_node(nodes, num_vars, steps, &core.regs, addr, fallthrough, &mc) {
                    pub_ok = true;
                    out_aw = word_from_node_width_abs(mc.addr_node, width, nodes.len());
                }
            }
            write_reg_abs_exec(&mut core.regs, dst_reg, width, true, out_aw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_sext_lea_ct);
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && spec_regions_env_valid(nodes@, regions@, rdata_base, rdata@, env)
                    implies ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let rel_post = spec_instantiate_rel(
                            nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip,
                            final(overrides)@.subrange(0, *final(ov_len) as int), env,
                        );
                        spec_step_sext_lea_ct(inst, inst_len, rel_pre).is_some()
                            && rel_subsumes(rel_post, spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap())
                            && spec_step_sext_lea_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                    })
                by {
                    let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let exact_out = match spec_eval_addr_ct(rel_pre, addr, fallthrough) {
                        Some(ea) => spec_word_from_public(ea & spec_width_mask(width)),
                        None => spec_word_secret(),
                    };
                    if pub_ok {
                        let mc = hint.mem_src.unwrap();
                        assert(spec_eval_addr_ct(rel_pre, addr, fallthrough) == Some(spec_eval_node(nodes@, mc.addr_node as nat, env)));
                        let ea = spec_eval_node(nodes@, mc.addr_node as nat, env);
                        assert forall|k: int| 0 <= k < width.spec_bytes() implies
                            #[trigger] sec_byte_subsumes(spec_instantiate_word(nodes@, out_aw, env).bytes[k], exact_out.bytes[k])
                        by {
                            lemma_extract_byte_width_mask(ea, width, k);
                        };
                    }
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, dst_reg, width, true,
                        spec_instantiate_word(nodes@, out_aw, env), exact_out,
                    );
                };
            }
            true
        }
        _ => false,
    }
}

pub(crate) fn step_sym_sext_lea(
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
        matches!(inst, X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } | X86Inst::Cqo { .. } | X86Inst::Lea { .. }),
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
                        spec_step_sext_lea_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let ok = match inst {
        X86Inst::Movsx { .. } | X86Inst::Cdqe { .. } =>
            step_sym_sext_only(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Cqo { .. } | X86Inst::Lea { .. } =>
            step_sym_cqo_lea(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, inst, inst_len, hint),
        _ => false,
    };
    if ok {
        proof {
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_sext_lea_obs_ct);
            let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
            assert(final(overrides)@.subrange(0, *final(ov_len) as int) == ovs);
            assert forall|env: PubEnv|
                spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, *final(bound_load), env)
                implies ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, bctx.region_invs@, *final(core), ovs,
                        inst, inst_len, env, rel_pre,
                        spec_step_sext_lea_ct(inst, inst_len, rel_pre),
                    )
                })
            by {
                let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                lemma_lift_non_mem_write_step(
                    nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                    inst, inst_len, env, spec_step_sext_lea_ct(inst, inst_len, rel_pre),
                );
            };
        }
    }
    ok
}

pub(crate) fn check_opt_alu_flag(
    nodes: &[SymNode],
    Ghost(num_vars): Ghost<int>,
    opt_idx: Option<u16>,
    bin_op: AluOp,
    w: Width,
    a: u16,
    b: u16,
    cf_in: AbsFlagPub,
    which: FlagId,
) -> (af: AbsFlag)
    requires
        spec_nodes_wf(nodes@, num_vars),
    ensures
        spec_abs_flag_wf(af, nodes@.len() as int),
        forall|env: PubEnv|
            sec_bit_subsumes(
                #[trigger] spec_instantiate_flag(nodes@, af, env),
                SecBit::Public(
                    spec_pick_arch_flag(
                        spec_compute_alu(
                            bin_op, w,
                            spec_eval_node(nodes@, a as nat, env),
                            spec_eval_node(nodes@, b as nat, env),
                            spec_eval_abs_flag_pub(nodes@, cf_in, env),
                            false,
                        ).1,
                        which,
                    ),
                ),
            ),
{
    if let Some(fn_idx) = opt_idx {
        if (fn_idx as usize) < nodes.len()
            && sym_node_eq(nodes[fn_idx as usize], SymNode::AluFlag { bin_op, w, a, b, cf_in, which })
        {
            proof {
                assert forall|env: PubEnv|
                    sec_bit_subsumes(
                        #[trigger] spec_instantiate_flag(nodes@, AbsFlag::Sym(fn_idx), env),
                        SecBit::Public(
                            spec_pick_arch_flag(
                                spec_compute_alu(
                                    bin_op, w,
                                    spec_eval_node(nodes@, a as nat, env),
                                    spec_eval_node(nodes@, b as nat, env),
                                    spec_eval_abs_flag_pub(nodes@, cf_in, env),
                                    false,
                                ).1,
                                which,
                            ),
                        ),
                    )
                by {
                    lemma_eval_alu_flag_node(nodes@, num_vars, fn_idx as nat, bin_op, w, a, b, cf_in, which, env);
                    reveal(spec_eval_alu_flag);
                };
            }
            return AbsFlag::Sym(fn_idx);
        }
    }
    AbsFlag::Secret
}

#[verifier::rlimit(40)]
fn step_sym_alu_bin_self_clear(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bound_opt: Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    loc: SymDstLoc,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        match inst {
            X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
                spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
                && !(matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)))
                && matches!(bin_op, AluOp::Xor | AluOp::Sub | AluOp::Cmp)
                && match (dst, src_op) {
                    (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                    _ => false,
                }
                && (forall|env: PubEnv|
                    spec_step_env_ok(
                        nodes@, regions@, steps@, rdata_base, rdata@,
                        old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                    )
                    ==> ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let ft = old(core).rip.wrapping_add(inst_len);
                        spec_resolve_rm_ct(rel_pre, dst, width, ft).is_some()
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().0 == spec_eval_sym_loc(nodes@, loc, env)
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().1 == spec_dst_loc_mem_write(spec_eval_sym_loc(nodes@, loc, env), width)
                            && spec_read_operand_ct(rel_pre, src_op, width, has_rex, ft).is_some()
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).is_some()
                    }))
            }
            _ => false,
        },
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let is_cmp_test = matches!(bin_op, AluOp::Cmp | AluOp::Test);
    let sf_out = SymFlags {
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Const(true),
        af: if matches!(bin_op, AluOp::Xor) { AbsFlag::Secret } else { AbsFlag::Const(false) },
        zf: AbsFlag::Const(true),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    if is_cmp_test {
        core.flags = sf_out;
        core.rip = fallthrough;
        proof {
            reveal(spec_step_alu_bin_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_alu_bin_obs_ct);
            let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
            assert forall|env: PubEnv|
                spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, bound_opt, env)
                implies ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core), ovs,
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                })
            by {
                let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
                let _ = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough);
                let _ = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex);
                lemma_lift_non_mem_write_step(
                    nodes@, regions@, region_invs@, *old(core), *final(core), ovs,
                    inst, inst_len, env, spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                );
            };
        }
        true
    } else {
        let z_aw = word_from_const_u64(0);
        if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, z_aw, sf_out, fallthrough) {
            return false;
        }
        proof {
            reveal(spec_step_alu_bin_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_alu_bin_obs_ct);
            let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
            let final_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
            assert forall|env: PubEnv|
                spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, bound_opt, env)
                implies ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core), final_ovs,
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                })
            by {
                let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
                let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
                let _ = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough);
                let _ = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex);
                let rf_ex = RelFlags {
                    cf: SecBit::Public(false),
                    pf: SecBit::Public(true),
                    af: if bin_op == AluOp::Xor { SecBit::Secret } else { SecBit::Public(false) },
                    zf: SecBit::Public(true),
                    sf: SecBit::Public(false),
                    of: SecBit::Public(false),
                    df: rel_pre.flags.df,
                };
                assert(sec_word_subsumes(spec_instantiate_word(nodes@, z_aw, env), spec_word_from_public(0u64), width));
                assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
            };
        }
        true
    }
}

spec fn spec_alu_bin_pub_rel_flags(bin_op: AluOp, f_out: ArchFlags, df: SecBit) -> RelFlags {
    let is_logic = bin_op == AluOp::And || bin_op == AluOp::Or || bin_op == AluOp::Xor || bin_op == AluOp::Test;
    RelFlags {
        cf: SecBit::Public(f_out.cf),
        pf: SecBit::Public(f_out.pf),
        af: if is_logic { SecBit::Secret } else { SecBit::Public(f_out.af) },
        zf: SecBit::Public(f_out.zf),
        sf: SecBit::Public(f_out.sf),
        of: SecBit::Public(f_out.of),
        df,
    }
}

#[verifier::rlimit(40)]
fn step_sym_alu_bin_pub_cmp(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bound_opt: Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    loc: SymDstLoc,
    aw_a: AbsWord,
    aw_b: AbsWord,
    h1: PubOpHint,
    h2: PubOpHint,
    cf_in: AbsFlagPub,
    sf_out: SymFlags,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_sym_flags_wf(sf_out, nodes@.len() as int),
        sf_out.df == old(core).flags.df,
        sf_out.if_flag == old(core).flags.if_flag,
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        spec_abs_word_wf(aw_a, nodes@.len() as int),
        spec_abs_word_wf(aw_b, nodes@.len() as int),
        spec_abs_flag_pub_wf(cf_in, nodes@.len() as int),
        (h1.node as nat) < nodes@.len(),
        (h2.node as nat) < nodes@.len(),
        match inst {
            X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
                matches!(bin_op, AluOp::Cmp | AluOp::Test)
                && cf_in == AbsFlagPub::Const(false)
                && spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
                && !(matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)))
                && !(matches!(bin_op, AluOp::Xor | AluOp::Sub | AluOp::Cmp)
                    && match (dst, src_op) {
                        (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                        _ => false,
                    })
                && (forall|env: PubEnv| {
                    let f_out = spec_compute_alu(
                        bin_op, width,
                        spec_eval_node(nodes@, h1.node as nat, env),
                        spec_eval_node(nodes@, h2.node as nat, env),
                        spec_eval_abs_flag_pub(nodes@, cf_in, env),
                        false,
                    ).1;
                    let rf_ex = spec_alu_bin_pub_rel_flags(
                        bin_op,
                        f_out,
                        spec_instantiate_flag(nodes@, old(core).flags.df, env),
                    );
                    rel_flags_subsumes(#[trigger] spec_instantiate_flags(nodes@, sf_out, env), rf_ex)
                })
                && (forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                        let sw_a = #[trigger] spec_instantiate_word(nodes@, aw_a, env);
                        let sw_b = spec_instantiate_word(nodes@, aw_b, env);
                        spec_word_to_public(sw_a, width).is_some()
                            && (spec_word_to_public(sw_a, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, h1.node as nat, env) & spec_width_mask(width))
                            && spec_word_to_public(sw_b, width).is_some()
                            && (spec_word_to_public(sw_b, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, h2.node as nat, env) & spec_width_mask(width))
                    }))
                && (forall|env: PubEnv|
                    spec_step_env_ok(
                        nodes@, regions@, steps@, rdata_base, rdata@,
                        old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                    )
                    ==> ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let ft = old(core).rip.wrapping_add(inst_len);
                        spec_resolve_rm_ct(rel_pre, dst, width, ft).is_some()
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().0 == spec_eval_sym_loc(nodes@, loc, env)
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().1 == spec_dst_loc_mem_write(spec_eval_sym_loc(nodes@, loc, env), width)
                            && spec_read_operand_ct(rel_pre, src_op, width, has_rex, ft).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_b, env), spec_read_operand_ct(rel_pre, src_op, width, has_rex, ft).unwrap().0, width)
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_a, env), spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap(), width)
                    }))
            }
            _ => false,
        },
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    core.flags = sf_out;
    core.rip = fallthrough;
    proof {
        reveal(spec_step_alu_bin_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_alu_bin_obs_ct);
        let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
        assert forall|env: PubEnv|
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, bound_opt, env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                );
                spec_rel_step_post_ok(
                    nodes@, regions@, region_invs@, *final(core), ovs,
                    inst, inst_len, env, rel_pre,
                    spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_b = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap().0;
            let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap();
            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_b, env), sw_ex_b, width);
            let va = spec_word_to_public(sw_ex_a, width).unwrap();
            let vb = spec_word_to_public(sw_ex_b, width).unwrap();
            let na = spec_eval_node(nodes@, h1.node as nat, env);
            let nb = spec_eval_node(nodes@, h2.node as nat, env);
            let cf_b = spec_eval_abs_flag_pub(nodes@, cf_in, env);
            lemma_isa_width_mask_invariance(width, va, na, vb, nb);
            assert(spec_compute_alu(bin_op, width, va, vb, cf_b, false) == spec_compute_alu(bin_op, width, na, nb, cf_b, false));
            let f_out = spec_compute_alu(bin_op, width, na, nb, cf_b, false).1;
            let rf_ex = spec_alu_bin_pub_rel_flags(bin_op, f_out, rel_pre.flags.df);
            assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
            lemma_lift_non_mem_write_step(
                nodes@, regions@, region_invs@, *old(core), *final(core), ovs,
                inst, inst_len, env, spec_step_alu_bin_ct(inst, inst_len, rel_pre),
            );
        };
    }
    true
}

proof fn lemma_step_alu_bin_ct_pub_write_eq(
    bin_op: AluOp,
    width: Width,
    has_rex: bool,
    dst: RegOrMem,
    src_op: Operand,
    inst_len: u64,
    rel_pre: SpecRelState,
    dloc: DstLoc,
    sw_ex_a: SecWord,
    sw_ex_b: SecWord,
    va: u64,
    vb: u64,
    cf_b: bool,
)
    requires
        !matches!(bin_op, AluOp::Cmp | AluOp::Test),
        !(matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_))),
        !(matches!(bin_op, AluOp::Xor | AluOp::Sub | AluOp::Cmp)
            && match (dst, src_op) {
                (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                _ => false,
            }),
        if matches!(bin_op, AluOp::Adc | AluOp::Sbb) {
            rel_pre.flags.cf == SecBit::Public(cf_b)
        } else {
            !cf_b
        },
        spec_resolve_rm_ct(rel_pre, dst, width, rel_pre.rip.wrapping_add(inst_len))
            == Some((dloc, spec_dst_loc_mem_write(dloc, width))),
        spec_read_operand_ct(rel_pre, src_op, width, has_rex, rel_pre.rip.wrapping_add(inst_len)).is_some(),
        spec_read_operand_ct(rel_pre, src_op, width, has_rex, rel_pre.rip.wrapping_add(inst_len)).unwrap().0 == sw_ex_b,
        spec_read_loc_ct(rel_pre, dloc, width, has_rex) == Some(sw_ex_a),
        spec_word_to_public(sw_ex_a, width) == Some(va),
        spec_word_to_public(sw_ex_b, width) == Some(vb),
    ensures
        ({
            let inst = X86Inst::AluBin { bin_op, width, has_rex, dst, src_op };
            let ft = rel_pre.rip.wrapping_add(inst_len);
            let (res_v, f_out) = spec_compute_alu(bin_op, width, va, vb, cf_b, false);
            let rf_ex = spec_alu_bin_pub_rel_flags(bin_op, f_out, rel_pre.flags.df);
            spec_step_alu_bin_ct(inst, inst_len, rel_pre)
                == spec_write_loc_ct(rel_pre, dloc, width, has_rex, spec_word_from_public(res_v), rf_ex, ft)
            && spec_step_obs_raw_ct(inst, inst_len, rel_pre).mem_write
                == spec_dst_loc_mem_write(dloc, width)
        }),
{
    reveal(spec_step_alu_bin_ct);
    reveal(spec_step_obs_raw_ct);
    reveal(spec_step_alu_bin_obs_ct);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn step_sym_alu_bin_pub_write(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bound_opt: Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
    loc: SymDstLoc,
    aw_a: AbsWord,
    aw_b: AbsWord,
    h1: PubOpHint,
    h2: PubOpHint,
    cf_in: AbsFlagPub,
    sf_out: SymFlags,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        spec_sym_flags_wf(sf_out, nodes@.len() as int),
        sf_out.df == old(core).flags.df,
        sf_out.if_flag == old(core).flags.if_flag,
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        spec_abs_word_wf(aw_a, nodes@.len() as int),
        spec_abs_word_wf(aw_b, nodes@.len() as int),
        spec_abs_flag_pub_wf(cf_in, nodes@.len() as int),
        (h1.node as nat) < nodes@.len(),
        (h2.node as nat) < nodes@.len(),
        match inst {
            X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
                !matches!(bin_op, AluOp::Cmp | AluOp::Test)
                && spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
                && !(matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)))
                && !(matches!(bin_op, AluOp::Xor | AluOp::Sub | AluOp::Cmp)
                    && match (dst, src_op) {
                        (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                        _ => false,
                    })
                && (if matches!(bin_op, AluOp::Adc | AluOp::Sbb) {
                    match (old(core).flags.cf, cf_in) {
                        (AbsFlag::Const(b1), AbsFlagPub::Const(b2)) => b1 == b2,
                        (AbsFlag::Sym(n1), AbsFlagPub::Sym(n2)) => n1 == n2,
                        _ => false,
                    }
                } else {
                    cf_in == AbsFlagPub::Const(false)
                })
                && (forall|env: PubEnv|
                    spec_step_env_ok(
                        nodes@, regions@, steps@, rdata_base, rdata@,
                        old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                    )
                    ==> ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let ft = old(core).rip.wrapping_add(inst_len);
                        let sw_a = spec_instantiate_word(nodes@, aw_a, env);
                        let sw_b = spec_instantiate_word(nodes@, aw_b, env);
                        let f_out = spec_compute_alu(
                            bin_op, width,
                            spec_eval_node(nodes@, h1.node as nat, env),
                            spec_eval_node(nodes@, h2.node as nat, env),
                            spec_eval_abs_flag_pub(nodes@, cf_in, env),
                            false,
                        ).1;
                        let rf_ex = spec_alu_bin_pub_rel_flags(
                            bin_op,
                            f_out,
                            spec_instantiate_flag(nodes@, old(core).flags.df, env),
                        );
                        rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex)
                            && spec_word_to_public(sw_a, width).is_some()
                            && (spec_word_to_public(sw_a, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, h1.node as nat, env) & spec_width_mask(width))
                            && spec_word_to_public(sw_b, width).is_some()
                            && (spec_word_to_public(sw_b, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, h2.node as nat, env) & spec_width_mask(width))
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).is_some()
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().0 == spec_eval_sym_loc(nodes@, loc, env)
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().1 == spec_dst_loc_mem_write(spec_eval_sym_loc(nodes@, loc, env), width)
                            && spec_read_operand_ct(rel_pre, src_op, width, has_rex, ft).is_some()
                            && sec_word_subsumes(sw_b, spec_read_operand_ct(rel_pre, src_op, width, has_rex, ft).unwrap().0, width)
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).is_some()
                            && sec_word_subsumes(sw_a, spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap(), width)
                    }))
            }
            _ => false,
        },
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let need_cf = matches!(bin_op, AluOp::Adc | AluOp::Sbb);
    let mut res_ok = false;
    let mut res_aw = word_secret_abs();
    if let Some(rn) = hint.res_node {
        if (rn as usize) < nodes.len()
            && sym_node_eq(nodes[rn as usize], SymNode::AluVal { bin_op, w: width, a: h1.node, b: h2.node, cf_in })
        {
            res_ok = true;
            res_aw = word_from_node_abs(rn, nodes.len());
        }
    }
    if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, res_aw, sf_out, fallthrough) {
        return false;
    }
    proof {
        let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
        let final_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
        assert forall|env: PubEnv|
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, bound_opt, env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                );
                spec_rel_step_post_ok(
                    nodes@, regions@, region_invs@, *final(core), final_ovs,
                    inst, inst_len, env, rel_pre,
                    spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let dloc = spec_eval_sym_loc(nodes@, loc, env);
            let sw_ex_b = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap().0;
            let sw_ex_a = spec_read_loc_ct(rel_pre, dloc, width, has_rex).unwrap();
            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_b, env), sw_ex_b, width);
            let va = spec_word_to_public(sw_ex_a, width).unwrap();
            let vb = spec_word_to_public(sw_ex_b, width).unwrap();
            let na = spec_eval_node(nodes@, h1.node as nat, env);
            let nb = spec_eval_node(nodes@, h2.node as nat, env);
            let cf_b = spec_eval_abs_flag_pub(nodes@, cf_in, env);
            assert(need_cf ==> rel_pre.flags.cf == SecBit::Public(cf_b));
            assert(!need_cf ==> !cf_b);
            lemma_step_alu_bin_ct_pub_write_eq(
                bin_op, width, has_rex, dst, src_op, inst_len, rel_pre, dloc, sw_ex_a, sw_ex_b, va, vb, cf_b,
            );
            lemma_isa_width_mask_invariance(width, va, na, vb, nb);
            assert(spec_compute_alu(bin_op, width, va, vb, cf_b, false) == spec_compute_alu(bin_op, width, na, nb, cf_b, false));
            let (res_v, f_out) = spec_compute_alu(bin_op, width, va, vb, cf_b, false);
            if res_ok {
                let rn = hint.res_node.unwrap();
                lemma_eval_alu_val_any_cf_node(nodes@, num_vars as int, rn as nat, bin_op, width, h1.node, h2.node, cf_in, env);
            }
            let rf_ex = spec_alu_bin_pub_rel_flags(bin_op, f_out, rel_pre.flags.df);
            assert(sec_word_subsumes(spec_instantiate_word(nodes@, res_aw, env), spec_word_from_public(res_v), width));
            assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
            let opt_step = spec_step_alu_bin_ct(inst, inst_len, rel_pre);
            assert(opt_step.is_some());
            let rel_step = opt_step.unwrap();
            let env_post = spec_sync_rw_pub_mem(env, rel_step.mem);
            let rel_post = spec_instantiate_rel(
                nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, final_ovs, env_post,
            );
            assert(rel_subsumes(rel_post, rel_step));
            assert(spec_rel_step_preserves_invs(
                nodes@, regions@, region_invs@, env, env_post, rel_pre, rel_step, inst, inst_len,
            ));
        };
    }
    true
}

#[verifier::rlimit(30)]
fn step_sym_alu_bin_pub(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bound_opt: Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
    loc: SymDstLoc,
    aw_a: AbsWord,
    aw_b: AbsWord,
    h1: PubOpHint,
    h2: PubOpHint,
    cf_in: AbsFlagPub,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        spec_abs_word_wf(aw_a, nodes@.len() as int),
        spec_abs_word_wf(aw_b, nodes@.len() as int),
        spec_abs_flag_pub_wf(cf_in, nodes@.len() as int),
        (h1.node as nat) < nodes@.len(),
        (h2.node as nat) < nodes@.len(),
        match inst {
            X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
                spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
                && !(matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)))
                && !(matches!(bin_op, AluOp::Xor | AluOp::Sub | AluOp::Cmp)
                    && match (dst, src_op) {
                        (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                        _ => false,
                    })
                && (if matches!(bin_op, AluOp::Adc | AluOp::Sbb) {
                    match (old(core).flags.cf, cf_in) {
                        (AbsFlag::Const(b1), AbsFlagPub::Const(b2)) => b1 == b2,
                        (AbsFlag::Sym(n1), AbsFlagPub::Sym(n2)) => n1 == n2,
                        _ => false,
                    }
                } else {
                    cf_in == AbsFlagPub::Const(false)
                })
                && (forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                        let sw_a = #[trigger] spec_instantiate_word(nodes@, aw_a, env);
                        let sw_b = spec_instantiate_word(nodes@, aw_b, env);
                        spec_word_to_public(sw_a, width).is_some()
                            && (spec_word_to_public(sw_a, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, h1.node as nat, env) & spec_width_mask(width))
                            && spec_word_to_public(sw_b, width).is_some()
                            && (spec_word_to_public(sw_b, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, h2.node as nat, env) & spec_width_mask(width))
                    }))
                && (forall|env: PubEnv|
                    spec_step_env_ok(
                        nodes@, regions@, steps@, rdata_base, rdata@,
                        old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                    )
                    ==> ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let ft = old(core).rip.wrapping_add(inst_len);
                        spec_resolve_rm_ct(rel_pre, dst, width, ft).is_some()
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().0 == spec_eval_sym_loc(nodes@, loc, env)
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().1 == spec_dst_loc_mem_write(spec_eval_sym_loc(nodes@, loc, env), width)
                            && spec_read_operand_ct(rel_pre, src_op, width, has_rex, ft).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_b, env), spec_read_operand_ct(rel_pre, src_op, width, has_rex, ft).unwrap().0, width)
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_a, env), spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap(), width)
                    }))
            }
            _ => false,
        },
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::AluBin { bin_op, width, .. } = inst else { return false; };
    let is_cmp_test = matches!(bin_op, AluOp::Cmp | AluOp::Test);
    let is_logic = matches!(bin_op, AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Test);
    let f_cf = if is_logic && hint.flag_nodes[0].is_none() {
        AbsFlag::Const(false)
    } else {
        check_opt_alu_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[0], bin_op, width, h1.node, h2.node, cf_in, FlagId::Cf)
    };
    let f_pf = check_opt_alu_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[1], bin_op, width, h1.node, h2.node, cf_in, FlagId::Pf);
    let f_af = if is_logic {
        AbsFlag::Secret
    } else {
        check_opt_alu_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[2], bin_op, width, h1.node, h2.node, cf_in, FlagId::Af)
    };
    let f_zf = check_opt_alu_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[3], bin_op, width, h1.node, h2.node, cf_in, FlagId::Zf);
    let f_sf = check_opt_alu_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[4], bin_op, width, h1.node, h2.node, cf_in, FlagId::Sf);
    let f_of = if is_logic && hint.flag_nodes[5].is_none() {
        AbsFlag::Const(false)
    } else {
        check_opt_alu_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[5], bin_op, width, h1.node, h2.node, cf_in, FlagId::Of)
    };
    let sf_out = SymFlags {
        cf: f_cf, pf: f_pf, af: f_af, zf: f_zf, sf: f_sf, of: f_of,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    proof {
        assert forall|env: PubEnv| ({
            let f_out = spec_compute_alu(
                bin_op, width,
                spec_eval_node(nodes@, h1.node as nat, env),
                spec_eval_node(nodes@, h2.node as nat, env),
                spec_eval_abs_flag_pub(nodes@, cf_in, env),
                false,
            ).1;
            let rf_ex = spec_alu_bin_pub_rel_flags(
                bin_op,
                f_out,
                spec_instantiate_flag(nodes@, old(core).flags.df, env),
            );
            rel_flags_subsumes(#[trigger] spec_instantiate_flags(nodes@, sf_out, env), rf_ex)
        }) by {
            let na = spec_eval_node(nodes@, h1.node as nat, env);
            let nb = spec_eval_node(nodes@, h2.node as nat, env);
            let cf_b = spec_eval_abs_flag_pub(nodes@, cf_in, env);
            if is_logic {
                lemma_alu_logic_cf_af_of_false(bin_op, width, na, nb, cf_b);
            }
            let _ = spec_instantiate_flag(nodes@, f_cf, env);
            let _ = spec_instantiate_flag(nodes@, f_pf, env);
            let _ = spec_instantiate_flag(nodes@, f_af, env);
            let _ = spec_instantiate_flag(nodes@, f_zf, env);
            let _ = spec_instantiate_flag(nodes@, f_sf, env);
            let _ = spec_instantiate_flag(nodes@, f_of, env);
        };
    }
    if is_cmp_test {
        step_sym_alu_bin_pub_cmp(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, loc, aw_a, aw_b, h1, h2, cf_in, sf_out)
    } else {
        step_sym_alu_bin_pub_write(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, hint, loc, aw_a, aw_b, h1, h2, cf_in, sf_out)
    }
}

#[verifier::rlimit(45)]
fn step_sym_alu_bin_tainted(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bound_opt: Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    loc: SymDstLoc,
    aw_a: AbsWord,
    aw_b: AbsWord,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        spec_abs_word_wf(aw_a, nodes@.len() as int),
        spec_abs_word_wf(aw_b, nodes@.len() as int),
        match inst {
            X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } => {
                spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
                && !(matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)))
                && !(matches!(bin_op, AluOp::Xor | AluOp::Sub | AluOp::Cmp)
                    && match (dst, src_op) {
                        (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
                        _ => false,
                    })
                && (forall|env: PubEnv|
                    spec_step_env_ok(
                        nodes@, regions@, steps@, rdata_base, rdata@,
                        old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                    )
                    ==> ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let ft = old(core).rip.wrapping_add(inst_len);
                        spec_resolve_rm_ct(rel_pre, dst, width, ft).is_some()
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().0 == spec_eval_sym_loc(nodes@, loc, env)
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().1 == spec_dst_loc_mem_write(spec_eval_sym_loc(nodes@, loc, env), width)
                            && spec_read_operand_ct(rel_pre, src_op, width, has_rex, ft).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_b, env), spec_read_operand_ct(rel_pre, src_op, width, has_rex, ft).unwrap().0, width)
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_a, env), spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap(), width)
                    }))
            }
            _ => false,
        },
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let is_cmp_test = matches!(bin_op, AluOp::Cmp | AluOp::Test);
    let need_cf = matches!(bin_op, AluOp::Adc | AluOp::Sbb);
    let sf_logic = SymFlags {
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Const(false),
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    let sf_arith = SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    let is_logic = matches!(bin_op, AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Test);
    let sf_out = if is_logic { sf_logic } else { sf_arith };

    if is_cmp_test {
        core.flags = sf_out;
        core.rip = fallthrough;
        proof {
            reveal(spec_step_alu_bin_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_alu_bin_obs_ct);
            let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
            assert forall|env: PubEnv|
                spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, bound_opt, env)
                implies ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core), ovs,
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                })
            by {
                let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
                let sw_ex_b = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap().0;
                let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap();
                if is_logic {
                    if let (Some(va), Some(vb)) = (spec_word_to_public(sw_ex_a, width), spec_word_to_public(sw_ex_b, width)) {
                        lemma_alu_logic_cf_af_of_false(bin_op, width, va, vb, false);
                    }
                }
                lemma_lift_non_mem_write_step(
                    nodes@, regions@, region_invs@, *old(core), *final(core), ovs,
                    inst, inst_len, env, spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                );
            };
        }
        true
    } else {
        let out_aw = if matches!(bin_op, AluOp::And) {
            and_abs_word(aw_a, aw_b, Ghost(nodes@.len() as int))
        } else if matches!(bin_op, AluOp::Or) {
            or_abs_word(aw_a, aw_b, Ghost(nodes@.len() as int))
        } else {
            word_secret_abs()
        };
        if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, out_aw, sf_out, fallthrough) {
            return false;
        }
        proof {
            reveal(spec_step_alu_bin_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_alu_bin_obs_ct);
            let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
            let final_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
            assert forall|env: PubEnv|
                spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, bound_opt, env)
                implies ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core), final_ovs,
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                })
            by {
                let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
                let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
                let sw_ex_b = spec_read_operand_ct(rel_pre, src_op, width, has_rex, fallthrough).unwrap().0;
                let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap();
                let ga = spec_instantiate_word(nodes@, aw_a, env);
                let gb = spec_instantiate_word(nodes@, aw_b, env);
                let cf_pub: Option<bool> = if need_cf {
                    match rel_pre.flags.cf { SecBit::Public(b) => Some(b), SecBit::Secret => None }
                } else {
                    Some(false)
                };
                lemma_and_or_cmov_word_monotone(ga, sw_ex_a, gb, sw_ex_b, width);
                match (spec_word_to_public(sw_ex_a, width), spec_word_to_public(sw_ex_b, width), cf_pub) {
                    (Some(va), Some(vb), Some(cf_b)) => {
                        let (res_v, f_out) = spec_compute_alu(bin_op, width, va, vb, cf_b, false);
                        let rf_ex = spec_alu_bin_pub_rel_flags(bin_op, f_out, rel_pre.flags.df);
                        if is_logic {
                            lemma_alu_logic_cf_af_of_false(bin_op, width, va, vb, cf_b);
                        }
                        if bin_op == AluOp::And {
                            reveal(spec_compute_alu);
                            lemma_and_or_sec_word_public_equiv(sw_ex_a, sw_ex_b, va, vb, width);
                            lemma_sec_word_subsumes_trans(
                                spec_instantiate_word(nodes@, out_aw, env),
                                spec_and_sec_word(ga, gb),
                                spec_and_sec_word(sw_ex_a, sw_ex_b),
                                width,
                            );
                            lemma_sec_word_subsumes_trans(
                                spec_instantiate_word(nodes@, out_aw, env),
                                spec_and_sec_word(sw_ex_a, sw_ex_b),
                                spec_word_from_public(res_v),
                                width,
                            );
                        } else if bin_op == AluOp::Or {
                            reveal(spec_compute_alu);
                            lemma_and_or_sec_word_public_equiv(sw_ex_a, sw_ex_b, va, vb, width);
                            lemma_sec_word_subsumes_trans(
                                spec_instantiate_word(nodes@, out_aw, env),
                                spec_or_sec_word(ga, gb),
                                spec_or_sec_word(sw_ex_a, sw_ex_b),
                                width,
                            );
                            lemma_sec_word_subsumes_trans(
                                spec_instantiate_word(nodes@, out_aw, env),
                                spec_or_sec_word(sw_ex_a, sw_ex_b),
                                spec_word_from_public(res_v),
                                width,
                            );
                        }
                        assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), spec_word_from_public(res_v), width));
                        assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                    }
                    _ => {
                        let (sw_ex_out, rf_ex) = if bin_op == AluOp::And {
                            lemma_sec_word_subsumes_trans(
                                spec_instantiate_word(nodes@, out_aw, env),
                                spec_and_sec_word(ga, gb),
                                spec_and_sec_word(sw_ex_a, sw_ex_b),
                                width,
                            );
                            (spec_and_sec_word(sw_ex_a, sw_ex_b), spec_flags_taint_logic(rel_pre.flags.df))
                        } else if bin_op == AluOp::Or {
                            lemma_sec_word_subsumes_trans(
                                spec_instantiate_word(nodes@, out_aw, env),
                                spec_or_sec_word(ga, gb),
                                spec_or_sec_word(sw_ex_a, sw_ex_b),
                                width,
                            );
                            (spec_or_sec_word(sw_ex_a, sw_ex_b), spec_flags_taint_logic(rel_pre.flags.df))
                        } else if bin_op == AluOp::Xor || bin_op == AluOp::Test {
                            (spec_word_secret(), spec_flags_taint_logic(rel_pre.flags.df))
                        } else {
                            (spec_word_secret(), spec_flags_taint_arith(rel_pre.flags.df))
                        };
                        assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), sw_ex_out, width));
                        assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                    }
                }
            };
        }
        true
    }
}

#[verifier::rlimit(35)]
pub(crate) fn step_sym_alu_bin(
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
        matches!(inst, X86Inst::AluBin { .. }),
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
                        spec_step_alu_bin_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::AluBin { bin_op, width, has_rex, dst, src_op } = inst else { return false; };
    if matches!(dst, RegOrMem::Mem(_)) && matches!(src_op, Operand::Mem(_)) {
        return false;
    }
    let fallthrough = core.rip.wrapping_add(inst_len);
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let Some(aw_b) = read_operand_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, src_op, width, has_rex, fallthrough, hint.mem_src) else {
        return false;
    };
    let Some(aw_a) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, has_rex) else {
        return false;
    };
    let bound_opt = *bound_load;
    let self_clear = matches!(bin_op, AluOp::Xor | AluOp::Sub | AluOp::Cmp)
        && match (dst, src_op) {
            (RegOrMem::Reg(r1), Operand::Reg(r2)) => r1 == r2,
            _ => false,
        };
    if self_clear {
        return step_sym_alu_bin_self_clear(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, loc);
    }

    let need_cf = matches!(bin_op, AluOp::Adc | AluOp::Sbb);
    let cf_in_opt: Option<AbsFlagPub> = if need_cf {
        match core.flags.cf {
            AbsFlag::Const(b) => Some(AbsFlagPub::Const(b)),
            AbsFlag::Sym(n) => Some(AbsFlagPub::Sym(n)),
            AbsFlag::Secret => None,
        }
    } else {
        Some(AbsFlagPub::Const(false))
    };

    if let (Some(h1), Some(h2), Some(cf_in)) = (hint.op1_pub, hint.op2_pub, cf_in_opt) {
        if check_word_pub_masked(nodes, num_vars, steps, aw_a, width, h1)
            && check_word_pub_masked(nodes, num_vars, steps, aw_b, width, h2)
        {
            return step_sym_alu_bin_pub(
                nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len,
                bound_opt, inst, inst_len, hint, loc, aw_a, aw_b, h1, h2, cf_in,
            );
        }
    }

    step_sym_alu_bin_tainted(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, loc, aw_a, aw_b)
}

fn check_opt_unary_flag(
    nodes: &[SymNode],
    Ghost(num_vars): Ghost<int>,
    opt_idx: Option<u16>,
    un_op: UnaryOp,
    w: Width,
    a: u16,
    which: FlagId,
) -> (af: AbsFlag)
    requires
        spec_nodes_wf(nodes@, num_vars),
    ensures
        spec_abs_flag_wf(af, nodes@.len() as int),
        forall|env: PubEnv|
            sec_bit_subsumes(
                #[trigger] spec_instantiate_flag(nodes@, af, env),
                SecBit::Public(
                    spec_pick_arch_flag(
                        spec_compute_unary(un_op, w, spec_eval_node(nodes@, a as nat, env), spec_dummy_arch_flags()).1,
                        which,
                    ),
                ),
            ),
{
    if let Some(fn_idx) = opt_idx {
        if (fn_idx as usize) < nodes.len()
            && sym_node_eq(nodes[fn_idx as usize], SymNode::UnaryFlag { un_op, w, a, which })
        {
            proof {
                assert forall|env: PubEnv|
                    sec_bit_subsumes(
                        #[trigger] spec_instantiate_flag(nodes@, AbsFlag::Sym(fn_idx), env),
                        SecBit::Public(
                            spec_pick_arch_flag(
                                spec_compute_unary(un_op, w, spec_eval_node(nodes@, a as nat, env), spec_dummy_arch_flags()).1,
                                which,
                            ),
                        ),
                    )
                by {
                    lemma_eval_unary_flag_node(nodes@, num_vars, fn_idx as nat, un_op, w, a, which, env);
                    reveal(spec_eval_unary_flag);
                };
            }
            return AbsFlag::Sym(fn_idx);
        }
    }
    AbsFlag::Secret
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
fn step_sym_alu_unary_pub(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bound_opt: Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    hint: &InstCertHint,
    loc: SymDstLoc,
    aw_a: AbsWord,
    h1: PubOpHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        spec_abs_word_wf(aw_a, nodes@.len() as int),
        (h1.node as nat) < nodes@.len(),
        match inst {
            X86Inst::AluUnary { un_op: _, width, has_rex, dst } => {
                spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
                && (forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                        let sw_a = #[trigger] spec_instantiate_word(nodes@, aw_a, env);
                        spec_word_to_public(sw_a, width).is_some()
                            && (spec_word_to_public(sw_a, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, h1.node as nat, env) & spec_width_mask(width))
                    }))
                && (forall|env: PubEnv|
                    spec_step_env_ok(
                        nodes@, regions@, steps@, rdata_base, rdata@,
                        old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                    )
                    ==> ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let ft = old(core).rip.wrapping_add(inst_len);
                        spec_resolve_rm_ct(rel_pre, dst, width, ft).is_some()
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().0 == spec_eval_sym_loc(nodes@, loc, env)
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().1 == spec_dst_loc_mem_write(spec_eval_sym_loc(nodes@, loc, env), width)
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_a, env), spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap(), width)
                    }))
            }
            _ => false,
        },
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_unary_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::AluUnary { un_op, width, has_rex, dst } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let mut res_ok = false;
    let mut res_aw = word_secret_abs();
    if let Some(rn) = hint.res_node {
        if (rn as usize) < nodes.len()
            && sym_node_eq(nodes[rn as usize], SymNode::UnaryVal { un_op, w: width, a: h1.node })
        {
            res_ok = true;
            res_aw = word_from_node_abs(rn, nodes.len());
        }
    }
    let sf_out = match un_op {
        UnaryOp::Not => core.flags,
        UnaryOp::Inc | UnaryOp::Dec => SymFlags {
            cf: core.flags.cf,
            pf: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[1], un_op, width, h1.node, FlagId::Pf),
            af: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[2], un_op, width, h1.node, FlagId::Af),
            zf: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[3], un_op, width, h1.node, FlagId::Zf),
            sf: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[4], un_op, width, h1.node, FlagId::Sf),
            of: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[5], un_op, width, h1.node, FlagId::Of),
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        },
        UnaryOp::Neg => SymFlags {
            cf: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[0], un_op, width, h1.node, FlagId::Cf),
            pf: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[1], un_op, width, h1.node, FlagId::Pf),
            af: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[2], un_op, width, h1.node, FlagId::Af),
            zf: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[3], un_op, width, h1.node, FlagId::Zf),
            sf: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[4], un_op, width, h1.node, FlagId::Sf),
            of: check_opt_unary_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[5], un_op, width, h1.node, FlagId::Of),
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        },
    };
    if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, res_aw, sf_out, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_alu_unary_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_alu_unary_obs_ct);
        let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
        let final_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
        assert forall|env: PubEnv|
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, bound_opt, env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                );
                spec_rel_step_post_ok(
                    nodes@, regions@, region_invs@, *final(core), final_ovs,
                    inst, inst_len, env, rel_pre,
                    spec_step_alu_unary_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap();
            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
            let va = spec_word_to_public(sw_ex_a, width).unwrap();
            let na = spec_eval_node(nodes@, h1.node as nat, env);
            let dummy_f = spec_dummy_arch_flags();
            lemma_isa_width_mask_invariance(width, va, na, 0u64, 0u64);
            assert(spec_compute_unary(un_op, width, va, dummy_f) == spec_compute_unary(un_op, width, na, dummy_f));
            let (res_v, f_out) = spec_compute_unary(un_op, width, va, dummy_f);
            if res_ok {
                let rn = hint.res_node.unwrap();
                lemma_eval_unary_val_direct(nodes@, num_vars as int, rn as nat, un_op, width, h1.node, dummy_f, env);
            }
            let rf_ex = match un_op {
                UnaryOp::Not => rel_pre.flags,
                UnaryOp::Inc | UnaryOp::Dec => RelFlags {
                    cf: rel_pre.flags.cf,
                    pf: SecBit::Public(f_out.pf), af: SecBit::Public(f_out.af),
                    zf: SecBit::Public(f_out.zf), sf: SecBit::Public(f_out.sf),
                    of: SecBit::Public(f_out.of), df: rel_pre.flags.df,
                },
                UnaryOp::Neg => RelFlags {
                    cf: SecBit::Public(f_out.cf),
                    pf: SecBit::Public(f_out.pf), af: SecBit::Public(f_out.af),
                    zf: SecBit::Public(f_out.zf), sf: SecBit::Public(f_out.sf),
                    of: SecBit::Public(f_out.of), df: rel_pre.flags.df,
                },
            };
            assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, sf_out.cf, env), rf_ex.cf));
            assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, sf_out.pf, env), rf_ex.pf));
            assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, sf_out.af, env), rf_ex.af));
            assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, sf_out.zf, env), rf_ex.zf));
            assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, sf_out.sf, env), rf_ex.sf));
            assert(sec_bit_subsumes(spec_instantiate_flag(nodes@, sf_out.of, env), rf_ex.of));
            assert(sec_word_subsumes(spec_instantiate_word(nodes@, res_aw, env), spec_word_from_public(res_v), width));
            assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
        };
    }
    true
}

#[verifier::rlimit(45)]
fn step_sym_alu_unary_tainted(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
    region_invs: &[RegionValInv],
    steps: &[VerifiedStep],
    rdata_base: u64,
    rdata: &[u8],
    core: &mut SymCoreState,
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
    bound_opt: Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    loc: SymDstLoc,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        spec_region_invs_basic_wf(region_invs@, regions@, nodes@),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_overrides_default_compat(regions@, old(overrides)@.subrange(0, *old(ov_len) as int)),
        match inst {
            X86Inst::AluUnary { un_op: _, width, has_rex, dst } => {
                spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
                && (forall|env: PubEnv|
                    spec_step_env_ok(
                        nodes@, regions@, steps@, rdata_base, rdata@,
                        old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                    )
                    ==> ({
                        let rel_pre = #[trigger] spec_instantiate_rel(
                            nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                            old(overrides)@.subrange(0, *old(ov_len) as int), env,
                        );
                        let ft = old(core).rip.wrapping_add(inst_len);
                        spec_resolve_rm_ct(rel_pre, dst, width, ft).is_some()
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().0 == spec_eval_sym_loc(nodes@, loc, env)
                            && spec_resolve_rm_ct(rel_pre, dst, width, ft).unwrap().1 == spec_dst_loc_mem_write(spec_eval_sym_loc(nodes@, loc, env), width)
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).is_some()
                    }))
            }
            _ => false,
        },
    ensures
        final(overrides)@.len() == old(overrides)@.len(),
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), regions@.len() as int, nodes@.len() as int)
            && spec_overrides_default_compat(regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && final(core).rip == old(core).rip.wrapping_add(inst_len)
            && (forall|env: PubEnv|
                spec_step_env_ok(
                    nodes@, regions@, steps@, rdata_base, rdata@,
                    old(overrides)@.subrange(0, *old(ov_len) as int), bound_opt, env,
                )
                ==> ({
                    let rel_pre = #[trigger] spec_instantiate_rel(
                        nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip,
                        old(overrides)@.subrange(0, *old(ov_len) as int), env,
                    );
                    spec_rel_step_post_ok(
                        nodes@, regions@, region_invs@, *final(core),
                        final(overrides)@.subrange(0, *final(ov_len) as int),
                        inst, inst_len, env, rel_pre,
                        spec_step_alu_unary_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::AluUnary { un_op, width, has_rex, dst } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let sf_out = match un_op {
        UnaryOp::Not => core.flags,
        UnaryOp::Inc | UnaryOp::Dec => SymFlags {
            cf: core.flags.cf,
            pf: AbsFlag::Secret, af: AbsFlag::Secret, zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        },
        UnaryOp::Neg => SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret, af: AbsFlag::Secret, zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        },
    };
    let sec_aw = word_secret_abs();
    if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, sec_aw, sf_out, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_alu_unary_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_alu_unary_obs_ct);
        let old_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
        let final_ovs = final(overrides)@.subrange(0, *final(ov_len) as int);
        assert forall|env: PubEnv|
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, old_ovs, bound_opt, env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env,
                );
                spec_rel_step_post_ok(
                    nodes@, regions@, region_invs@, *final(core), final_ovs,
                    inst, inst_len, env, rel_pre,
                    spec_step_alu_unary_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap();
            match spec_word_to_public(sw_ex_a, width) {
                Some(va) => {
                    let dummy_f = ArchFlags { cf: false, pf: false, af: false, zf: false, sf: false, of: false, df: false };
                    let (res_v, f_out) = spec_compute_unary(un_op, width, va, dummy_f);
                    let rf_ex = match un_op {
                        UnaryOp::Not => rel_pre.flags,
                        UnaryOp::Inc | UnaryOp::Dec => RelFlags {
                            cf: rel_pre.flags.cf, pf: SecBit::Public(f_out.pf), af: SecBit::Public(f_out.af),
                            zf: SecBit::Public(f_out.zf), sf: SecBit::Public(f_out.sf), of: SecBit::Public(f_out.of),
                            df: rel_pre.flags.df,
                        },
                        UnaryOp::Neg => RelFlags {
                            cf: SecBit::Public(f_out.cf), pf: SecBit::Public(f_out.pf), af: SecBit::Public(f_out.af),
                            zf: SecBit::Public(f_out.zf), sf: SecBit::Public(f_out.sf), of: SecBit::Public(f_out.of),
                            df: rel_pre.flags.df,
                        },
                    };
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, sec_aw, env), spec_word_from_public(res_v), width));
                    assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                }
                None => {
                    let rf_ex = match un_op {
                        UnaryOp::Not => rel_pre.flags,
                        UnaryOp::Inc | UnaryOp::Dec => RelFlags {
                            cf: rel_pre.flags.cf, pf: SecBit::Secret, af: SecBit::Secret,
                            zf: SecBit::Secret, sf: SecBit::Secret, of: SecBit::Secret, df: rel_pre.flags.df,
                        },
                        UnaryOp::Neg => spec_flags_taint_arith(rel_pre.flags.df),
                    };
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, sec_aw, env), spec_word_secret(), width));
                    assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                }
            }
        };
    }
    true
}

#[verifier::rlimit(30)]
pub(crate) fn step_sym_alu_unary(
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
        matches!(inst, X86Inst::AluUnary { .. }),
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
                        spec_step_alu_unary_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::AluUnary { width, has_rex, dst, .. } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let Some(aw_a) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, has_rex) else {
        return false;
    };
    let bound_opt = *bound_load;
    if let Some(h1) = hint.op1_pub {
        if check_word_pub_masked(nodes, num_vars, steps, aw_a, width, h1) {
            return step_sym_alu_unary_pub(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, hint, loc, aw_a, h1);
        }
    }
    step_sym_alu_unary_tainted(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, loc)
}

} // verus!
