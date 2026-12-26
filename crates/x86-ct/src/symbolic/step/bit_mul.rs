//! Symbolic transformers for shifts, double shifts, bit tests, `Mul`/`Div`, and conditional ops.

use super::mem::*;
use super::operands::*;
#[cfg(verus_only)]
use super::operands::{lemma_eval_div_quot_node, lemma_eval_div_rem_node, lemma_eval_mul_hi_node};
use super::state::*;
use crate::isa::model::*;
use crate::isa::semantics::*;
use crate::symbolic::domain::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Per-Group Symbolic Instruction Transformers (Groups 5..9) & Top Dispatcher
// ============================================================================

proof fn lemma_cl_pub_masked_extract(sw_cl: SecWord, vc: u64)
    requires
        spec_word_to_public(sw_cl, Width::W8).is_some(),
        (spec_word_to_public(sw_cl, Width::W8).unwrap() & spec_width_mask(Width::W8)) == (vc & spec_width_mask(Width::W8)),
    ensures
        sw_cl.bytes[0] == SecByte::Public(spec_extract_byte(vc, 0)),
{
    reveal(spec_word_to_public);
    if let SecByte::Public(c0) = sw_cl.bytes[0] {
        lemma_pack_extract_roundtrip(c0, 0, 0, 0, 0, 0, 0, 0);
        let p = spec_pack_u64(c0, 0, 0, 0, 0, 0, 0, 0);
        assert((((p & 0xffu64) & 0xffu64) as u8) == ((p & 0xffu64) as u8)
            && (((vc & 0xffu64) & 0xffu64) as u8) == ((vc & 0xffu64) as u8)) by (bit_vector);
    }
}

fn check_opt_shift_flag(
    nodes: &[SymNode],
    Ghost(num_vars): Ghost<int>,
    opt_idx: Option<u16>,
    sh_op: ShiftOp,
    w: Width,
    a: u16,
    cnt: u16,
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
                        spec_compute_shift(
                            sh_op,
                            w,
                            spec_eval_node(nodes@, a as nat, env),
                            spec_extract_byte(spec_eval_node(nodes@, cnt as nat, env), 0),
                            spec_dummy_arch_flags(),
                        ).1,
                        which,
                    ),
                ),
            ),
{
    if let Some(fn_idx) = opt_idx {
        if (fn_idx as usize) < nodes.len()
            && sym_node_eq(nodes[fn_idx as usize], SymNode::ShiftFlag { sh_op, w, a, cnt, which })
        {
            proof {
                assert forall|env: PubEnv|
                    sec_bit_subsumes(
                        #[trigger] spec_instantiate_flag(nodes@, AbsFlag::Sym(fn_idx), env),
                        SecBit::Public(
                            spec_pick_arch_flag(
                                spec_compute_shift(
                                    sh_op,
                                    w,
                                    spec_eval_node(nodes@, a as nat, env),
                                    spec_extract_byte(spec_eval_node(nodes@, cnt as nat, env), 0),
                                    spec_dummy_arch_flags(),
                                ).1,
                                which,
                            ),
                        ),
                    )
                by {
                    lemma_eval_shift_flag_node(nodes@, num_vars, fn_idx as nat, sh_op, w, a, cnt, which, env);
                };
            }
            return AbsFlag::Sym(fn_idx);
        }
    }
    AbsFlag::Secret
}

#[verifier::rlimit(40)]
fn step_sym_shift_imm_zero(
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
    c: u8,
    loc: SymDstLoc,
    aw_a: AbsWord,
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
        match inst {
            X86Inst::Shift { sh_op: _, width, has_rex, dst, count } => {
                count == ShiftCount::Imm(c)
                && (c & spec_shift_mask(width)) == 0
                && spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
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
                        spec_step_shift_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::Shift { width, has_rex, dst, .. } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let sf_keep = core.flags;
    if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, aw_a, sf_keep, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_shift_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_shift_obs_ct);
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
                    spec_step_shift_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap();
            assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width));
            assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_keep, env), rel_pre.flags));
        };
    }
    true
}

spec fn spec_shift_pub_rel_flags(
    sh_op: ShiftOp,
    width: Width,
    raw_c: u8,
    f_out: ArchFlags,
    prev: RelFlags,
) -> RelFlags {
    let cnt = (raw_c & spec_shift_mask(width)) as u64;
    let bits = spec_width_bits(width);
    match sh_op {
        ShiftOp::Rol | ShiftOp::Ror => RelFlags {
            cf: if cnt < bits { SecBit::Public(f_out.cf) } else { SecBit::Secret },
            of: if cnt == 1u64 { SecBit::Public(f_out.of) } else { SecBit::Secret },
            ..prev
        },
        _ => if cnt >= bits {
            spec_flags_taint_arith(prev.df)
        } else {
            RelFlags {
                cf: SecBit::Public(f_out.cf),
                pf: SecBit::Public(f_out.pf),
                af: SecBit::Secret,
                zf: SecBit::Public(f_out.zf),
                sf: SecBit::Public(f_out.sf),
                of: if cnt == 1u64 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                df: prev.df,
            }
        },
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
fn step_sym_shift_imm_pub(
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
    c: u8,
    loc: SymDstLoc,
    aw_a: AbsWord,
    h1: PubOpHint,
    hc: PubOpHint,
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
        (hc.node as nat) < nodes@.len(),
        nodes@[hc.node as int] == SymNode::Const(c as u64),
        match inst {
            X86Inst::Shift { sh_op: _, width, has_rex, dst, count } => {
                count == ShiftCount::Imm(c)
                && (c & spec_shift_mask(width)) != 0
                && spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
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
                        spec_step_shift_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::Shift { sh_op, width, has_rex, dst, .. } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let is_rot = matches!(sh_op, ShiftOp::Rol | ShiftOp::Ror);
    let mut res_ok = false;
    let mut res_aw = word_secret_abs();
    if let Some(rn) = hint.res_node {
        if (rn as usize) < nodes.len()
            && sym_node_eq(nodes[rn as usize], SymNode::ShiftVal { sh_op, w: width, a: h1.node, cnt: hc.node })
        {
            res_ok = true;
            res_aw = word_from_node_abs(rn, nodes.len());
        }
    }
    let cnt = (c & shift_mask(width)) as u64;
    let bits = width_bits(width);
    let sf_out = if is_rot {
        SymFlags {
            cf: if cnt < bits {
                check_opt_shift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[0], sh_op, width, h1.node, hc.node, FlagId::Cf)
            } else {
                AbsFlag::Secret
            },
            of: if cnt == 1 {
                check_opt_shift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[5], sh_op, width, h1.node, hc.node, FlagId::Of)
            } else {
                AbsFlag::Secret
            },
            ..core.flags
        }
    } else if cnt >= bits {
        SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        }
    } else {
        SymFlags {
            cf: check_opt_shift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[0], sh_op, width, h1.node, hc.node, FlagId::Cf),
            pf: check_opt_shift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[1], sh_op, width, h1.node, hc.node, FlagId::Pf),
            af: AbsFlag::Secret,
            zf: check_opt_shift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[3], sh_op, width, h1.node, hc.node, FlagId::Zf),
            sf: check_opt_shift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[4], sh_op, width, h1.node, hc.node, FlagId::Sf),
            of: if cnt == 1 {
                check_opt_shift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[5], sh_op, width, h1.node, hc.node, FlagId::Of)
            } else {
                AbsFlag::Secret
            },
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        }
    };
    if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, res_aw, sf_out, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_shift_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_shift_obs_ct);
        assert(((c as u64) & 0xffu64) as u8 == c) by (bit_vector);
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
                    spec_step_shift_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap();
            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
            let va = spec_word_to_public(sw_ex_a, width).unwrap();
            let na = spec_eval_node(nodes@, h1.node as nat, env);
            lemma_eval_const_node(nodes@, hc.node as nat, c as u64, env);
            let dummy_f = spec_dummy_arch_flags();
            lemma_isa_width_mask_invariance(width, va, na, 0u64, 0u64);
            assert(spec_compute_shift(sh_op, width, va, c, dummy_f) == spec_compute_shift(sh_op, width, na, c, dummy_f));
            let (res_v, f_out) = spec_compute_shift(sh_op, width, va, c, dummy_f);
            if res_ok {
                let rn = hint.res_node.unwrap();
                lemma_eval_shift_val_node(nodes@, num_vars as int, rn as nat, sh_op, width, h1.node, hc.node, env);
                reveal(spec_eval_shift_val);
            }
            let rf_ex = spec_shift_pub_rel_flags(sh_op, width, c, f_out, rel_pre.flags);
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
fn step_sym_shift_imm_tainted(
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
    c: u8,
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
            X86Inst::Shift { sh_op: _, width, has_rex, dst, count } => {
                count == ShiftCount::Imm(c)
                && (c & spec_shift_mask(width)) != 0
                && spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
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
                        spec_step_shift_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::Shift { sh_op, width, has_rex, dst, .. } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let is_rot = matches!(sh_op, ShiftOp::Rol | ShiftOp::Ror);
    let sf_out = if is_rot {
        SymFlags { cf: AbsFlag::Secret, of: AbsFlag::Secret, ..core.flags }
    } else {
        SymFlags {
            cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
            zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        }
    };
    let sec_aw = word_secret_abs();
    if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, sec_aw, sf_out, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_shift_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_shift_obs_ct);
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
                    spec_step_shift_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap();
            match spec_word_to_public(sw_ex_a, width) {
                Some(va) => {
                    let dummy_f = spec_dummy_arch_flags();
                    let (res_v, f_out) = spec_compute_shift(sh_op, width, va, c, dummy_f);
                    let rf_ex = spec_shift_pub_rel_flags(sh_op, width, c, f_out, rel_pre.flags);
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, sec_aw, env), spec_word_from_public(res_v), width));
                    assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                }
                None => {
                    let rf_ex = if is_rot {
                        RelFlags { cf: SecBit::Secret, of: SecBit::Secret, ..rel_pre.flags }
                    } else {
                        spec_flags_taint_arith(rel_pre.flags.df)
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
fn step_sym_shift_imm(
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
    c: u8,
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
        match inst {
            X86Inst::Shift { count, .. } => count == ShiftCount::Imm(c),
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
                        spec_step_shift_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::Shift { width, has_rex, dst, .. } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let Some(aw_a) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, has_rex) else {
        return false;
    };
    let bound_opt = *bound_load;
    if (c & shift_mask(width)) == 0 {
        return step_sym_shift_imm_zero(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, c, loc, aw_a);
    }
    if let (Some(h1), Some(hc)) = (hint.op1_pub, hint.op2_pub) {
        if check_word_pub_masked(nodes, num_vars, steps, aw_a, width, h1)
            && (hc.node as usize) < nodes.len()
            && sym_node_eq(nodes[hc.node as usize], SymNode::Const(c as u64))
        {
            return step_sym_shift_imm_pub(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, hint, c, loc, aw_a, h1, hc);
        }
    }
    step_sym_shift_imm_tainted(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, c, loc)
}

#[verifier::rlimit(45)]
fn step_sym_shift_cl(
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
        match inst {
            X86Inst::Shift { count, .. } => count == ShiftCount::Cl,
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
                        spec_step_shift_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::Shift { sh_op, width, has_rex, dst, .. } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let is_rot = matches!(sh_op, ShiftOp::Rol | ShiftOp::Ror);
    let aw_cl = read_reg_abs_exec(&core.regs, 1, Width::W8, true, Ghost(nodes@.len() as int));
    let Some(hc) = hint.op2_pub else { return false; };
    if !check_word_pub_masked(nodes, num_vars, steps, aw_cl, Width::W8, hc) {
        return false;
    }
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let Some(aw_a) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, has_rex) else {
        return false;
    };
    let mut pub_res = false;
    let mut out_aw = word_secret_abs();
    if let (Some(h1), Some(rn)) = (hint.op1_pub, hint.res_node) {
        if check_word_pub_masked(nodes, num_vars, steps, aw_a, width, h1)
            && (rn as usize) < nodes.len()
            && sym_node_eq(nodes[rn as usize], SymNode::ShiftVal { sh_op, w: width, a: h1.node, cnt: hc.node })
        {
            pub_res = true;
            out_aw = word_from_node_abs(rn, nodes.len());
        }
    }
    let sf_out = if is_rot {
        SymFlags { cf: AbsFlag::Secret, of: AbsFlag::Secret, ..core.flags }
    } else {
        SymFlags {
            cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
            zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        }
    };
    if !write_loc_sym(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, has_rex, out_aw, sf_out, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_shift_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_shift_obs_ct);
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
                    spec_step_shift_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let sw_cl = spec_instantiate_word(nodes@, aw_cl, env);
            let vc = spec_eval_node(nodes@, hc.node as nat, env);
            lemma_cl_pub_masked_extract(sw_cl, vc);
            let raw_c = spec_extract_byte(vc, 0);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, has_rex).unwrap();
            let dummy_f = spec_dummy_arch_flags();
            if (raw_c & spec_shift_mask(width)) == 0u8 {
                if pub_res {
                    let h1 = hint.op1_pub.unwrap();
                    let rn = hint.res_node.unwrap();
                    lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
                    let va = spec_word_to_public(sw_ex_a, width).unwrap();
                    let na = spec_eval_node(nodes@, h1.node as nat, env);
                    lemma_eval_shift_val_node(nodes@, num_vars as int, rn as nat, sh_op, width, h1.node, hc.node, env);
                    reveal(spec_eval_shift_val);
                    lemma_compute_shift_props(sh_op, width, na, raw_c, dummy_f, dummy_f);
                    let mask = spec_width_mask(width);
                    assert(((na & mask) & mask) == (na & mask)) by (bit_vector);
                    lemma_public_masked_eq_word_subsumes(sw_ex_a, va, spec_eval_node(nodes@, rn as nat, env), width);
                }
                assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), sw_ex_a, width));
                assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rel_pre.flags));
            } else {
                match spec_word_to_public(sw_ex_a, width) {
                    Some(va) => {
                        let (res_v, f_out) = spec_compute_shift(sh_op, width, va, raw_c, dummy_f);
                        if pub_res {
                            let h1 = hint.op1_pub.unwrap();
                            let rn = hint.res_node.unwrap();
                            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
                            let na = spec_eval_node(nodes@, h1.node as nat, env);
                            lemma_isa_width_mask_invariance(width, va, na, 0u64, 0u64);
                            assert(spec_compute_shift(sh_op, width, va, raw_c, dummy_f) == spec_compute_shift(sh_op, width, na, raw_c, dummy_f));
                            lemma_eval_shift_val_node(nodes@, num_vars as int, rn as nat, sh_op, width, h1.node, hc.node, env);
                            reveal(spec_eval_shift_val);
                        }
                        let rf_ex = spec_shift_pub_rel_flags(sh_op, width, raw_c, f_out, rel_pre.flags);
                        assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), spec_word_from_public(res_v), width));
                        assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                    }
                    None => {
                        if pub_res {
                            let _ = spec_instantiate_word(nodes@, aw_a, env);
                            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
                            assert(false);
                        }
                        let rf_ex = if is_rot {
                            RelFlags { cf: SecBit::Secret, of: SecBit::Secret, ..rel_pre.flags }
                        } else {
                            spec_flags_taint_arith(rel_pre.flags.df)
                        };
                        assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), spec_word_secret(), width));
                        assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                    }
                }
            }
        };
    }
    true
}

pub(crate) fn step_sym_shift(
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
        matches!(inst, X86Inst::Shift { .. }),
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
                        spec_step_shift_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::Shift { count, .. } = inst else { return false; };
    match count {
        ShiftCount::Imm(c) => step_sym_shift_imm(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint, c),
        ShiftCount::Cl => step_sym_shift_cl(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
    }
}

fn check_opt_dshift_flag(
    nodes: &[SymNode],
    Ghost(num_vars): Ghost<int>,
    opt_idx: Option<u16>,
    left: bool,
    w: Width,
    dst: u16,
    src: u16,
    cnt: u16,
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
                        spec_compute_double_shift(
                            left,
                            w,
                            spec_eval_node(nodes@, dst as nat, env),
                            spec_eval_node(nodes@, src as nat, env),
                            spec_extract_byte(spec_eval_node(nodes@, cnt as nat, env), 0),
                            spec_dummy_arch_flags(),
                        ).1,
                        which,
                    ),
                ),
            ),
{
    if let Some(fn_idx) = opt_idx {
        if (fn_idx as usize) < nodes.len()
            && sym_node_eq(nodes[fn_idx as usize], SymNode::DoubleShiftFlag { left, w, dst, src, cnt, which })
        {
            proof {
                assert forall|env: PubEnv|
                    sec_bit_subsumes(
                        #[trigger] spec_instantiate_flag(nodes@, AbsFlag::Sym(fn_idx), env),
                        SecBit::Public(
                            spec_pick_arch_flag(
                                spec_compute_double_shift(
                                    left,
                                    w,
                                    spec_eval_node(nodes@, dst as nat, env),
                                    spec_eval_node(nodes@, src as nat, env),
                                    spec_extract_byte(spec_eval_node(nodes@, cnt as nat, env), 0),
                                    spec_dummy_arch_flags(),
                                ).1,
                                which,
                            ),
                        ),
                    )
                by {
                    lemma_eval_dshift_flag_node(nodes@, num_vars, fn_idx as nat, left, w, dst, src, cnt, which, env);
                };
            }
            return AbsFlag::Sym(fn_idx);
        }
    }
    AbsFlag::Secret
}

#[verifier::rlimit(40)]
fn step_sym_dshift_imm_noop(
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
    c: u8,
    loc: SymDstLoc,
    aw_d: AbsWord,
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
        spec_abs_word_wf(aw_d, nodes@.len() as int),
        match inst {
            X86Inst::DoubleShift { left: _, width, dst, src_reg, count } => {
                count == ShiftCount::Imm(c)
                && src_reg < 16
                && width != Width::W8
                && ((c & spec_shift_mask(width)) as u64) == 0
                && spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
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
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_d, env), spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap(), width)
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
                        spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::DoubleShift { width, dst, .. } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let sf_keep = core.flags;
    if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, true, aw_d, sf_keep, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_dshift_bt_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_dshift_bt_obs_ct);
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
                    spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_d = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
            assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw_d, env), sw_ex_d, width));
            assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_keep, env), rel_pre.flags));
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
fn step_sym_dshift_imm_pub(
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
    c: u8,
    loc: SymDstLoc,
    aw_d: AbsWord,
    aw_s: AbsWord,
    hd: PubOpHint,
    hs: PubOpHint,
    hc: PubOpHint,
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
        spec_abs_word_wf(aw_d, nodes@.len() as int),
        spec_abs_word_wf(aw_s, nodes@.len() as int),
        (hd.node as nat) < nodes@.len(),
        (hs.node as nat) < nodes@.len(),
        (hc.node as nat) < nodes@.len(),
        nodes@[hc.node as int] == SymNode::Const(c as u64),
        match inst {
            X86Inst::DoubleShift { left: _, width, dst, src_reg, count } => {
                count == ShiftCount::Imm(c)
                && src_reg < 16
                && width != Width::W8
                && ((c & spec_shift_mask(width)) as u64) > 0
                && ((c & spec_shift_mask(width)) as u64) <= spec_width_bits(width)
                && aw_s == spec_read_reg_abs(old(core).regs@, src_reg, width, true)
                && (forall|env: PubEnv|
                    #[trigger] spec_instantiate_word(nodes@, aw_s, env)
                        == spec_read_reg_rel(spec_instantiate_regs(nodes@, old(core).regs@, env), src_reg, width, true))
                && spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
                && (forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                        let sw_d = #[trigger] spec_instantiate_word(nodes@, aw_d, env);
                        let sw_s = spec_instantiate_word(nodes@, aw_s, env);
                        spec_word_to_public(sw_d, width).is_some()
                            && (spec_word_to_public(sw_d, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, hd.node as nat, env) & spec_width_mask(width))
                            && spec_word_to_public(sw_s, width).is_some()
                            && (spec_word_to_public(sw_s, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, hs.node as nat, env) & spec_width_mask(width))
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
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_d, env), spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap(), width)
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
                        spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::DoubleShift { left, width, dst, src_reg, .. } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let mut res_ok = false;
    let mut res_aw = word_secret_abs();
    if let Some(rn) = hint.res_node {
        if (rn as usize) < nodes.len()
            && sym_node_eq(nodes[rn as usize], SymNode::DoubleShiftVal { left, w: width, dst: hd.node, src: hs.node, cnt: hc.node })
        {
            res_ok = true;
            res_aw = word_from_node_abs(rn, nodes.len());
        }
    }
    let cnt = (c & shift_mask(width)) as u64;
    let bits = width_bits(width);
    let sf_out = if cnt == bits {
        SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        }
    } else {
        SymFlags {
            cf: check_opt_dshift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[0], left, width, hd.node, hs.node, hc.node, FlagId::Cf),
            pf: check_opt_dshift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[1], left, width, hd.node, hs.node, hc.node, FlagId::Pf),
            af: AbsFlag::Secret,
            zf: check_opt_dshift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[3], left, width, hd.node, hs.node, hc.node, FlagId::Zf),
            sf: check_opt_dshift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[4], left, width, hd.node, hs.node, hc.node, FlagId::Sf),
            of: if cnt == 1 {
                check_opt_dshift_flag(nodes, Ghost(num_vars as int), hint.flag_nodes[5], left, width, hd.node, hs.node, hc.node, FlagId::Of)
            } else {
                AbsFlag::Secret
            },
            df: core.flags.df,
            if_flag: core.flags.if_flag,
        }
    };
    if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, true, res_aw, sf_out, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_dshift_bt_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_dshift_bt_obs_ct);
        assert(((c as u64) & 0xffu64) as u8 == c) by (bit_vector);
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
                    spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_d = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
            let sw_ex_s = spec_read_reg_rel(rel_pre.regs, src_reg, width, true);
            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_d, env), sw_ex_d, width);
            let _ = spec_instantiate_word(nodes@, aw_s, env);
            let vd = spec_word_to_public(sw_ex_d, width).unwrap();
            let vs = spec_word_to_public(sw_ex_s, width).unwrap();
            let nd = spec_eval_node(nodes@, hd.node as nat, env);
            let ns = spec_eval_node(nodes@, hs.node as nat, env);
            lemma_eval_const_node(nodes@, hc.node as nat, c as u64, env);
            let dummy_f = spec_dummy_arch_flags();
            lemma_isa_width_mask_invariance(width, vd, nd, vs, ns);
            assert(spec_compute_double_shift(left, width, vd, vs, c, dummy_f) == spec_compute_double_shift(left, width, nd, ns, c, dummy_f));
            let (res_v, f_out) = spec_compute_double_shift(left, width, vd, vs, c, dummy_f);
            if res_ok {
                let rn = hint.res_node.unwrap();
                lemma_eval_dshift_val_node(nodes@, num_vars as int, rn as nat, left, width, hd.node, hs.node, hc.node, env);
            }
            let rf_ex = if cnt == bits {
                spec_flags_taint_arith(rel_pre.flags.df)
            } else {
                RelFlags {
                    cf: SecBit::Public(f_out.cf),
                    pf: SecBit::Public(f_out.pf),
                    af: SecBit::Secret,
                    zf: SecBit::Public(f_out.zf),
                    sf: SecBit::Public(f_out.sf),
                    of: if cnt == 1u64 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                    df: rel_pre.flags.df,
                }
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
fn step_sym_dshift_imm_tainted(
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
    c: u8,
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
            X86Inst::DoubleShift { left: _, width, dst, src_reg, count } => {
                count == ShiftCount::Imm(c)
                && src_reg < 16
                && width != Width::W8
                && ((c & spec_shift_mask(width)) as u64) > 0
                && spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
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
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).is_some()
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
                        spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::DoubleShift { left, width, dst, src_reg, .. } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let sf_out = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    let sec_aw = word_secret_abs();
    if !write_loc_sym(nodes, num_vars, regions, region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, true, sec_aw, sf_out, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_dshift_bt_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_dshift_bt_obs_ct);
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
                    spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_d = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
            let sw_ex_s = spec_read_reg_rel(rel_pre.regs, src_reg, width, true);
            let cnt = (c & spec_shift_mask(width)) as u64;
            let bits = spec_width_bits(width);
            if cnt > bits {
                let rf_ex = spec_flags_taint_arith(rel_pre.flags.df);
                assert(sec_word_subsumes(spec_instantiate_word(nodes@, sec_aw, env), spec_word_secret(), width));
                assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
            } else {
                match (spec_word_to_public(sw_ex_d, width), spec_word_to_public(sw_ex_s, width)) {
                    (Some(vd), Some(vs)) => {
                        let (res_v, f_out) = spec_compute_double_shift(left, width, vd, vs, c, spec_dummy_arch_flags());
                        let rf_ex = if cnt == bits {
                            spec_flags_taint_arith(rel_pre.flags.df)
                        } else {
                            RelFlags {
                                cf: SecBit::Public(f_out.cf),
                                pf: SecBit::Public(f_out.pf),
                                af: SecBit::Secret,
                                zf: SecBit::Public(f_out.zf),
                                sf: SecBit::Public(f_out.sf),
                                of: if cnt == 1u64 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                                df: rel_pre.flags.df,
                            }
                        };
                        assert(sec_word_subsumes(spec_instantiate_word(nodes@, sec_aw, env), spec_word_from_public(res_v), width));
                        assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                    }
                    _ => {
                        let rf_ex = spec_flags_taint_arith(rel_pre.flags.df);
                        assert(sec_word_subsumes(spec_instantiate_word(nodes@, sec_aw, env), spec_word_secret(), width));
                        assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                    }
                }
            }
        };
    }
    true
}

#[verifier::rlimit(30)]
fn step_sym_dshift_imm(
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
    c: u8,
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
        match inst {
            X86Inst::DoubleShift { count, .. } => count == ShiftCount::Imm(c),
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
                        spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::DoubleShift { width, dst, src_reg, .. } = inst else { return false; };
    if src_reg >= 16 || matches!(width, Width::W8) {
        return false;
    }
    let fallthrough = core.rip.wrapping_add(inst_len);
    let aw_s = read_reg_abs_exec(&core.regs, src_reg, width, true, Ghost(nodes@.len() as int));
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let Some(aw_d) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, true) else {
        return false;
    };
    let bound_opt = *bound_load;
    let cnt = (c & shift_mask(width)) as u64;
    let bits = width_bits(width);
    if cnt == 0 {
        return step_sym_dshift_imm_noop(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, c, loc, aw_d);
    }
    if cnt <= bits {
        if let (Some(hd), Some(hs), Some(hc)) = (hint.op1_pub, hint.op2_pub, hint.op3_pub) {
            if check_word_pub_masked(nodes, num_vars, steps, aw_d, width, hd)
                && check_word_pub_masked(nodes, num_vars, steps, aw_s, width, hs)
                && (hc.node as usize) < nodes.len()
                && sym_node_eq(nodes[hc.node as usize], SymNode::Const(c as u64))
            {
                return step_sym_dshift_imm_pub(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, hint, c, loc, aw_d, aw_s, hd, hs, hc);
            }
        }
    }
    step_sym_dshift_imm_tainted(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, c, loc)
}

proof fn lemma_dshift_cl_pub_subsumes(
    nodes: Seq<SymNode>,
    num_vars: int,
    left: bool,
    width: Width,
    hd_node: u16,
    hs_node: u16,
    hc_node: u16,
    rn: u16,
    aw_d: AbsWord,
    aw_s: AbsWord,
    out_aw: AbsWord,
    sw_ex_d: SecWord,
    sw_ex_s: SecWord,
    raw_c: u8,
    env: PubEnv,
)
    requires
        spec_nodes_wf(nodes, num_vars),
        width != Width::W8,
        (rn as nat) < nodes.len(),
        nodes[rn as int] == (SymNode::DoubleShiftVal { left, w: width, dst: hd_node, src: hs_node, cnt: hc_node }),
        spec_instantiate_word(nodes, out_aw, env) == spec_word_from_public(spec_eval_node(nodes, rn as nat, env)),
        raw_c == spec_extract_byte(spec_eval_node(nodes, hc_node as nat, env), 0),
        sec_word_subsumes(spec_instantiate_word(nodes, aw_d, env), sw_ex_d, width),
        spec_instantiate_word(nodes, aw_s, env) == sw_ex_s,
        spec_word_to_public(spec_instantiate_word(nodes, aw_d, env), width).is_some(),
        (spec_word_to_public(spec_instantiate_word(nodes, aw_d, env), width).unwrap() & spec_width_mask(width))
            == (spec_eval_node(nodes, hd_node as nat, env) & spec_width_mask(width)),
        spec_word_to_public(spec_instantiate_word(nodes, aw_s, env), width).is_some(),
        (spec_word_to_public(spec_instantiate_word(nodes, aw_s, env), width).unwrap() & spec_width_mask(width))
            == (spec_eval_node(nodes, hs_node as nat, env) & spec_width_mask(width)),
    ensures
        ({
            let cnt = (raw_c & spec_shift_mask(width)) as u64;
            let bits = spec_width_bits(width);
            let dummy_f = spec_dummy_arch_flags();
            if cnt == 0u64 || cnt > bits {
                sec_word_subsumes(spec_instantiate_word(nodes, out_aw, env), sw_ex_d, width)
            } else {
                spec_word_to_public(sw_ex_d, width).is_some()
                    && spec_word_to_public(sw_ex_s, width).is_some()
                    && sec_word_subsumes(
                        spec_instantiate_word(nodes, out_aw, env),
                        spec_word_from_public(
                            spec_compute_double_shift(
                                left, width,
                                spec_word_to_public(sw_ex_d, width).unwrap(),
                                spec_word_to_public(sw_ex_s, width).unwrap(),
                                raw_c, dummy_f,
                            ).0
                        ),
                        width,
                    )
            }
        }),
{
    let cnt = (raw_c & spec_shift_mask(width)) as u64;
    let bits = spec_width_bits(width);
    let dummy_f = spec_dummy_arch_flags();
    lemma_subsumes_word_to_public(spec_instantiate_word(nodes, aw_d, env), sw_ex_d, width);
    let vd = spec_word_to_public(sw_ex_d, width).unwrap();
    let vs = spec_word_to_public(sw_ex_s, width).unwrap();
    let nd = spec_eval_node(nodes, hd_node as nat, env);
    let ns = spec_eval_node(nodes, hs_node as nat, env);
    lemma_eval_dshift_val_node(nodes, num_vars, rn as nat, left, width, hd_node, hs_node, hc_node, env);
    if cnt == 0u64 || cnt > bits {
        lemma_compute_double_shift_props(left, width, nd, ns, raw_c, dummy_f, dummy_f);
        let mask = spec_width_mask(width);
        assert(((nd & mask) & mask) == (nd & mask)) by (bit_vector);
        lemma_public_masked_eq_word_subsumes(sw_ex_d, vd, spec_eval_node(nodes, rn as nat, env), width);
    } else {
        lemma_isa_width_mask_invariance(width, vd, nd, vs, ns);
        assert(spec_compute_double_shift(left, width, vd, vs, raw_c, dummy_f)
            == spec_compute_double_shift(left, width, nd, ns, raw_c, dummy_f));
    }
}

#[verifier::rlimit(45)]
fn step_sym_dshift_cl(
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
        match inst {
            X86Inst::DoubleShift { count, .. } => count == ShiftCount::Cl,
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
                        spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::DoubleShift { left, width, dst, src_reg, .. } = inst else { return false; };
    if src_reg >= 16 || matches!(width, Width::W8) {
        return false;
    }
    let fallthrough = core.rip.wrapping_add(inst_len);
    let aw_s = read_reg_abs_exec(&core.regs, src_reg, width, true, Ghost(nodes@.len() as int));
    let aw_cl = read_reg_abs_exec(&core.regs, 1, Width::W8, true, Ghost(nodes@.len() as int));
    let Some(hc) = hint.op3_pub else { return false; };
    if !check_word_pub_masked(nodes, num_vars, steps, aw_cl, Width::W8, hc) {
        return false;
    }
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let Some(aw_d) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, true) else {
        return false;
    };
    let mut pub_res = false;
    let mut out_aw = word_secret_abs();
    if !matches!(width, Width::W16) {
        if let (Some(hd), Some(hs), Some(rn)) = (hint.op1_pub, hint.op2_pub, hint.res_node) {
            if check_word_pub_masked(nodes, num_vars, steps, aw_d, width, hd)
                && check_word_pub_masked(nodes, num_vars, steps, aw_s, width, hs)
                && (rn as usize) < nodes.len()
                && sym_node_eq(nodes[rn as usize], SymNode::DoubleShiftVal { left, w: width, dst: hd.node, src: hs.node, cnt: hc.node })
            {
                pub_res = true;
                out_aw = word_from_node_abs(rn, nodes.len());
            }
        }
    }
    let sf_out = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    if !write_loc_sym(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, true, out_aw, sf_out, fallthrough) {
        return false;
    }
    proof {
        reveal(spec_step_dshift_bt_ct);
        reveal(spec_step_obs_raw_ct);
        reveal(spec_step_dshift_bt_obs_ct);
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
                    spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                )
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
            let sw_cl = spec_instantiate_word(nodes@, aw_cl, env);
            let vc = spec_eval_node(nodes@, hc.node as nat, env);
            lemma_cl_pub_masked_extract(sw_cl, vc);
            let raw_c = spec_extract_byte(vc, 0);
            let _ = spec_resolve_rm_ct(rel_pre, dst, width, fallthrough);
            let sw_ex_d = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
            let sw_ex_s = spec_read_reg_rel(rel_pre.regs, src_reg, width, true);
            let dummy_f = spec_dummy_arch_flags();
            let cnt = (raw_c & spec_shift_mask(width)) as u64;
            let bits = spec_width_bits(width);
            if pub_res {
                let hd = hint.op1_pub.unwrap();
                let hs = hint.op2_pub.unwrap();
                let rn = hint.res_node.unwrap();
                let _ = spec_instantiate_word(nodes@, aw_d, env);
                let _ = spec_instantiate_word(nodes@, aw_s, env);
                let _ = spec_instantiate_word(nodes@, out_aw, env);
                lemma_dshift_cl_pub_subsumes(
                    nodes@, num_vars as int, left, width,
                    hd.node, hs.node, hc.node, rn,
                    aw_d, aw_s, out_aw, sw_ex_d, sw_ex_s, raw_c, env,
                );
            }
            if cnt == 0u64 {
                assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), sw_ex_d, width));
                assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rel_pre.flags));
            } else if cnt > bits {
                assert((raw_c & 31u8) <= 31u8 && (raw_c & 63u8) <= 63u8) by (bit_vector);
                assert(width == Width::W16);
                assert(!pub_res);
                let rf_ex = spec_flags_taint_arith(rel_pre.flags.df);
                assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), spec_word_secret(), width));
                assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
            } else {
                match (spec_word_to_public(sw_ex_d, width), spec_word_to_public(sw_ex_s, width)) {
                    (Some(vd), Some(vs)) => {
                        let (res_v, f_out) = spec_compute_double_shift(left, width, vd, vs, raw_c, dummy_f);
                        let rf_ex = if cnt == bits {
                            spec_flags_taint_arith(rel_pre.flags.df)
                        } else {
                            RelFlags {
                                cf: SecBit::Public(f_out.cf),
                                pf: SecBit::Public(f_out.pf),
                                af: SecBit::Secret,
                                zf: SecBit::Public(f_out.zf),
                                sf: SecBit::Public(f_out.sf),
                                of: if cnt == 1u64 { SecBit::Public(f_out.of) } else { SecBit::Secret },
                                df: rel_pre.flags.df,
                            }
                        };
                        assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), spec_word_from_public(res_v), width));
                        assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                    }
                    _ => {
                        let rf_ex = spec_flags_taint_arith(rel_pre.flags.df);
                        assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), spec_word_secret(), width));
                        assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                    }
                }
            }
        };
    }
    true
}

#[verifier::rlimit(45)]
fn step_sym_bt(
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
        matches!(inst, X86Inst::BitTest { .. }),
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
                        spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let X86Inst::BitTest { set_bit, width, base, bit_off } = inst else { return false; };
    if matches!(width, Width::W8)
        || matches!(bit_off, Operand::Mem(_))
        || (matches!(base, RegOrMem::Mem(_)) && !matches!(bit_off, Operand::Imm(_)))
    {
        return false;
    }
    let fallthrough = core.rip.wrapping_add(inst_len);
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, base, width, fallthrough, hint.mem_dst) else {
        return false;
    };
    let Some(aw_b) = read_operand_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, bit_off, width, true, fallthrough, None) else {
        return false;
    };
    let Some(aw_a) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, true) else {
        return false;
    };

    let mut pub_ok = false;
    let mut cf_ok = false;
    let mut res_ok = false;
    let mut out_aw = word_secret_abs();
    let mut sf_out = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: core.flags.zf, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    if let (Some(h1), Some(h2)) = (hint.op1_pub, hint.op2_pub) {
        if check_word_pub_masked(nodes, num_vars, steps, aw_a, width, h1)
            && check_word_pub_masked(nodes, num_vars, steps, aw_b, width, h2)
        {
            pub_ok = true;
            let mut f_cf = AbsFlag::Secret;
            if let Some(fn_cf) = hint.flag_nodes[0] {
                if (fn_cf as usize) < nodes.len()
                    && sym_node_eq(nodes[fn_cf as usize], SymNode::BtCf { w: width, a: h1.node, bit_off: h2.node })
                {
                    cf_ok = true;
                    f_cf = AbsFlag::Sym(fn_cf);
                }
            }
            sf_out = SymFlags {
                cf: f_cf, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                zf: core.flags.zf, sf: AbsFlag::Secret, of: AbsFlag::Secret,
                df: core.flags.df,
                if_flag: core.flags.if_flag,
            };
            if set_bit {
                if let Some(rn) = hint.res_node {
                    if (rn as usize) < nodes.len()
                        && sym_node_eq(nodes[rn as usize], SymNode::BitSetVal { w: width, a: h1.node, bit_off: h2.node })
                    {
                        res_ok = true;
                        out_aw = word_from_node_abs(rn, nodes.len());
                    }
                }
            }
        }
    }

    if set_bit {
        if !write_loc_sym(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, width, true, out_aw, sf_out, fallthrough) {
            return false;
        }
        proof {
            reveal(spec_step_dshift_bt_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_dshift_bt_obs_ct);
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
                        spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                    )
                })
            by {
                let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
                let _ = spec_resolve_rm_ct(rel_pre, base, width, fallthrough);
                let sw_ex_b = spec_read_operand_ct(rel_pre, bit_off, width, true, fallthrough).unwrap().0;
                let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
                if pub_ok {
                    let h1 = hint.op1_pub.unwrap();
                    let h2 = hint.op2_pub.unwrap();
                    lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
                    lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_b, env), sw_ex_b, width);
                    let va = spec_word_to_public(sw_ex_a, width).unwrap();
                    let vb = spec_word_to_public(sw_ex_b, width).unwrap();
                    let na = spec_eval_node(nodes@, h1.node as nat, env);
                    let nb = spec_eval_node(nodes@, h2.node as nat, env);
                    lemma_bt_width_mask_invariance(width, va, na, vb, nb);
                    if cf_ok {
                        lemma_eval_bt_cf_node(nodes@, num_vars as int, hint.flag_nodes[0].unwrap() as nat, width, h1.node, h2.node, env);
                    }
                    if res_ok {
                        lemma_eval_bit_set_val_node(nodes@, num_vars as int, hint.res_node.unwrap() as nat, width, h1.node, h2.node, env);
                    }
                    let bidx = vb & spec_width_bits(width).wrapping_sub(1u64);
                    let cf = ((va >> bidx) & 1u64) != 0u64;
                    let res_v = (va | (1u64 << bidx)) & spec_width_mask(width);
                    let rf_ex = RelFlags {
                        cf: SecBit::Public(cf), pf: SecBit::Secret, af: SecBit::Secret,
                        zf: rel_pre.flags.zf, sf: SecBit::Secret, of: SecBit::Secret, df: rel_pre.flags.df,
                    };
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), spec_word_from_public(res_v), width));
                    assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                } else {
                    match (spec_word_to_public(sw_ex_a, width), spec_word_to_public(sw_ex_b, width)) {
                        (Some(va), Some(vb)) => {
                            let bidx = vb & spec_width_bits(width).wrapping_sub(1u64);
                            let cf = ((va >> bidx) & 1u64) != 0u64;
                            let res_v = (va | (1u64 << bidx)) & spec_width_mask(width);
                            let rf_ex = RelFlags {
                                cf: SecBit::Public(cf), pf: SecBit::Secret, af: SecBit::Secret,
                                zf: rel_pre.flags.zf, sf: SecBit::Secret, of: SecBit::Secret, df: rel_pre.flags.df,
                            };
                            assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), spec_word_from_public(res_v), width));
                            assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                        }
                        _ => {
                            let rf_ex = RelFlags {
                                cf: SecBit::Secret, pf: SecBit::Secret, af: SecBit::Secret,
                                zf: rel_pre.flags.zf, sf: SecBit::Secret, of: SecBit::Secret, df: rel_pre.flags.df,
                            };
                            assert(sec_word_subsumes(spec_instantiate_word(nodes@, out_aw, env), spec_word_secret(), width));
                            assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf_out, env), rf_ex));
                        }
                    }
                }
            };
        }
        true
    } else {
        core.flags = sf_out;
        core.rip = fallthrough;
        proof {
            reveal(spec_step_dshift_bt_ct);
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_dshift_bt_obs_ct);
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
                        spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                    )
                })
            by {
                let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                let _ = spec_resolve_rm_ct(rel_pre, base, width, fallthrough);
                let sw_ex_b = spec_read_operand_ct(rel_pre, bit_off, width, true, fallthrough).unwrap().0;
                let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
                if pub_ok {
                    let h1 = hint.op1_pub.unwrap();
                    let h2 = hint.op2_pub.unwrap();
                    lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
                    lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_b, env), sw_ex_b, width);
                    let va = spec_word_to_public(sw_ex_a, width).unwrap();
                    let vb = spec_word_to_public(sw_ex_b, width).unwrap();
                    let na = spec_eval_node(nodes@, h1.node as nat, env);
                    let nb = spec_eval_node(nodes@, h2.node as nat, env);
                    lemma_bt_width_mask_invariance(width, va, na, vb, nb);
                    if cf_ok {
                        lemma_eval_bt_cf_node(nodes@, num_vars as int, hint.flag_nodes[0].unwrap() as nat, width, h1.node, h2.node, env);
                    }
                }
                lemma_lift_non_mem_write_step(
                    nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                    inst, inst_len, env, spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                );
            };
        }
        true
    }
}

pub(crate) fn step_sym_dshift_bt(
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
        matches!(inst, X86Inst::DoubleShift { .. } | X86Inst::BitTest { .. }),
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
                        spec_step_dshift_bt_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    match inst {
        X86Inst::DoubleShift { count: ShiftCount::Imm(c), .. } =>
            step_sym_dshift_imm(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint, c),
        X86Inst::DoubleShift { count: ShiftCount::Cl, .. } =>
            step_sym_dshift_cl(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::BitTest { .. } =>
            step_sym_bt(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        _ => false,
    }
}

#[verifier::rlimit(35)]
fn step_sym_mul_oneop_pub(
    nodes: &[SymNode],
    num_vars: u16,
    regions: &[MemRegionSpec],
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
    ha: PubOpHint,
    hb: PubOpHint,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_regions_wf(regions@, nodes@.len() as int),
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
        *old(ov_len) <= old(overrides)@.len(),
        spec_overrides_wf(old(overrides)@.subrange(0, *old(ov_len) as int), regions@.len() as int, nodes@.len() as int),
        spec_abs_word_wf(aw_a, nodes@.len() as int),
        spec_abs_word_wf(aw_b, nodes@.len() as int),
        (ha.node as nat) < nodes@.len(),
        (hb.node as nat) < nodes@.len(),
        match inst {
            X86Inst::Mul { signed: _, width, form: MulForm::OneOp { src } } => {
                spec_sym_loc_wf(loc, nodes@, regions@, steps@, rdata_base, rdata@, width)
                && (forall|env: PubEnv|
                    #[trigger] spec_instantiate_word(nodes@, aw_a, env)
                        == spec_read_reg_rel(spec_instantiate_regs(nodes@, old(core).regs@, env), 0u8, width, true))
                && (forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env) ==> ({
                        let sw_a = #[trigger] spec_instantiate_word(nodes@, aw_a, env);
                        let sw_b = spec_instantiate_word(nodes@, aw_b, env);
                        spec_word_to_public(sw_a, width).is_some()
                            && (spec_word_to_public(sw_a, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, ha.node as nat, env) & spec_width_mask(width))
                            && spec_word_to_public(sw_b, width).is_some()
                            && (spec_word_to_public(sw_b, width).unwrap() & spec_width_mask(width))
                                == (spec_eval_node(nodes@, hb.node as nat, env) & spec_width_mask(width))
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
                        spec_resolve_rm_ct(rel_pre, src, width, ft).is_some()
                            && spec_resolve_rm_ct(rel_pre, src, width, ft).unwrap().0 == spec_eval_sym_loc(nodes@, loc, env)
                            && spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).is_some()
                            && sec_word_subsumes(spec_instantiate_word(nodes@, aw_b, env), spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap(), width)
                    }))
            }
            _ => false,
        },
    ensures
        final(overrides)@ == old(overrides)@,
        *final(ov_len) == *old(ov_len),
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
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
                    let rel_post = spec_instantiate_rel(
                        nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip,
                        final(overrides)@.subrange(0, *final(ov_len) as int), env,
                    );
                    spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                        && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                        && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                }))
        ),
{
    let X86Inst::Mul { signed, width, form: MulForm::OneOp { src } } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let mut lo_ok = false;
    let mut hi_ok = false;
    let mut ovf_ok = false;
    let mut lo_aw = word_secret_abs();
    let mut hi_aw = word_secret_abs();
    if let Some(rn) = hint.res_node {
        if (rn as usize) < nodes.len()
            && sym_node_eq(nodes[rn as usize], SymNode::MulLo { signed, w: width, a: ha.node, b: hb.node })
        {
            lo_ok = true;
            lo_aw = word_from_node_abs(rn, nodes.len());
        }
    }
    if let Some(rhn) = hint.res_hi_node {
        if (rhn as usize) < nodes.len()
            && sym_node_eq(nodes[rhn as usize], SymNode::MulHi { signed, w: width, a: ha.node, b: hb.node })
        {
            hi_ok = true;
            hi_aw = word_from_node_abs(rhn, nodes.len());
        }
    }
    let mut f_ovf = AbsFlag::Secret;
    if let Some(fov) = hint.flag_nodes[0] {
        if (fov as usize) < nodes.len()
            && sym_node_eq(nodes[fov as usize], SymNode::MulOvf { signed, w: width, a: ha.node, b: hb.node })
        {
            ovf_ok = true;
            f_ovf = AbsFlag::Sym(fov);
        }
    }
    let sf_out = SymFlags {
        cf: f_ovf, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: f_ovf,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    if matches!(width, Width::W8) {
        write_reg_abs_exec(&mut core.regs, 0, Width::W16, true, lo_aw, Ghost(nodes@.len() as int));
    } else {
        write_reg_abs_exec(&mut core.regs, 0, width, true, lo_aw, Ghost(nodes@.len() as int));
        write_reg_abs_exec(&mut core.regs, 2, width, true, hi_aw, Ghost(nodes@.len() as int));
    }
    core.flags = sf_out;
    core.rip = fallthrough;
    proof {
        reveal(spec_step_mul_div_ct);
        let ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
        assert forall|env: PubEnv|
            spec_step_env_ok(nodes@, regions@, steps@, rdata_base, rdata@, ovs, bound_opt, env)
            implies ({
                let rel_pre = #[trigger] spec_instantiate_rel(
                    nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env,
                );
                let rel_post = spec_instantiate_rel(
                    nodes@, regions@, final(core).regs@, final(core).flags, final(core).rip, ovs, env,
                );
                spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                    && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                    && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, src, width, fallthrough);
            let sw_ex_b = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
            let sw_ex_a = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
            let _ = spec_instantiate_word(nodes@, aw_a, env);
            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_b, env), sw_ex_b, width);
            let va = spec_word_to_public(sw_ex_a, width).unwrap();
            let vb = spec_word_to_public(sw_ex_b, width).unwrap();
            let na = spec_eval_node(nodes@, ha.node as nat, env);
            let nb = spec_eval_node(nodes@, hb.node as nat, env);
            lemma_isa_width_mask_invariance(width, va, na, vb, nb);
            assert(spec_compute_mul128(signed, width, va, vb) == spec_compute_mul128(signed, width, na, nb));
            let (lo_v, hi_v, _) = spec_compute_mul128(signed, width, va, vb);
            if lo_ok {
                lemma_eval_mul_lo_node(nodes@, num_vars as int, hint.res_node.unwrap() as nat, signed, width, ha.node, hb.node, env);
                reveal(spec_eval_mul_lo);
            }
            if hi_ok {
                lemma_eval_mul_hi_node(nodes@, num_vars as int, hint.res_hi_node.unwrap() as nat, signed, width, ha.node, hb.node, env);
            }
            if ovf_ok {
                lemma_eval_mul_ovf_node(nodes@, num_vars as int, hint.flag_nodes[0].unwrap() as nat, signed, width, ha.node, hb.node, env);
            }
            if width == Width::W8 {
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, 0u8, Width::W16, true,
                    spec_instantiate_word(nodes@, lo_aw, env), spec_word_from_public(lo_v),
                );
            } else {
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, 0u8, width, true,
                    spec_instantiate_word(nodes@, lo_aw, env), spec_word_from_public(lo_v),
                );
                let rg1 = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, spec_instantiate_word(nodes@, lo_aw, env));
                let rs1 = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, spec_word_from_public(lo_v));
                lemma_write_reg_rel_subsumes(
                    rg1, rs1, 2u8, width, true,
                    spec_instantiate_word(nodes@, hi_aw, env), spec_word_from_public(hi_v),
                );
            }
        };
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn step_sym_mul_oneop(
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
        matches!(inst, X86Inst::Mul { form: MulForm::OneOp { .. }, .. }),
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
                    spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                        && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                        && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                }))
        ),
{
    let X86Inst::Mul { signed, width, form: MulForm::OneOp { src } } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, src, width, fallthrough, hint.mem_src) else {
        return false;
    };
    let Some(aw_b) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, true) else {
        return false;
    };
    let bound_opt = *bound_load;
    let aw_a = read_reg_abs_exec(&core.regs, 0, width, true, Ghost(nodes@.len() as int));
    if let (Some(ha), Some(hb)) = (hint.op1_pub, hint.op2_pub) {
        if check_word_pub_masked(nodes, num_vars, steps, aw_a, width, ha)
            && check_word_pub_masked(nodes, num_vars, steps, aw_b, width, hb)
        {
            return step_sym_mul_oneop_pub(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bound_opt, inst, inst_len, hint, loc, aw_a, aw_b, ha, hb);
        }
    }
    let lo_aw = word_secret_abs();
    let hi_aw = word_secret_abs();
    let sf_out = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    if matches!(width, Width::W8) {
        write_reg_abs_exec(&mut core.regs, 0, Width::W16, true, lo_aw, Ghost(nodes@.len() as int));
    } else {
        write_reg_abs_exec(&mut core.regs, 0, width, true, lo_aw, Ghost(nodes@.len() as int));
        write_reg_abs_exec(&mut core.regs, 2, width, true, hi_aw, Ghost(nodes@.len() as int));
    }
    core.flags = sf_out;
    core.rip = fallthrough;
    proof {
        reveal(spec_step_mul_div_ct);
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
                spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                    && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                    && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, src, width, fallthrough);
            let sw_ex_b = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
            let sw_ex_a = spec_read_reg_rel(rel_pre.regs, 0u8, width, true);
            let (ex_lo, ex_hi) = match (spec_word_to_public(sw_ex_a, width), spec_word_to_public(sw_ex_b, width)) {
                (Some(va), Some(vb)) => {
                    let (lo_v, hi_v, _) = spec_compute_mul128(signed, width, va, vb);
                    (spec_word_from_public(lo_v), spec_word_from_public(hi_v))
                }
                _ => (spec_word_secret(), spec_word_secret()),
            };
            if width == Width::W8 {
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, 0u8, Width::W16, true,
                    spec_instantiate_word(nodes@, lo_aw, env), ex_lo,
                );
            } else {
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, 0u8, width, true,
                    spec_instantiate_word(nodes@, lo_aw, env), ex_lo,
                );
                let rg1 = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, spec_instantiate_word(nodes@, lo_aw, env));
                let rs1 = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, ex_lo);
                lemma_write_reg_rel_subsumes(
                    rg1, rs1, 2u8, width, true,
                    spec_instantiate_word(nodes@, hi_aw, env), ex_hi,
                );
            }
        };
    }
    true
}

#[verifier::rlimit(45)]
fn step_sym_mul_two(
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
        matches!(inst, X86Inst::Mul { form: MulForm::TwoOp { .. }, .. }),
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
                    spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                        && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                        && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                }))
        ),
{
    let X86Inst::Mul { signed, width, form: MulForm::TwoOp { dst_reg, src } } = inst else { return false; };
    if dst_reg >= 16 || matches!(width, Width::W8) || !signed {
        return false;
    }
    let fallthrough = core.rip.wrapping_add(inst_len);
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, src, width, fallthrough, hint.mem_src) else {
        return false;
    };
    let Some(aw_b) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, true) else {
        return false;
    };
    let aw_a = read_reg_abs_exec(&core.regs, dst_reg, width, true, Ghost(nodes@.len() as int));
    let mut pub_ok = false;
    let mut lo_ok = false;
    let mut ovf_ok = false;
    let mut lo_aw = word_secret_abs();
    let mut sf_out = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    if let (Some(ha), Some(hb)) = (hint.op1_pub, hint.op2_pub) {
        if check_word_pub_masked(nodes, num_vars, steps, aw_a, width, ha)
            && check_word_pub_masked(nodes, num_vars, steps, aw_b, width, hb)
        {
            pub_ok = true;
            if let Some(rn) = hint.res_node {
                if (rn as usize) < nodes.len()
                    && sym_node_eq(nodes[rn as usize], SymNode::MulLo { signed: true, w: width, a: ha.node, b: hb.node })
                {
                    lo_ok = true;
                    lo_aw = word_from_node_abs(rn, nodes.len());
                }
            }
            let mut f_ovf = AbsFlag::Secret;
            if let Some(fov) = hint.flag_nodes[0] {
                if (fov as usize) < nodes.len()
                    && sym_node_eq(nodes[fov as usize], SymNode::MulOvf { signed: true, w: width, a: ha.node, b: hb.node })
                {
                    ovf_ok = true;
                    f_ovf = AbsFlag::Sym(fov);
                }
            }
            sf_out = SymFlags {
                cf: f_ovf, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: f_ovf,
                df: core.flags.df,
                if_flag: core.flags.if_flag,
            };
        }
    }
    write_reg_abs_exec(&mut core.regs, dst_reg, width, true, lo_aw, Ghost(nodes@.len() as int));
    core.flags = sf_out;
    core.rip = fallthrough;
    proof {
        reveal(spec_step_mul_div_ct);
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
                spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                    && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                    && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, src, width, fallthrough);
            let sw_ex_b = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
            let sw_ex_a = spec_read_reg_rel(rel_pre.regs, dst_reg, width, true);
            if pub_ok {
                let ha = hint.op1_pub.unwrap();
                let hb = hint.op2_pub.unwrap();
                let _ = spec_instantiate_word(nodes@, aw_a, env);
                lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_b, env), sw_ex_b, width);
                let va = spec_word_to_public(sw_ex_a, width).unwrap();
                let vb = spec_word_to_public(sw_ex_b, width).unwrap();
                let na = spec_eval_node(nodes@, ha.node as nat, env);
                let nb = spec_eval_node(nodes@, hb.node as nat, env);
                lemma_isa_width_mask_invariance(width, va, na, vb, nb);
                assert(spec_compute_mul128(true, width, va, vb) == spec_compute_mul128(true, width, na, nb));
                let (lo_v, _, _) = spec_compute_mul128(true, width, va, vb);
                if lo_ok {
                    lemma_eval_mul_lo_node(nodes@, num_vars as int, hint.res_node.unwrap() as nat, true, width, ha.node, hb.node, env);
                    reveal(spec_eval_mul_lo);
                }
                if ovf_ok {
                    lemma_eval_mul_ovf_node(nodes@, num_vars as int, hint.flag_nodes[0].unwrap() as nat, true, width, ha.node, hb.node, env);
                }
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, dst_reg, width, true,
                    spec_instantiate_word(nodes@, lo_aw, env), spec_word_from_public(lo_v),
                );
            } else {
                let ex_lo = match (spec_word_to_public(sw_ex_a, width), spec_word_to_public(sw_ex_b, width)) {
                    (Some(va), Some(vb)) => spec_word_from_public(spec_compute_mul128(true, width, va, vb).0),
                    _ => spec_word_secret(),
                };
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, dst_reg, width, true,
                    spec_instantiate_word(nodes@, lo_aw, env), ex_lo,
                );
            }
        };
    }
    true
}

#[verifier::rlimit(45)]
fn step_sym_mul_three(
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
        matches!(inst, X86Inst::Mul { form: MulForm::ThreeOp { .. }, .. }),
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
                    spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                        && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                        && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                }))
        ),
{
    let X86Inst::Mul { signed, width, form: MulForm::ThreeOp { dst_reg, src, imm } } = inst else { return false; };
    if dst_reg >= 16 || matches!(width, Width::W8) || !signed {
        return false;
    }
    let fallthrough = core.rip.wrapping_add(inst_len);
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, src, width, fallthrough, hint.mem_src) else {
        return false;
    };
    let Some(aw_a) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, true) else {
        return false;
    };
    let mut pub_ok = false;
    let mut lo_ok = false;
    let mut ovf_ok = false;
    let mut lo_aw = word_secret_abs();
    let mut sf_out = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    if let (Some(ha), Some(hb)) = (hint.op1_pub, hint.op2_pub) {
        if check_word_pub_masked(nodes, num_vars, steps, aw_a, width, ha)
            && (hb.node as usize) < nodes.len()
            && sym_node_eq(nodes[hb.node as usize], SymNode::Const(imm))
        {
            pub_ok = true;
            if let Some(rn) = hint.res_node {
                if (rn as usize) < nodes.len()
                    && sym_node_eq(nodes[rn as usize], SymNode::MulLo { signed: true, w: width, a: ha.node, b: hb.node })
                {
                    lo_ok = true;
                    lo_aw = word_from_node_abs(rn, nodes.len());
                }
            }
            let mut f_ovf = AbsFlag::Secret;
            if let Some(fov) = hint.flag_nodes[0] {
                if (fov as usize) < nodes.len()
                    && sym_node_eq(nodes[fov as usize], SymNode::MulOvf { signed: true, w: width, a: ha.node, b: hb.node })
                {
                    ovf_ok = true;
                    f_ovf = AbsFlag::Sym(fov);
                }
            }
            sf_out = SymFlags {
                cf: f_ovf, pf: AbsFlag::Secret, af: AbsFlag::Secret,
                zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: f_ovf,
                df: core.flags.df,
                if_flag: core.flags.if_flag,
            };
        }
    }
    write_reg_abs_exec(&mut core.regs, dst_reg, width, true, lo_aw, Ghost(nodes@.len() as int));
    core.flags = sf_out;
    core.rip = fallthrough;
    proof {
        reveal(spec_step_mul_div_ct);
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
                spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                    && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                    && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, src, width, fallthrough);
            let sw_ex_a = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
            if pub_ok {
                let ha = hint.op1_pub.unwrap();
                let hb = hint.op2_pub.unwrap();
                lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_a, env), sw_ex_a, width);
                let va = spec_word_to_public(sw_ex_a, width).unwrap();
                let na = spec_eval_node(nodes@, ha.node as nat, env);
                lemma_eval_const_node(nodes@, hb.node as nat, imm, env);
                lemma_isa_width_mask_invariance(width, va, na, imm, imm);
                assert(spec_compute_mul128(true, width, va, imm) == spec_compute_mul128(true, width, na, imm));
                let (lo_v, _, _) = spec_compute_mul128(true, width, va, imm);
                if lo_ok {
                    lemma_eval_mul_lo_node(nodes@, num_vars as int, hint.res_node.unwrap() as nat, true, width, ha.node, hb.node, env);
                    reveal(spec_eval_mul_lo);
                }
                if ovf_ok {
                    lemma_eval_mul_ovf_node(nodes@, num_vars as int, hint.flag_nodes[0].unwrap() as nat, true, width, ha.node, hb.node, env);
                }
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, dst_reg, width, true,
                    spec_instantiate_word(nodes@, lo_aw, env), spec_word_from_public(lo_v),
                );
            } else {
                let ex_lo = match spec_word_to_public(sw_ex_a, width) {
                    Some(va) => spec_word_from_public(spec_compute_mul128(true, width, va, imm).0),
                    None => spec_word_secret(),
                };
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, dst_reg, width, true,
                    spec_instantiate_word(nodes@, lo_aw, env), ex_lo,
                );
            }
        };
    }
    true
}

fn step_sym_mul_two_three(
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
        matches!(inst, X86Inst::Mul { form: MulForm::TwoOp { .. } | MulForm::ThreeOp { .. }, .. }),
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
                    spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                        && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                        && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                }))
        ),
{
    match inst {
        X86Inst::Mul { form: MulForm::TwoOp { .. }, .. } =>
            step_sym_mul_two(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Mul { form: MulForm::ThreeOp { .. }, .. } =>
            step_sym_mul_three(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        _ => false,
    }
}

#[verifier::rlimit(45)]
fn step_sym_div(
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
        matches!(inst, X86Inst::Div { .. }),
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
                    spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                        && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                        && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
                }))
        ),
{
    let X86Inst::Div { signed, width, src } = inst else { return false; };
    let fallthrough = core.rip.wrapping_add(inst_len);
    let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, src, width, fallthrough, hint.mem_src) else {
        return false;
    };
    let Some(aw_div) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, true) else {
        return false;
    };
    let (Some(h_lo), Some(h_hi), Some(h_div), Some(div_step)) =
        (hint.op1_pub, hint.op2_pub, hint.op3_pub, hint.aux_step)
    else {
        return false;
    };
    if (div_step as usize) >= steps.len() {
        return false;
    }
    if !constraint_eq_exec(
        steps[div_step as usize].out,
        Constraint::DivValid { signed, w: width, lo: h_lo.node, hi: h_hi.node, div: h_div.node },
    ) {
        return false;
    }
    if !check_word_pub_masked(nodes, num_vars, steps, aw_div, width, h_div) {
        return false;
    }
    let aw_lo_w8 = read_reg_abs_exec(&core.regs, 0, Width::W16, true, Ghost(nodes@.len() as int));
    let aw_lo_wn = read_reg_abs_exec(&core.regs, 0, width, true, Ghost(nodes@.len() as int));
    let aw_hi_wn = read_reg_abs_exec(&core.regs, 2, width, true, Ghost(nodes@.len() as int));
    if matches!(width, Width::W8) {
        if !check_word_pub_masked(nodes, num_vars, steps, aw_lo_w8, Width::W16, h_lo) {
            return false;
        }
        if (h_hi.node as usize) >= nodes.len() || !sym_node_eq(nodes[h_hi.node as usize], SymNode::Const(0)) {
            return false;
        }
    } else {
        if !check_word_pub_masked(nodes, num_vars, steps, aw_lo_wn, width, h_lo)
            || !check_word_pub_masked(nodes, num_vars, steps, aw_hi_wn, width, h_hi)
        {
            return false;
        }
    }

    let mut q_ok = false;
    let mut r_ok = false;
    if let Some(qn) = hint.res_node {
        if (qn as usize) < nodes.len()
            && sym_node_eq(nodes[qn as usize], SymNode::DivQuot { signed, w: width, lo: h_lo.node, hi: h_hi.node, div: h_div.node })
        {
            q_ok = true;
        }
    }
    if let Some(rn) = hint.res_hi_node {
        if (rn as usize) < nodes.len()
            && sym_node_eq(nodes[rn as usize], SymNode::DivRem { signed, w: width, lo: h_lo.node, hi: h_hi.node, div: h_div.node })
        {
            r_ok = true;
        }
    }

    let sf_out = SymFlags {
        cf: AbsFlag::Secret, pf: AbsFlag::Secret, af: AbsFlag::Secret,
        zf: AbsFlag::Secret, sf: AbsFlag::Secret, of: AbsFlag::Secret,
        df: core.flags.df,
        if_flag: core.flags.if_flag,
    };
    let mut q_aw = word_secret_abs();
    let mut r_aw = word_secret_abs();
    let mut ax_w8_aw = word_secret_abs();
    if matches!(width, Width::W8) {
        let qb = if q_ok { AbsByte::PubExpr { node: hint.res_node.unwrap(), byte_idx: 0 } } else { AbsByte::Secret };
        let rb = if r_ok { AbsByte::PubExpr { node: hint.res_hi_node.unwrap(), byte_idx: 0 } } else { AbsByte::Secret };
        ax_w8_aw = AbsWord {
            bytes: [
                qb, rb,
                AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0),
            ],
        };
        write_reg_abs_exec(&mut core.regs, 0, Width::W16, true, ax_w8_aw, Ghost(nodes@.len() as int));
    } else {
        if q_ok { q_aw = word_from_node_abs(hint.res_node.unwrap(), nodes.len()); }
        if r_ok { r_aw = word_from_node_abs(hint.res_hi_node.unwrap(), nodes.len()); }
        write_reg_abs_exec(&mut core.regs, 0, width, true, q_aw, Ghost(nodes@.len() as int));
        write_reg_abs_exec(&mut core.regs, 2, width, true, r_aw, Ghost(nodes@.len() as int));
    }
    core.flags = sf_out;
    core.rip = fallthrough;

    proof {
        reveal(spec_step_mul_div_ct);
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
                spec_step_mul_div_ct(inst, inst_len, rel_pre).is_some()
                    && rel_subsumes(rel_post, spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap())
                    && spec_step_mul_div_ct(inst, inst_len, rel_pre).unwrap().mem == rel_pre.mem
            })
        by {
            let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
            let _ = spec_resolve_rm_ct(rel_pre, src, width, fallthrough);
            let sw_ex_div = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
            lemma_subsumes_word_to_public(spec_instantiate_word(nodes@, aw_div, env), sw_ex_div, width);
            let div_v = spec_word_to_public(sw_ex_div, width).unwrap();
            let nlo = spec_eval_node(nodes@, h_lo.node as nat, env);
            let nhi = spec_eval_node(nodes@, h_hi.node as nat, env);
            let ndiv = spec_eval_node(nodes@, h_div.node as nat, env);
            assert(spec_eval_constraint(nodes@, steps@[div_step as int].out, env));
            if width == Width::W8 {
                let _ = spec_instantiate_word(nodes@, aw_lo_w8, env);
                lemma_eval_const_node(nodes@, h_hi.node as nat, 0u64, env);
                let lo = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 0u8, Width::W16, true), Width::W16).unwrap();
                lemma_div_width_mask_invariance(signed, width, lo, nlo, 0u64, nhi, div_v, ndiv);
                assert(spec_compute_div(signed, width, lo, 0u64, div_v) == spec_compute_div(signed, width, nlo, nhi, ndiv));
                let (q, r) = spec_compute_div(signed, width, lo, 0u64, div_v).unwrap();
                let qr = (q & 0xffu64) | ((r & 0xffu64) << 8u64);
                assert(((qr & 0xffu64) as u8) == ((q & 0xffu64) as u8)
                    && (((qr >> 8u64) & 0xffu64) as u8) == ((r & 0xffu64) as u8)) by (bit_vector)
                    requires qr == ((q & 0xffu64) | ((r & 0xffu64) << 8u64));
                if q_ok {
                    lemma_eval_div_quot_node(nodes@, num_vars as int, hint.res_node.unwrap() as nat, signed, width, h_lo.node, h_hi.node, h_div.node, env);
                }
                if r_ok {
                    lemma_eval_div_rem_node(nodes@, num_vars as int, hint.res_hi_node.unwrap() as nat, signed, width, h_lo.node, h_hi.node, h_div.node, env);
                }
                assert forall|k: int| 0 <= k < 2 implies
                    #[trigger] sec_byte_subsumes(spec_instantiate_word(nodes@, ax_w8_aw, env).bytes[k], spec_word_from_public(qr).bytes[k])
                by {
                    if k == 0 {
                        assert(spec_word_from_public(qr).bytes[0] == SecByte::Public(spec_extract_byte(q, 0)));
                    } else {
                        assert(spec_word_from_public(qr).bytes[1] == SecByte::Public(spec_extract_byte(r, 0)));
                    }
                };
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, 0u8, Width::W16, true,
                    spec_instantiate_word(nodes@, ax_w8_aw, env), spec_word_from_public(qr),
                );
            } else {
                let _ = spec_instantiate_word(nodes@, aw_lo_wn, env);
                let _ = spec_instantiate_word(nodes@, aw_hi_wn, env);
                let lo = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 0u8, width, true), width).unwrap();
                let hi = spec_word_to_public(spec_read_reg_rel(rel_pre.regs, 2u8, width, true), width).unwrap();
                lemma_div_width_mask_invariance(signed, width, lo, nlo, hi, nhi, div_v, ndiv);
                let (q, r) = spec_compute_div(signed, width, lo, hi, div_v).unwrap();
                if q_ok {
                    lemma_eval_div_quot_node(nodes@, num_vars as int, hint.res_node.unwrap() as nat, signed, width, h_lo.node, h_hi.node, h_div.node, env);
                }
                if r_ok {
                    lemma_eval_div_rem_node(nodes@, num_vars as int, hint.res_hi_node.unwrap() as nat, signed, width, h_lo.node, h_hi.node, h_div.node, env);
                }
                lemma_write_reg_rel_subsumes(
                    rel_pre.regs, rel_pre.regs, 0u8, width, true,
                    spec_instantiate_word(nodes@, q_aw, env), spec_word_from_public(q),
                );
                let rg1 = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, spec_instantiate_word(nodes@, q_aw, env));
                let rs1 = spec_write_reg_rel(rel_pre.regs, 0u8, width, true, spec_word_from_public(q));
                lemma_write_reg_rel_subsumes(
                    rg1, rs1, 2u8, width, true,
                    spec_instantiate_word(nodes@, r_aw, env), spec_word_from_public(r),
                );
            }
        };
    }
    true
}

pub(crate) fn step_sym_mul_div(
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
        matches!(inst, X86Inst::Mul { .. } | X86Inst::Div { .. }),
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
                        spec_step_mul_div_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let ok = match inst {
        X86Inst::Mul { form: MulForm::OneOp { .. }, .. } =>
            step_sym_mul_oneop(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Mul { form: MulForm::TwoOp { .. } | MulForm::ThreeOp { .. }, .. } =>
            step_sym_mul_two_three(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        X86Inst::Div { .. } =>
            step_sym_div(nodes, num_vars, regions, steps, rdata_base, rdata, core, overrides, ov_len, bctx, cur_var, bound_load, inst, inst_len, hint),
        _ => false,
    };
    if ok {
        proof {
            reveal(spec_step_obs_raw_ct);
            reveal(spec_step_mul_div_obs_ct);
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
                        spec_step_mul_div_ct(inst, inst_len, rel_pre),
                    )
                })
            by {
                let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                lemma_lift_non_mem_write_step(
                    nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                    inst, inst_len, env, spec_step_mul_div_ct(inst, inst_len, rel_pre),
                );
            };
        }
    }
    ok
}

#[verifier::rlimit(40)]
pub(crate) fn step_sym_misc_cond(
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
        matches!(inst, X86Inst::Bswap { .. } | X86Inst::Setcc { .. } | X86Inst::Cmovcc { .. }),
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
                        spec_step_misc_cond_ct(inst, inst_len, rel_pre),
                    )
                }))
        ),
{
    let fallthrough = core.rip.wrapping_add(inst_len);
    match inst {
        X86Inst::Bswap { width, reg } => {
            if reg >= 16 || (!matches!(width, Width::W32) && !matches!(width, Width::W64)) {
                return false;
            }
            let aw = read_reg_abs_exec(&core.regs, reg, width, true, Ghost(nodes@.len() as int));
            let out_aw = bswap_abs(width, aw, Ghost(nodes@.len() as int));
            write_reg_abs_exec(&mut core.regs, reg, width, true, out_aw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_misc_cond_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_misc_cond_obs_ct);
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
                            spec_step_misc_cond_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let _ = spec_instantiate_word(nodes@, aw, env);
                    let _ = spec_instantiate_word(nodes@, out_aw, env);
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                        inst, inst_len, env, spec_step_misc_cond_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        X86Inst::Setcc { cc, has_rex, dst } => {
            let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, dst, Width::W8, fallthrough, hint.mem_dst) else {
                return false;
            };
            let sf = core.flags;
            let cp_opt = eval_sym_cond_pub(nodes, num_vars, steps, sf, cc, hint.aux_node, hint.aux_step);
            let mut setcc_sym_ok = false;
            let b0 = match cp_opt {
                Some(AbsFlagPub::Const(cb)) => AbsByte::Const(if cb { 1 } else { 0 }),
                Some(cp) => {
                    if let Some(rn) = hint.res_node {
                        if (rn as usize) < nodes.len()
                            && sym_node_eq(nodes[rn as usize], SymNode::SetccVal { cond: cp })
                        {
                            setcc_sym_ok = true;
                            AbsByte::PubExpr { node: rn, byte_idx: 0 }
                        } else {
                            AbsByte::Secret
                        }
                    } else {
                        AbsByte::Secret
                    }
                }
                None => AbsByte::Secret,
            };
            let aw = AbsWord {
                bytes: [
                    b0,
                    AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0),
                    AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0), AbsByte::Const(0),
                ],
            };
            if !write_loc_sym(nodes, num_vars, regions, bctx.region_invs, steps, rdata_base, rdata, core, overrides, ov_len, loc, Width::W8, has_rex, aw, sf, fallthrough) {
                return false;
            }
            proof {
                reveal(spec_step_misc_cond_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_misc_cond_obs_ct);
                assert(spec_extract_byte(1u64, 0) == 1u8 && spec_extract_byte(0u64, 0) == 0u8) by (bit_vector);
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
                            spec_step_misc_cond_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, old_ovs, env);
                    let _ = spec_resolve_rm_ct(rel_pre, dst, Width::W8, fallthrough);
                    let _ = spec_eval_cond_ct(spec_instantiate_flags(nodes@, sf, env), cc);
                    if setcc_sym_ok {
                        lemma_eval_setcc_val_node(nodes@, num_vars as int, hint.res_node.unwrap() as nat, cp_opt.unwrap(), env);
                    }
                    let ex_b0 = match spec_eval_cond_ct(rel_pre.flags, cc) {
                        SecBit::Public(b) => SecByte::Public(if b { 1u8 } else { 0u8 }),
                        SecBit::Secret => SecByte::Secret,
                    };
                    let sw_ex = SecWord {
                        bytes: [
                            ex_b0, SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
                            SecByte::Public(0), SecByte::Public(0), SecByte::Public(0), SecByte::Public(0),
                        ],
                    };
                    assert(sec_byte_subsumes(spec_instantiate_word(nodes@, aw, env).bytes[0], sw_ex.bytes[0]));
                    assert(sec_word_subsumes(spec_instantiate_word(nodes@, aw, env), sw_ex, Width::W8));
                    assert(rel_flags_subsumes(spec_instantiate_flags(nodes@, sf, env), rel_pre.flags));
                };
            }
            true
        }
        X86Inst::Cmovcc { cc, width, dst_reg, src } => {
            if dst_reg >= 16 || matches!(width, Width::W8) {
                return false;
            }
            let Some(loc) = resolve_rm_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, src, width, fallthrough, hint.mem_src) else {
                return false;
            };
            let Some(aw_s) = read_loc_sym(nodes, num_vars, regions, steps, rdata_base, rdata, &core.regs, overrides, *ov_len, bctx, cur_var, bound_load, loc, width, true) else {
                return false;
            };
            let aw_d = read_reg_abs_exec(&core.regs, dst_reg, width, true, Ghost(nodes@.len() as int));
            let sf = core.flags;
            let cp_opt = eval_sym_cond_pub(nodes, num_vars, steps, sf, cc, hint.aux_node, hint.aux_step);
            let mut ite_ok = false;
            let out_aw = match cp_opt {
                Some(AbsFlagPub::Const(true)) => aw_s,
                Some(AbsFlagPub::Const(false)) => aw_d,
                Some(cp) => {
                    if let (Some(hd), Some(hs), Some(rn)) = (hint.op1_pub, hint.op2_pub, hint.res_node) {
                        if check_word_pub_masked(nodes, num_vars, steps, aw_d, width, hd)
                            && check_word_pub_masked(nodes, num_vars, steps, aw_s, width, hs)
                            && (rn as usize) < nodes.len()
                            && sym_node_eq(nodes[rn as usize], SymNode::Ite { cond: cp, t_val: hs.node, f_val: hd.node })
                        {
                            ite_ok = true;
                            word_from_node_abs(rn, nodes.len())
                        } else {
                            cmov_merge_abs_word(aw_d, aw_s, Ghost(nodes@.len() as int))
                        }
                    } else {
                        cmov_merge_abs_word(aw_d, aw_s, Ghost(nodes@.len() as int))
                    }
                }
                None => cmov_merge_abs_word(aw_d, aw_s, Ghost(nodes@.len() as int)),
            };
            write_reg_abs_exec(&mut core.regs, dst_reg, width, true, out_aw, Ghost(nodes@.len() as int));
            core.rip = fallthrough;
            proof {
                reveal(spec_step_misc_cond_ct);
                reveal(spec_step_obs_raw_ct);
                reveal(spec_step_misc_cond_obs_ct);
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
                            spec_step_misc_cond_ct(inst, inst_len, rel_pre),
                        )
                    })
                by {
                    let rel_pre = spec_instantiate_rel(nodes@, regions@, old(core).regs@, old(core).flags, old(core).rip, ovs, env);
                    let _ = spec_resolve_rm_ct(rel_pre, src, width, fallthrough);
                    let sw_ex_s = spec_read_loc_ct(rel_pre, spec_eval_sym_loc(nodes@, loc, env), width, true).unwrap();
                    let sw_ex_d = spec_read_reg_rel(rel_pre.regs, dst_reg, width, true);
                    let gd = spec_instantiate_word(nodes@, aw_d, env);
                    let gs = spec_instantiate_word(nodes@, aw_s, env);
                    let _ = spec_eval_cond_ct(spec_instantiate_flags(nodes@, sf, env), cc);
                    let ex_out = match spec_eval_cond_ct(rel_pre.flags, cc) {
                        SecBit::Public(true) => sw_ex_s,
                        SecBit::Public(false) => sw_ex_d,
                        SecBit::Secret => spec_cmov_merge_word(sw_ex_d, sw_ex_s),
                    };
                    match cp_opt {
                        Some(AbsFlagPub::Const(true)) => {
                            assert(sec_word_subsumes(gs, sw_ex_s, width));
                        }
                        Some(AbsFlagPub::Const(false)) => {
                            assert(sec_word_subsumes(gd, sw_ex_d, width));
                        }
                        _ => {
                            if ite_ok {
                                let hd = hint.op1_pub.unwrap();
                                let hs = hint.op2_pub.unwrap();
                                let rn = hint.res_node.unwrap();
                                let cp = cp_opt.unwrap();
                                lemma_subsumes_word_to_public(gs, sw_ex_s, width);
                                let vd = spec_word_to_public(sw_ex_d, width).unwrap();
                                let vs = spec_word_to_public(sw_ex_s, width).unwrap();
                                lemma_eval_ite_node(nodes@, num_vars as int, rn as nat, cp, hs.node, hd.node, env);
                                if spec_eval_abs_flag_pub(nodes@, cp, env) {
                                    lemma_public_masked_eq_word_subsumes(sw_ex_s, vs, spec_eval_node(nodes@, rn as nat, env), width);
                                } else {
                                    lemma_public_masked_eq_word_subsumes(sw_ex_d, vd, spec_eval_node(nodes@, rn as nat, env), width);
                                }
                            } else {
                                lemma_and_or_cmov_word_monotone(gd, sw_ex_d, gs, sw_ex_s, width);
                                match spec_eval_cond_ct(rel_pre.flags, cc) {
                                    SecBit::Public(true) => {
                                        lemma_sec_word_subsumes_trans(spec_instantiate_word(nodes@, out_aw, env), gs, sw_ex_s, width);
                                    }
                                    SecBit::Public(false) => {
                                        lemma_sec_word_subsumes_trans(spec_instantiate_word(nodes@, out_aw, env), gd, sw_ex_d, width);
                                    }
                                    SecBit::Secret => {
                                        lemma_sec_word_subsumes_trans(
                                            spec_instantiate_word(nodes@, out_aw, env),
                                            spec_cmov_merge_word(gd, gs),
                                            spec_cmov_merge_word(sw_ex_d, sw_ex_s),
                                            width,
                                        );
                                    }
                                }
                            }
                        }
                    }
                    lemma_write_reg_rel_subsumes(
                        rel_pre.regs, rel_pre.regs, dst_reg, width, true,
                        spec_instantiate_word(nodes@, out_aw, env), ex_out,
                    );
                    lemma_lift_non_mem_write_step(
                        nodes@, regions@, bctx.region_invs@, *old(core), *final(core), ovs,
                        inst, inst_len, env, spec_step_misc_cond_ct(inst, inst_len, rel_pre),
                    );
                };
            }
            true
        }
        _ => false,
    }
}

} // verus!
