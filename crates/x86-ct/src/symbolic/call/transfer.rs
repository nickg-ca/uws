//! Interprocedural `Call` exit register/flag/memory transfer and entry-preservation lemmas.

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

pub open spec fn spec_mapped_exit_reg_byte(
    cal_b: AbsByte,
    post_push_regs: Seq<AbsByte>,
    full_cal_nm: Seq<u16>,
    res_b: AbsByte,
) -> bool {
    match cal_b {
        AbsByte::Secret => res_b == AbsByte::Secret,
        AbsByte::Const(c) => res_b == AbsByte::Const(c),
        AbsByte::Param(slot) => slot < 128 && res_b == post_push_regs[slot as int],
        AbsByte::CallerXmm(_) => false,
        AbsByte::PubExpr { node: cn, byte_idx } =>
            res_b == (AbsByte::PubExpr { node: full_cal_nm[cn as int], byte_idx }),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) fn map_callee_exit_regs_exec(
    caller_nodes: &[SymNode],
    caller_num_vars: u16,
    callee: &FuncCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    full_cal_vs: &[u16],
    full_cal_nm: &[u16],
    post_push_core: &SymCoreState,
) -> (res: Option<[AbsByte; 128]>)
    requires
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_nodes_wf(caller_nodes@, caller_num_vars as int),
        spec_abs_regs_wf(post_push_core.regs@, caller_nodes@.len() as int),
        callee.func_nodes@.len() <= full_cal_nm@.len(),
        (callee.num_exit_vars as nat) <= full_cal_vs@.len(),
        forall|j: int| 0 <= j < callee.func_nodes@.len() ==>
            (#[trigger] full_cal_nm@[j] as nat) < caller_nodes@.len(),
    ensures
        match res {
            None => true,
            Some(res_regs) => (
                spec_abs_regs_wf(res_regs@, caller_nodes@.len() as int)
                && (forall|k: int| 0 <= k < 128 ==> #[trigger] spec_mapped_exit_reg_byte(
                    callee.exit_core.regs@[k],
                    post_push_core.regs@,
                    full_cal_nm@,
                    res_regs@[k],
                ))
            ),
        },
{
    let _ = caller_num_vars;
    let _ = full_cal_vs;
    let ghost nn = caller_nodes@.len() as int;
    let fn_len = callee.func_nodes.len();
    let mut res_regs = [AbsByte::Secret; 128];
    let mut ri: usize = 0;
    while ri < 128
        invariant
            0 <= ri <= 128,
            nn == caller_nodes@.len() as int,
            fn_len == callee.func_nodes@.len(),
            fn_len <= full_cal_nm@.len(),
            spec_abs_regs_wf(callee.exit_core.regs@, fn_len as int),
            spec_abs_regs_wf(post_push_core.regs@, nn),
            forall|j: int| 0 <= j < fn_len ==> (#[trigger] full_cal_nm@[j] as nat) < caller_nodes@.len(),
            forall|k: int| 0 <= k < ri ==> #[trigger] spec_abs_byte_wf(res_regs@[k], nn),
            forall|k: int| 0 <= k < ri ==> #[trigger] spec_mapped_exit_reg_byte(
                callee.exit_core.regs@[k],
                post_push_core.regs@,
                full_cal_nm@,
                res_regs@[k],
            ),
        decreases 128 - ri,
    {
        let cb = callee.exit_core.regs[ri];
        proof {
            assert(spec_abs_byte_wf(callee.exit_core.regs@[ri as int], fn_len as int));
        }
        let mapped_b = match cb {
            AbsByte::Secret => AbsByte::Secret,
            AbsByte::Const(c) => AbsByte::Const(c),
            AbsByte::Param(slot) => {
                if slot >= 128 {
                    return None;
                }
                proof {
                    assert(spec_abs_byte_wf(post_push_core.regs@[slot as int], nn));
                }
                post_push_core.regs[slot as usize]
            }
            AbsByte::CallerXmm(_) => return None,
            AbsByte::PubExpr { node: cn, byte_idx } => {
                let mn = full_cal_nm[cn as usize];
                proof {
                    assert((mn as nat) < caller_nodes@.len());
                }
                AbsByte::PubExpr { node: mn, byte_idx }
            }
        };
        res_regs[ri] = mapped_b;
        ri += 1;
    }
    Some(res_regs)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) fn apply_callee_mem_transfers_exec(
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
    transfers: &[CalleeMemTransfer],
    overrides: &mut [TrackedMemByte],
    ov_len: &mut usize,
) -> (ok: bool)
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
        ok ==> (
            *final(ov_len) <= final(overrides)@.len()
            && spec_overrides_wf(final(overrides)@.subrange(0, *final(ov_len) as int), caller_regions@.len() as int, caller_nodes@.len() as int)
            && spec_overrides_default_compat(caller_regions@, final(overrides)@.subrange(0, *final(ov_len) as int))
            && (forall|env_ret: PubEnv, exit_cal_env: PubEnv, qr: u8, qo: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_ret)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_ret)
                    && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                    && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                        #[trigger] exit_cal_env.vars[v] == spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_exit_vars as int), env_ret).vars[v])
                    && (#[trigger] exit_cal_env.pub_mem) == env_ret.pub_mem
                ==> ({
                    let cur_opt = #[trigger] spec_lookup_override_opt(final(overrides)@.subrange(0, *final(ov_len) as int), qr, qo);
                    cur_opt == spec_lookup_override_opt(old(overrides)@.subrange(0, *old(ov_len) as int), qr, qo)
                        || (cur_opt.is_some()
                            && exists|cr_t: int, c_off_t: int|
                                0 <= cr_t < callee.regions@.len()
                                && binds@[cr_t].caller_region_idx == qr
                                && spec_region_uses_overrides((#[trigger] callee.regions@[cr_t]).kind)
                                && ({
                                    let env_cal = spec_subst_env(caller_nodes@, full_cal_vs@.subrange(0, callee.num_func_vars as int), env_ret);
                                    let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                                    let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                                    let hb = spec_region_base(caller_nodes@, caller_regions@[qr as int], env_ret);
                                    let cal_opt = #[trigger] spec_lookup_override_opt(callee.exit_overrides@, cr_t as u8, c_off_t);
                                    0 <= c_off_t && c_off_t < (cl as int)
                                        && (hb as int) + qo == (cb as int) + c_off_t
                                        && cal_opt.is_some()
                                        && !(cal_opt.unwrap() is Param)
                                && !(cal_opt.unwrap() is CallerXmm)
                                        && spec_instantiate_byte(caller_nodes@, cur_opt.unwrap(), env_ret)
                                            == spec_instantiate_byte(callee.func_nodes@, cal_opt.unwrap(), exit_cal_env)
                                }))
                }))
        ),
{
    let ghost post_wipe_ovs = old(overrides)@.subrange(0, *old(ov_len) as int);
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

    let mut ti: usize = 0;
    while ti < transfers.len()
        invariant
            0 <= ti <= transfers@.len(),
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
            forall|env_ret: PubEnv, exit_cal_env: PubEnv, qr: u8, qo: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_ret)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_ret)
                    && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                    && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                        #[trigger] exit_cal_env.vars[v] == spec_subst_env(caller_nodes@, vs_exit, env_ret).vars[v])
                    && (#[trigger] exit_cal_env.pub_mem) == env_ret.pub_mem
                ==> ({
                    let cur_opt = #[trigger] spec_lookup_override_opt(overrides@.subrange(0, *ov_len as int), qr, qo);
                    cur_opt == spec_lookup_override_opt(post_wipe_ovs, qr, qo)
                        || (cur_opt.is_some()
                            && exists|cr_t: int, c_off_t: int|
                                0 <= cr_t < callee.regions@.len()
                                && binds@[cr_t].caller_region_idx == qr
                                && spec_region_uses_overrides((#[trigger] callee.regions@[cr_t]).kind)
                                && ({
                                    let env_cal = spec_subst_env(caller_nodes@, vs_entry, env_ret);
                                    let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                                    let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                                    let hb = spec_region_base(caller_nodes@, caller_regions@[qr as int], env_ret);
                                    let cal_opt = #[trigger] spec_lookup_override_opt(callee.exit_overrides@, cr_t as u8, c_off_t);
                                    0 <= c_off_t && c_off_t < (cl as int)
                                        && (hb as int) + qo == (cb as int) + c_off_t
                                        && cal_opt.is_some()
                                        && !(cal_opt.unwrap() is Param)
                                && !(cal_opt.unwrap() is CallerXmm)
                                        && spec_instantiate_byte(caller_nodes@, cur_opt.unwrap(), env_ret)
                                            == spec_instantiate_byte(callee.func_nodes@, cal_opt.unwrap(), exit_cal_env)
                                }))
                }),
        decreases transfers@.len() - ti,
    {
        let tr = transfers[ti];
        if (tr.callee_exit_ov_idx as usize) >= callee.exit_overrides.len() {
            return false;
        }
        let cov = callee.exit_overrides[tr.callee_exit_ov_idx as usize];
        proof {
            assert(spec_override_wf(callee.exit_overrides@[tr.callee_exit_ov_idx as int], callee.regions@.len() as int, fn_len as int));
        }
        let cr_u8 = cov.region_idx;
        let c_reg = callee.regions[cr_u8 as usize];
        if !region_uses_overrides_exec(c_reg.kind) {
            return false;
        }
        let Some(active_val) = lookup_override_opt_exec(callee.exit_overrides, callee.exit_overrides.len(), cr_u8, cov.off) else {
            return false;
        };
        if !abs_byte_eq_exec(active_val, cov.val) {
            return false;
        }
        let caller_val = match cov.val {
            AbsByte::Secret => AbsByte::Secret,
            AbsByte::Const(v) => AbsByte::Const(v),
            AbsByte::Param(_) | AbsByte::CallerXmm(_) => return false,
            AbsByte::PubExpr { node: cn, byte_idx } => {
                let mn = full_cal_nm[cn as usize];
                proof {
                    assert(nm_exit[cn as int] == mn);
                    assert((mn as nat) < caller_nodes@.len());
                }
                AbsByte::PubExpr { node: mn, byte_idx }
            }
        };
        let bind = binds[cr_u8 as usize];
        let hr = bind.caller_region_idx;
        let h_reg = caller_regions[hr as usize];
        if !region_uses_overrides_exec(h_reg.kind) || h_reg.is_dma {
            return false;
        }
        let Some(base_off) = bind.const_sub_off else { return false; };
        let tot_u64 = (base_off as u64) + (cov.off as u64);
        if tot_u64 > (u32::MAX as u64) {
            return false;
        }
        let target_off = tot_u64 as u32;
        if check_region_default_is_pub(h_reg.default_class, target_off) && !check_abs_byte_is_pub(caller_val) {
            return false;
        }

        proof {
            assert(spec_region_wf(callee.regions@[cr_u8 as int], fn_len as int));
            assert(nm_exit[c_reg.len_node as int] == full_cal_nm@[c_reg.len_node as int]);
            assert((full_cal_nm@[c_reg.len_node as int] as nat) < caller_nodes@.len());
        }
        let cl_m = full_cal_nm[c_reg.len_node as usize];
        let end_need = (cov.off as u64) + 1u64;
        let in_cl = if let SymNode::Const(const_cl) = caller_nodes[cl_m as usize] {
            (cov.off as u64) < const_cl
        } else if let Some(bs) = tr.bound_step {
            if (bs as usize) < caller_steps.len() {
                match caller_steps[bs as usize].out {
                    Constraint::Ult { a, b } =>
                        b == cl_m && (a as usize) < caller_nodes.len() && sym_node_eq(caller_nodes[a as usize], SymNode::Const(cov.off as u64)),
                    Constraint::Ule { a, b } =>
                        b == cl_m && (a as usize) < caller_nodes.len() && sym_node_eq(caller_nodes[a as usize], SymNode::Const(end_need)),
                    _ => false,
                }
            } else {
                false
            }
        } else {
            false
        };
        if !in_cl {
            return false;
        }

        let ghost pre_set = overrides@.subrange(0, *ov_len as int);
        if !set_override_byte_exec(overrides, ov_len, hr, target_off, caller_val, Ghost(caller_regions@), Ghost(nn)) {
            return false;
        }
        proof {
            assert(callee.exit_overrides@.subrange(0, callee.exit_overrides@.len() as int) =~= callee.exit_overrides@);
            assert forall|env_ret: PubEnv, exit_cal_env: PubEnv, qr: u8, qo: int|
                spec_steps_hold_prefix(caller_nodes@, caller_steps@, caller_steps@.len() as int, env_ret)
                    && #[trigger] spec_regions_env_valid(caller_nodes@, caller_regions@, rdata_base, rdata@, env_ret)
                    && exit_cal_env.vars.len() >= (callee.num_exit_vars as nat)
                    && (forall|v: int| 0 <= v < (callee.num_exit_vars as int) ==>
                        #[trigger] exit_cal_env.vars[v] == spec_subst_env(caller_nodes@, vs_exit, env_ret).vars[v])
                    && (#[trigger] exit_cal_env.pub_mem) == env_ret.pub_mem
                implies ({
                    let cur_opt = #[trigger] spec_lookup_override_opt(overrides@.subrange(0, *ov_len as int), qr, qo);
                    cur_opt == spec_lookup_override_opt(post_wipe_ovs, qr, qo)
                        || (cur_opt.is_some()
                            && exists|cr_t: int, c_off_t: int|
                                0 <= cr_t < callee.regions@.len()
                                && binds@[cr_t].caller_region_idx == qr
                                && spec_region_uses_overrides((#[trigger] callee.regions@[cr_t]).kind)
                                && ({
                                    let env_cal = spec_subst_env(caller_nodes@, vs_entry, env_ret);
                                    let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                                    let cl = spec_region_len(callee.func_nodes@, callee.regions@[cr_t], env_cal);
                                    let hb = spec_region_base(caller_nodes@, caller_regions@[qr as int], env_ret);
                                    let cal_opt = #[trigger] spec_lookup_override_opt(callee.exit_overrides@, cr_t as u8, c_off_t);
                                    0 <= c_off_t && c_off_t < (cl as int)
                                        && (hb as int) + qo == (cb as int) + c_off_t
                                        && cal_opt.is_some()
                                        && !(cal_opt.unwrap() is Param)
                                && !(cal_opt.unwrap() is CallerXmm)
                                        && spec_instantiate_byte(caller_nodes@, cur_opt.unwrap(), env_ret)
                                            == spec_instantiate_byte(callee.func_nodes@, cal_opt.unwrap(), exit_cal_env)
                                }))
                })
            by {
                if qr == hr && qo == (target_off as int) {
                    let env_cal = spec_subst_env(caller_nodes@, vs_entry, env_ret);
                    let env_cal_exit_sub = spec_subst_env(caller_nodes@, vs_exit, env_ret);
                    let csub = callee.func_nodes@.subrange(0, callee.entry_func_node_len as int);
                    assert(spec_region_wf(c_reg, csub.len() as int));
                    assert(spec_callee_bind_geom_ok(caller_nodes@, caller_regions@, callee.func_nodes@, vs_entry, callee.regions@[cr_u8 as int], bind, env_ret));
                    lemma_node_embedding_sound(
                        callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat,
                        caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env_ret, c_reg.len_node as nat,
                    );
                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal);
                    lemma_eval_node_prefix(csub, callee.func_nodes@, c_reg.len_node as nat, env_cal_exit_sub);
                    lemma_eval_node_env_prefix(csub, callee.num_func_vars as nat, c_reg.len_node as nat, env_cal, env_cal_exit_sub);
                    let cl = spec_region_len(callee.func_nodes@, c_reg, env_cal);
                    if let SymNode::Const(const_cl) = caller_nodes@[cl_m as int] {
                        lemma_eval_const_node(caller_nodes@, cl_m as nat, const_cl, env_ret);
                    } else {
                        let bs = tr.bound_step.unwrap();
                        assert(spec_eval_constraint(caller_nodes@, caller_steps@[bs as int].out, env_ret));
                        match caller_steps@[bs as int].out {
                            Constraint::Ult { a, .. } => lemma_eval_const_node(caller_nodes@, a as nat, cov.off as u64, env_ret),
                            Constraint::Ule { a, .. } => lemma_eval_const_node(caller_nodes@, a as nat, end_need, env_ret),
                            _ => {}
                        }
                    }
                    assert((cov.off as int) < (cl as int));
                    assert(cl > 0u64);
                    if let AbsByte::PubExpr { node: cn, .. } = cov.val {
                        lemma_node_embedding_sound(
                            callee.func_nodes@, fn_len as nat, callee.num_exit_vars as nat,
                            caller_nodes@, caller_num_vars as nat, vs_exit, nm_exit, env_ret, cn as nat,
                        );
                        lemma_eval_node_env_prefix(
                            callee.func_nodes@, callee.num_exit_vars as nat, cn as nat,
                            exit_cal_env, env_cal_exit_sub,
                        );
                    }
                    let cr_t_w: int = cr_u8 as int;
                    let cb = spec_region_base(callee.func_nodes@, callee.regions@[cr_t_w], env_cal);
                    let hb = spec_region_base(caller_nodes@, caller_regions@[hr as int], env_ret);
                    assert((cb as int) == (hb as int) + (base_off as int));
                    assert((hb as int) + qo == (cb as int) + (cov.off as int));
                    assert(binds@[cr_t_w].caller_region_idx == qr);
                    assert(spec_region_uses_overrides(callee.regions@[cr_t_w].kind));
                    assert(spec_lookup_override_opt(callee.exit_overrides@, cr_t_w as u8, cov.off as int) == Some(cov.val));
                } else {
                    assert(spec_lookup_override_opt(overrides@.subrange(0, *ov_len as int), qr, qo)
                        == spec_lookup_override_opt(pre_set, qr, qo));
                }
            };
        }
        ti += 1;
    }
    true
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) proof fn lemma_callee_ret_mem_perms_eq(
    caller_nodes: Seq<SymNode>,
    caller_regions: Seq<MemRegionSpec>,
    res_core: SymCoreState,
    final_ovs: Seq<TrackedMemByte>,
    env_ret: PubEnv,
    post_push_core: SymCoreState,
    post_push_ovs: Seq<TrackedMemByte>,
    env_pp: PubEnv,
)
    requires
        forall|r: int| 0 <= r < caller_regions.len() ==> (
            spec_region_base(caller_nodes, #[trigger] caller_regions[r], env_ret)
                == spec_region_base(caller_nodes, caller_regions[r], env_pp)
            && spec_region_len(caller_nodes, caller_regions[r], env_ret)
                == spec_region_len(caller_nodes, caller_regions[r], env_pp)
        ),
    ensures
        ({
            let rel_res = spec_instantiate_rel(
                caller_nodes, caller_regions, res_core.regs@, res_core.flags, res_core.rip, final_ovs, env_ret,
            );
            let rel_pp = spec_instantiate_rel(
                caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags, post_push_core.rip, post_push_ovs, env_pp,
            );
            rel_res.mem_readable == rel_pp.mem_readable
                && rel_res.mem_writable == rel_pp.mem_writable
                && rel_res.mem_sink == rel_pp.mem_sink
                && rel_res.mem_dma == rel_pp.mem_dma
        }),
{
    let rel_res = spec_instantiate_rel(
        caller_nodes, caller_regions, res_core.regs@, res_core.flags, res_core.rip, final_ovs, env_ret,
    );
    let rel_pp = spec_instantiate_rel(
        caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags, post_push_core.rip, post_push_ovs, env_pp,
    );
    assert forall|a: u64|
        spec_region_addr_readable(caller_nodes, caller_regions, env_ret, a)
            == spec_region_addr_readable(caller_nodes, caller_regions, env_pp, a)
        && spec_region_addr_writable(caller_nodes, caller_regions, env_ret, a)
            == spec_region_addr_writable(caller_nodes, caller_regions, env_pp, a)
        && spec_region_addr_sink(caller_nodes, caller_regions, env_ret, a)
            == spec_region_addr_sink(caller_nodes, caller_regions, env_pp, a)
        && spec_region_addr_dma(caller_nodes, caller_regions, env_ret, a)
            == spec_region_addr_dma(caller_nodes, caller_regions, env_pp, a)
    by {
        if spec_region_addr_readable(caller_nodes, caller_regions, env_ret, a) {
            let r = choose|r: int| 0 <= r < caller_regions.len() && spec_region_contains(spec_region_base(caller_nodes, #[trigger] caller_regions[r], env_ret), spec_region_len(caller_nodes, caller_regions[r], env_ret), a);
            assert(spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_pp), spec_region_len(caller_nodes, caller_regions[r], env_pp), a));
        }
        if spec_region_addr_readable(caller_nodes, caller_regions, env_pp, a) {
            let r = choose|r: int| 0 <= r < caller_regions.len() && spec_region_contains(spec_region_base(caller_nodes, #[trigger] caller_regions[r], env_pp), spec_region_len(caller_nodes, caller_regions[r], env_pp), a);
            assert(spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_ret), spec_region_len(caller_nodes, caller_regions[r], env_ret), a));
        }
        if spec_region_addr_writable(caller_nodes, caller_regions, env_ret, a) {
            let r = choose|r: int| 0 <= r < caller_regions.len() && spec_region_is_writable((#[trigger] caller_regions[r]).kind) && spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_ret), spec_region_len(caller_nodes, caller_regions[r], env_ret), a);
            assert(spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_pp), spec_region_len(caller_nodes, caller_regions[r], env_pp), a));
        }
        if spec_region_addr_writable(caller_nodes, caller_regions, env_pp, a) {
            let r = choose|r: int| 0 <= r < caller_regions.len() && spec_region_is_writable((#[trigger] caller_regions[r]).kind) && spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_pp), spec_region_len(caller_nodes, caller_regions[r], env_pp), a);
            assert(spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_ret), spec_region_len(caller_nodes, caller_regions[r], env_ret), a));
        }
        if spec_region_addr_sink(caller_nodes, caller_regions, env_ret, a) {
            let r = choose|r: int| 0 <= r < caller_regions.len() && (#[trigger] caller_regions[r]).is_sink && spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_ret), spec_region_len(caller_nodes, caller_regions[r], env_ret), a);
            assert(spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_pp), spec_region_len(caller_nodes, caller_regions[r], env_pp), a));
        }
        if spec_region_addr_sink(caller_nodes, caller_regions, env_pp, a) {
            let r = choose|r: int| 0 <= r < caller_regions.len() && (#[trigger] caller_regions[r]).is_sink && spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_pp), spec_region_len(caller_nodes, caller_regions[r], env_pp), a);
            assert(spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_ret), spec_region_len(caller_nodes, caller_regions[r], env_ret), a));
        }
        if spec_region_addr_dma(caller_nodes, caller_regions, env_ret, a) {
            let r = choose|r: int| 0 <= r < caller_regions.len() && (#[trigger] caller_regions[r]).is_dma && spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_ret), spec_region_len(caller_nodes, caller_regions[r], env_ret), a);
            assert(spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_pp), spec_region_len(caller_nodes, caller_regions[r], env_pp), a));
        }
        if spec_region_addr_dma(caller_nodes, caller_regions, env_pp, a) {
            let r = choose|r: int| 0 <= r < caller_regions.len() && (#[trigger] caller_regions[r]).is_dma && spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_pp), spec_region_len(caller_nodes, caller_regions[r], env_pp), a);
            assert(spec_region_contains(spec_region_base(caller_nodes, caller_regions[r], env_ret), spec_region_len(caller_nodes, caller_regions[r], env_ret), a));
        }
    };
    assert(rel_res.mem_readable =~= rel_pp.mem_readable);
    assert(rel_res.mem_writable =~= rel_pp.mem_writable);
    assert(rel_res.mem_sink =~= rel_pp.mem_sink);
    assert(rel_res.mem_dma =~= rel_pp.mem_dma);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) proof fn lemma_callee_ret_single_addr_matches(
    caller_nodes: Seq<SymNode>,
    caller_regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    callee: FuncCert<'_>,
    vs_entry: Seq<u16>,
    binds: Seq<CalleeRegionBind>,
    post_push_core: SymCoreState,
    post_push_ovs: Seq<TrackedMemByte>,
    post_wipe_ovs: Seq<TrackedMemByte>,
    res_core: SymCoreState,
    final_ovs: Seq<TrackedMemByte>,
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
)
    requires
        spec_func_wf(callee, rdata_base, rdata),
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
            && spec_callee_bind_default_ok(
                caller_nodes, caller_regions, post_push_ovs, callee.func_nodes@, vs_entry,
                callee.regions@[cr], binds[cr], env_ret,
            )
        ),
        forall|qr: u8, qo: int| ({
            let cur_v = #[trigger] spec_lookup_override_opt(post_wipe_ovs, qr, qo);
            cur_v.is_none() || cur_v == spec_lookup_override_opt(post_push_ovs, qr, qo)
        }),
        forall|k: int, qo: int|
            0 <= k < callee.regions@.len()
                && spec_region_is_writable((#[trigger] callee.regions@[k]).kind)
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
        ({
            let rel_pp = spec_instantiate_rel(
                caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags,
                post_push_core.rip, post_push_ovs, env_pp,
            );
            let rel_res = spec_instantiate_rel(
                caller_nodes, caller_regions, res_core.regs@, res_core.flags, res_core.rip, final_ovs, env_ret,
            );
            let env_cal = spec_subst_env(caller_nodes, vs_entry, env_ret);
            let rel_cal_in = spec_func_entry_rel(callee, env_cal);
            let rel_cal_out = spec_func_exit_rel(callee, exit_cal_env);
            rel_res.mem_readable[a]
                && rel_res.mem_readable == rel_pp.mem_readable
                && rel_res.mem_dma == rel_pp.mem_dma
                && rel_matches(rel_pp, param_env1, s1_m)
                && rel_matches(rel_pp, param_env2, s2_m)
                && rel_matches(rel_cal_out, s1_m.regs, s1_cal_ret)
                && rel_matches(rel_cal_out, s2_m.regs, s2_cal_ret)
                && (!rel_cal_in.mem_writable[a] && !s1_m.mem_dma[a] ==> s1_cal_ret.mem[a] == s1_m.mem[a])
                && (!rel_cal_in.mem_writable[a] && !s2_m.mem_dma[a] ==> s2_cal_ret.mem[a] == s2_m.mem[a])
                && (!rel_cal_in.mem_writable[a] && s1_m.mem_dma[a] == s2_m.mem_dma[a] && s1_m.mem[a] == s2_m.mem[a]
                    ==> s1_cal_ret.mem[a] == s2_cal_ret.mem[a])
        }),
    ensures
        ({
            let rel_res = spec_instantiate_rel(
                caller_nodes, caller_regions, res_core.regs@, res_core.flags, res_core.rip, final_ovs, env_ret,
            );
            s1_cal_ret.mem_dma[a] == rel_res.mem_dma[a]
                && s2_cal_ret.mem_dma[a] == rel_res.mem_dma[a]
                && sec_byte_matches(rel_res.mem[a], param_env1, s1_cal_ret.mem[a])
                && sec_byte_matches(rel_res.mem[a], param_env2, s2_cal_ret.mem[a])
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
    let rel_res = spec_instantiate_rel(
        caller_nodes, caller_regions, res_core.regs@, res_core.flags, res_core.rip, final_ovs, env_ret,
    );
    lemma_all_u64_contains(a);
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
                                assert(spec_lookup_override_opt(post_wipe_ovs, binds[cw].caller_region_idx, qo).is_none());
                                assert(spec_lookup_override_opt(post_wipe_ovs, hr as u8, qo).is_none());
                                assert(false);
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
                        assert(sec_byte_matches(rel_cal_out.mem[a], s1_m.regs, s1_cal_ret.mem[a]));
                        assert(sec_byte_matches(rel_cal_out.mem[a], s2_m.regs, s2_cal_ret.mem[a]));
                    }
                }
                None => {
                    if spec_region_default_is_pub(h_reg.default_class, qo) {
                        assert(rel_res.mem[a] == SecByte::Public(s1_cal_ret.mem[a]));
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
                            assert(spec_callee_bind_default_ok(caller_nodes, caller_regions, post_push_ovs, callee.func_nodes@, vs_entry, callee.regions@[cw], binds[cw], env_ret));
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
                            assert(sec_byte_matches(rel_cal_out.mem[a], s1_m.regs, s1_cal_ret.mem[a]));
                            assert(sec_byte_matches(rel_cal_out.mem[a], s2_m.regs, s2_cal_ret.mem[a]));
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
}

pub(crate) open spec fn spec_callee_ret_map_flag(f: AbsFlag, full_cal_nm: Seq<u16>) -> AbsFlag {
    match f {
        AbsFlag::Secret => AbsFlag::Secret,
        AbsFlag::Const(b) => AbsFlag::Const(b),
        AbsFlag::Sym(cn) => AbsFlag::Sym(full_cal_nm[cn as int]),
    }
}

fn callee_ret_map_flag_exec(
    f: AbsFlag,
    full_cal_nm: &[u16],
    Ghost(fn_len): Ghost<int>,
    Ghost(caller_nodes_len): Ghost<int>,
) -> (res: AbsFlag)
    requires
        spec_abs_flag_wf(f, fn_len),
        0 <= fn_len <= full_cal_nm@.len(),
        forall|j: int| 0 <= j < fn_len ==> (#[trigger] full_cal_nm@[j] as int) < caller_nodes_len,
    ensures
        res == spec_callee_ret_map_flag(f, full_cal_nm@),
        spec_abs_flag_wf(res, caller_nodes_len),
{
    match f {
        AbsFlag::Secret => AbsFlag::Secret,
        AbsFlag::Const(b) => AbsFlag::Const(b),
        AbsFlag::Sym(cn) => {
            proof {
                assert((cn as int) < fn_len);
                assert((full_cal_nm@[cn as int] as int) < caller_nodes_len);
            }
            AbsFlag::Sym(full_cal_nm[cn as usize])
        }
    }
}

pub(crate) fn callee_ret_map_flags_exec(
    ef: SymFlags,
    full_cal_nm: &[u16],
    Ghost(fn_len): Ghost<int>,
    Ghost(caller_nodes_len): Ghost<int>,
) -> (res: SymFlags)
    requires
        spec_sym_flags_wf(ef, fn_len),
        0 <= fn_len <= full_cal_nm@.len(),
        forall|j: int| 0 <= j < fn_len ==> (#[trigger] full_cal_nm@[j] as int) < caller_nodes_len,
    ensures
        spec_sym_flags_wf(res, caller_nodes_len),
        res.cf == spec_callee_ret_map_flag(ef.cf, full_cal_nm@),
        res.pf == spec_callee_ret_map_flag(ef.pf, full_cal_nm@),
        res.af == spec_callee_ret_map_flag(ef.af, full_cal_nm@),
        res.zf == spec_callee_ret_map_flag(ef.zf, full_cal_nm@),
        res.sf == spec_callee_ret_map_flag(ef.sf, full_cal_nm@),
        res.of == spec_callee_ret_map_flag(ef.of, full_cal_nm@),
        res.df == spec_callee_ret_map_flag(ef.df, full_cal_nm@),
        res.if_flag == spec_callee_ret_map_flag(ef.if_flag, full_cal_nm@),
{
    SymFlags {
        cf: callee_ret_map_flag_exec(ef.cf, full_cal_nm, Ghost(fn_len), Ghost(caller_nodes_len)),
        pf: callee_ret_map_flag_exec(ef.pf, full_cal_nm, Ghost(fn_len), Ghost(caller_nodes_len)),
        af: callee_ret_map_flag_exec(ef.af, full_cal_nm, Ghost(fn_len), Ghost(caller_nodes_len)),
        zf: callee_ret_map_flag_exec(ef.zf, full_cal_nm, Ghost(fn_len), Ghost(caller_nodes_len)),
        sf: callee_ret_map_flag_exec(ef.sf, full_cal_nm, Ghost(fn_len), Ghost(caller_nodes_len)),
        of: callee_ret_map_flag_exec(ef.of, full_cal_nm, Ghost(fn_len), Ghost(caller_nodes_len)),
        df: callee_ret_map_flag_exec(ef.df, full_cal_nm, Ghost(fn_len), Ghost(caller_nodes_len)),
        if_flag: callee_ret_map_flag_exec(ef.if_flag, full_cal_nm, Ghost(fn_len), Ghost(caller_nodes_len)),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) proof fn lemma_callee_ret_flag_eq(
    callee_nodes: Seq<SymNode>,
    num_exit_vars: nat,
    caller_nodes: Seq<SymNode>,
    caller_num_vars: nat,
    vs_exit: Seq<u16>,
    full_cal_nm: Seq<u16>,
    env_ret: PubEnv,
    exit_cal_env: PubEnv,
    f: AbsFlag,
)
    requires
        spec_nodes_wf(callee_nodes, num_exit_vars as int),
        spec_nodes_wf(caller_nodes, caller_num_vars as int),
        vs_exit.len() == num_exit_vars,
        callee_nodes.len() <= full_cal_nm.len(),
        forall|j: int| 0 <= j < callee_nodes.len() ==>
            (#[trigger] full_cal_nm[j] as nat) < caller_nodes.len()
            && spec_node_embed_step_ok(
                callee_nodes[j],
                j,
                caller_nodes,
                vs_exit,
                full_cal_nm.subrange(0, callee_nodes.len() as int),
            ),
        spec_abs_flag_wf(f, callee_nodes.len() as int),
        exit_cal_env.vars.len() >= num_exit_vars,
        exit_cal_env.pub_mem == env_ret.pub_mem,
        forall|v: int| 0 <= v < (num_exit_vars as int) ==>
            #[trigger] exit_cal_env.vars[v] == spec_subst_env(caller_nodes, vs_exit, env_ret).vars[v],
    ensures
        spec_instantiate_flag(caller_nodes, spec_callee_ret_map_flag(f, full_cal_nm), env_ret)
            == spec_instantiate_flag(callee_nodes, f, exit_cal_env),
{
    if let AbsFlag::Sym(cn) = f {
        let nm_exit = full_cal_nm.subrange(0, callee_nodes.len() as int);
        assert(nm_exit[cn as int] == full_cal_nm[cn as int]);
        assert forall|j: int| 0 <= j < callee_nodes.len() implies
            (#[trigger] nm_exit[j] as nat) < caller_nodes.len()
            && spec_node_embed_step_ok(callee_nodes[j], j, caller_nodes, vs_exit, nm_exit)
        by {
            assert(nm_exit[j] == full_cal_nm[j]);
        };
        lemma_node_embedding_sound(
            callee_nodes, callee_nodes.len(), num_exit_vars,
            caller_nodes, caller_num_vars, vs_exit, nm_exit, env_ret, cn as nat,
        );
        lemma_eval_node_env_prefix(
            callee_nodes, num_exit_vars, cn as nat,
            exit_cal_env, spec_subst_env(caller_nodes, vs_exit, env_ret),
        );
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) fn prepare_call_arrays_exec(
    func: &FuncCert<'_>,
    callee: &FuncCert<'_>,
    block: &BlockCert<'_>,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    post_push_core: &SymCoreState,
    overrides: &[TrackedMemByte],
    post_push_ov_len: usize,
    pre_call_cv: u16,
    cc: &CallCert<'_>,
) -> (res: Option<(u16, [u16; 1024], [u16; MAX_BLOCK_NODES], [Constraint; 64])>)
    requires
        spec_func_wf(*func, rdata_base, rdata@),
        spec_func_wf(*callee, rdata_base, rdata@),
        spec_block_header_wf(*func, *block),
        forall|i: int| 0 <= i < block.nodes@.len() ==> #[trigger] var_bounds@[i] == spec_node_var_bound(block.nodes@, i as nat),
        spec_abs_regs_wf(post_push_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(post_push_core.flags, block.nodes@.len() as int),
        post_push_ov_len <= overrides@.len(),
        spec_overrides_wf(overrides@.subrange(0, post_push_ov_len as int), func.regions@.len() as int, block.nodes@.len() as int),
        callee.func_nodes@.len() <= MAX_BLOCK_NODES,
        callee.postconditions@.len() <= 64,
        cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
        cc.callee_node_map@.len() == (callee.entry_func_node_len as nat),
        cc.callee_exit_var_nodes@.len() == ((callee.num_exit_vars - callee.num_func_vars) as nat),
        cc.callee_exit_node_map@.len() == (callee.func_nodes@.len() - (callee.entry_func_node_len as int)),
    ensures
        match res {
            None => true,
            Some((new_cv, full_cal_vs, full_cal_nm, mapped_post)) => ({
                let extra_exit_vars = (callee.num_exit_vars - callee.num_func_vars) as usize;
                let cal_efn = callee.entry_func_node_len as int;
                let cal_fn = callee.func_nodes@.len() as int;
                (extra_exit_vars > 0 ==> (
                    pre_call_cv >= block.num_entry_vars
                    && (pre_call_cv as int) + (extra_exit_vars as int) <= (block.num_vars as int)
                    && new_cv == ((pre_call_cv as usize) + extra_exit_vars) as u16
                    && (forall|i: int| 0 <= i < 128 ==>
                        #[trigger] spec_abs_byte_var_bound_ok(block.nodes@, post_push_core.regs@[i], pre_call_cv))
                    && (forall|k: int| 0 <= k < (post_push_ov_len as int) ==>
                        #[trigger] spec_abs_byte_var_bound_ok(block.nodes@, overrides@.subrange(0, post_push_ov_len as int)[k].val, pre_call_cv))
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
                    && (forall|k: int| 0 <= k < (extra_exit_vars as int) ==> (
                        match block.fresh_vars@[((pre_call_cv as int) + k) - (block.num_entry_vars as int)] {
                            FreshVarDecl::Unconstrained => true,
                            _ => false,
                        }
                        && (#[trigger] cc.callee_exit_var_nodes@[k] as nat) < block.nodes@.len()
                        && block.nodes@[cc.callee_exit_var_nodes@[k] as int] == SymNode::Var(((pre_call_cv as int) + k) as u16)
                    ))
                ))
                && (extra_exit_vars == 0 ==> new_cv == pre_call_cv)
                && (forall|k: int| 0 <= k < (callee.num_func_vars as int) ==> #[trigger] full_cal_vs@[k] == cc.callee_var_subst@[k])
                && (forall|k: int| (callee.num_func_vars as int) <= k < (callee.num_exit_vars as int) ==>
                    #[trigger] full_cal_vs@[k] == cc.callee_exit_var_nodes@[k - (callee.num_func_vars as int)])
                && (forall|k: int| 0 <= k < cal_efn ==> #[trigger] full_cal_nm@[k] == cc.callee_node_map@[k])
                && (forall|k: int| cal_efn <= k < cal_fn ==>
                    #[trigger] full_cal_nm@[k] == cc.callee_exit_node_map@[k - cal_efn])
                && (forall|k: int| 0 <= k < callee.postconditions@.len() ==>
                    #[trigger] mapped_post@[k]
                        == spec_map_constraint(callee.postconditions@[k], full_cal_nm@.subrange(0, cal_fn)))
                && (forall|k: int| callee.postconditions@.len() <= k < 64 ==>
                    #[trigger] mapped_post@[k] == (Constraint::Eq { a: 0, b: 0 }))
            }),
        },
{
    let nodes = block.nodes;
    let num_vars = block.num_vars;
    let cal_efn = callee.entry_func_node_len as usize;
    let cal_fn = callee.func_nodes.len();
    let extra_exit_vars = (callee.num_exit_vars - callee.num_func_vars) as usize;
    let extra_exit_nodes = cal_fn - cal_efn;
    proof {
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, nodes@.len() as int);
    }

    let mut out_cv = pre_call_cv;
    if extra_exit_vars > 0 {
        if pre_call_cv < block.num_entry_vars
            || (pre_call_cv as usize) + extra_exit_vars > (num_vars as usize)
        {
            return None;
        }
        if !check_state_var_bounds_exec(
            nodes,
            func.regions,
            post_push_core,
            overrides,
            post_push_ov_len,
            var_bounds,
            pre_call_cv,
        ) {
            return None;
        }
        let mut vi: usize = 0;
        while vi < (callee.num_func_vars as usize)
            invariant
                0 <= vi <= (callee.num_func_vars as usize),
                cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
                nodes@.len() <= MAX_BLOCK_NODES,
                forall|m: int| 0 <= m < nodes@.len() ==> #[trigger] var_bounds@[m] == spec_node_var_bound(nodes@, m as nat),
                forall|k: int| 0 <= k < vi ==>
                    (#[trigger] cc.callee_var_subst@[k] as nat) < nodes@.len()
                    && spec_node_var_bound(nodes@, cc.callee_var_subst@[k] as nat) <= pre_call_cv,
            decreases (callee.num_func_vars as usize) - vi,
        {
            let sn = cc.callee_var_subst[vi] as usize;
            if sn >= nodes.len() || var_bounds[sn] > pre_call_cv {
                return None;
            }
            vi += 1;
        }
        let mut ek: usize = 0;
        while ek < extra_exit_vars
            invariant
                0 <= ek <= extra_exit_vars,
                pre_call_cv >= block.num_entry_vars,
                (pre_call_cv as usize) + extra_exit_vars <= (num_vars as usize),
                (num_vars as int) == (block.num_entry_vars as int) + block.fresh_vars@.len(),
                cc.callee_exit_var_nodes@.len() == extra_exit_vars,
                forall|k: int| 0 <= k < ek ==> (
                    match block.fresh_vars@[((pre_call_cv as int) + k) - (block.num_entry_vars as int)] {
                        FreshVarDecl::Unconstrained => true,
                        _ => false,
                    }
                    && (#[trigger] cc.callee_exit_var_nodes@[k] as nat) < nodes@.len()
                    && nodes@[cc.callee_exit_var_nodes@[k] as int] == SymNode::Var(((pre_call_cv as int) + k) as u16)
                ),
            decreases extra_exit_vars - ek,
        {
            let fv_u16 = ((pre_call_cv as usize) + ek) as u16;
            let fi = (fv_u16 - block.num_entry_vars) as usize;
            if !matches!(block.fresh_vars[fi], FreshVarDecl::Unconstrained) {
                return None;
            }
            let vn = cc.callee_exit_var_nodes[ek] as usize;
            if vn >= nodes.len() || !sym_node_eq(nodes[vn], SymNode::Var(fv_u16)) {
                return None;
            }
            ek += 1;
        }
        out_cv = ((pre_call_cv as usize) + extra_exit_vars) as u16;
    }

    let mut full_cal_vs = [0u16; 1024];
    let mut cvs_i: usize = 0;
    while cvs_i < (callee.num_func_vars as usize)
        invariant
            0 <= cvs_i <= (callee.num_func_vars as usize),
            (callee.num_func_vars as usize) <= (callee.num_exit_vars as usize) <= 1024,
            cc.callee_var_subst@.len() == (callee.num_func_vars as nat),
            forall|k: int| 0 <= k < cvs_i ==> #[trigger] full_cal_vs@[k] == cc.callee_var_subst@[k],
        decreases (callee.num_func_vars as usize) - cvs_i,
    {
        full_cal_vs[cvs_i] = cc.callee_var_subst[cvs_i];
        cvs_i += 1;
    }
    let mut evs_i: usize = 0;
    while evs_i < extra_exit_vars
        invariant
            0 <= evs_i <= extra_exit_vars,
            callee.num_func_vars <= callee.num_exit_vars,
            extra_exit_vars == (callee.num_exit_vars as usize) - (callee.num_func_vars as usize),
            (callee.num_exit_vars as usize) <= 1024,
            cc.callee_exit_var_nodes@.len() == extra_exit_vars,
            forall|k: int| 0 <= k < (callee.num_func_vars as int) ==> #[trigger] full_cal_vs@[k] == cc.callee_var_subst@[k],
            forall|k: int| (callee.num_func_vars as int) <= k < (callee.num_func_vars as int) + (evs_i as int) ==>
                #[trigger] full_cal_vs@[k] == cc.callee_exit_var_nodes@[k - (callee.num_func_vars as int)],
        decreases extra_exit_vars - evs_i,
    {
        full_cal_vs[(callee.num_func_vars as usize) + evs_i] = cc.callee_exit_var_nodes[evs_i];
        evs_i += 1;
    }

    let mut full_cal_nm = [0u16; MAX_BLOCK_NODES];
    let mut cnm_i: usize = 0;
    while cnm_i < cal_efn
        invariant
            0 <= cnm_i <= cal_efn,
            cal_efn <= cal_fn <= MAX_BLOCK_NODES,
            cc.callee_node_map@.len() == cal_efn,
            forall|k: int| 0 <= k < cnm_i ==> #[trigger] full_cal_nm@[k] == cc.callee_node_map@[k],
        decreases cal_efn - cnm_i,
    {
        full_cal_nm[cnm_i] = cc.callee_node_map[cnm_i];
        cnm_i += 1;
    }
    let mut enm_i: usize = 0;
    while enm_i < extra_exit_nodes
        invariant
            0 <= enm_i <= extra_exit_nodes,
            extra_exit_nodes == cal_fn - cal_efn,
            cal_efn <= cal_fn <= MAX_BLOCK_NODES,
            cc.callee_exit_node_map@.len() == extra_exit_nodes,
            forall|k: int| 0 <= k < cal_efn ==> #[trigger] full_cal_nm@[k] == cc.callee_node_map@[k],
            forall|k: int| (cal_efn as int) <= k < (cal_efn as int) + (enm_i as int) ==>
                #[trigger] full_cal_nm@[k] == cc.callee_exit_node_map@[k - (cal_efn as int)],
        decreases extra_exit_nodes - enm_i,
    {
        full_cal_nm[cal_efn + enm_i] = cc.callee_exit_node_map[enm_i];
        enm_i += 1;
    }

    let mut mapped_post = [Constraint::Eq { a: 0, b: 0 }; 64];
    let mut pi: usize = 0;
    while pi < callee.postconditions.len()
        invariant
            0 <= pi <= callee.postconditions@.len(),
            callee.postconditions@.len() <= 64,
            cal_fn == callee.func_nodes@.len(),
            cal_fn <= full_cal_nm@.len(),
            spec_constraints_wf(callee.postconditions@, cal_fn as int),
            forall|k: int| 0 <= k < pi ==>
                #[trigger] mapped_post@[k]
                    == spec_map_constraint(callee.postconditions@[k], full_cal_nm@.subrange(0, cal_fn as int)),
            forall|k: int| pi <= k < 64 ==> #[trigger] mapped_post@[k] == (Constraint::Eq { a: 0, b: 0 }),
        decreases callee.postconditions@.len() - pi,
    {
        let pc = callee.postconditions[pi];
        proof {
            assert(spec_constraint_wf(pc, cal_fn as int));
            assert(spec_map_constraint(pc, full_cal_nm@) == spec_map_constraint(pc, full_cal_nm@.subrange(0, cal_fn as int)));
        }
        mapped_post[pi] = map_constraint_exec(pc, &full_cal_nm);
        pi += 1;
    }

    Some((out_cv, full_cal_vs, full_cal_nm, mapped_post))
}

proof fn lemma_term_call_flag_same_sym(
    nodes: Seq<SymNode>,
    f: AbsFlag,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_instantiate_flag(nodes, f, env1) == spec_instantiate_flag(nodes, f, env2),
{
    if let AbsFlag::Sym(n) = f {
        lemma_eval_node_same_sym(nodes, n as nat, env1, env2);
    }
}

pub(crate) proof fn lemma_term_call_flags_same_sym(
    nodes: Seq<SymNode>,
    sf: SymFlags,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        spec_instantiate_flags(nodes, sf, env1) == spec_instantiate_flags(nodes, sf, env2),
        spec_instantiate_flag(nodes, sf.if_flag, env1) == spec_instantiate_flag(nodes, sf.if_flag, env2),
{
    lemma_term_call_flag_same_sym(nodes, sf.cf, env1, env2);
    lemma_term_call_flag_same_sym(nodes, sf.pf, env1, env2);
    lemma_term_call_flag_same_sym(nodes, sf.af, env1, env2);
    lemma_term_call_flag_same_sym(nodes, sf.zf, env1, env2);
    lemma_term_call_flag_same_sym(nodes, sf.sf, env1, env2);
    lemma_term_call_flag_same_sym(nodes, sf.of, env1, env2);
    lemma_term_call_flag_same_sym(nodes, sf.df, env1, env2);
    lemma_term_call_flag_same_sym(nodes, sf.if_flag, env1, env2);
}

#[verifier::opaque]
pub(crate) open spec fn trig_term_call_push(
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

#[verifier::opaque]
spec fn trig_term_call_entry(
    env_pp: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
) -> bool {
    true
}

#[verifier::opaque]
spec fn trig_term_call_ret(
    entry_env: PubEnv,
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

spec fn spec_term_call_entry_ok(
    callee: FuncCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    pub_mem: Map<u64, u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    env_cal_base: PubEnv,
    env_cal: PubEnv,
    fallthrough: u64,
) -> bool {
    let rel_cal_in = spec_block_entry_rel(callee, callee.blocks@[0], env_cal);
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
        && rel_matches(rel_cal_in, s1_m.regs, s1_cal_in)
        && rel_matches(rel_cal_in, s2_m.regs, s2_cal_in)
        && spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, s1_cal_in)
        && spec_region_invs_hold(callee.blocks@[0].nodes@, callee.regions@, callee.region_invs@, env_cal, s2_cal_in)
}

pub(crate) open spec fn spec_caller_invs_preserved_across_callee(
    func: FuncCert<'_>,
    callee: FuncCert<'_>,
    caller_nodes: Seq<SymNode>,
    caller_steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    vs_entry: Seq<u16>,
) -> bool {
    forall|env: PubEnv, exit_cal_env: PubEnv, s_m: SpecConcreteState, s_cal_ret: SpecConcreteState|
        spec_steps_hold_prefix(caller_nodes, caller_steps, caller_steps.len() as int, env)
            && spec_regions_env_valid(caller_nodes, func.regions@, rdata_base, rdata, env)
            && ({
                let env_cal = spec_subst_env(caller_nodes, vs_entry, env);
                spec_regions_env_valid(callee.func_nodes@, callee.regions@, rdata_base, rdata, env_cal)
                    && spec_env_agrees_func_prefix(callee.num_func_vars as nat, exit_cal_env, env_cal)
                    && (forall|a: u64|
                        !#[trigger] spec_func_entry_rel(callee, env_cal).mem_writable[a] && !s_m.mem_dma[a]
                        ==> s_cal_ret.mem[a] == s_m.mem[a])
            })
            && (forall|a: u64|
                #[trigger] spec_instantiate_rel(
                    caller_nodes, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                    func.entry_core.rip, Seq::empty(), env,
                ).mem_readable[a]
                ==> (s_m.mem_dma[a]
                    == spec_instantiate_rel(
                        caller_nodes, func.regions@, func.entry_core.regs@, func.entry_core.flags,
                        func.entry_core.rip, Seq::empty(), env,
                    ).mem_dma[a]))
            && #[trigger] spec_region_invs_hold(caller_nodes, func.regions@, func.region_invs@, env, s_m)
            && #[trigger] spec_func_region_invs_hold(callee, exit_cal_env, s_cal_ret)
        ==> spec_region_invs_hold(caller_nodes, func.regions@, func.region_invs@, env, s_cal_ret)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_term_call_entry_single_addr_matches(
    caller_nodes: Seq<SymNode>,
    caller_regions: Seq<MemRegionSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    callee: FuncCert<'_>,
    vs_entry: Seq<u16>,
    binds: Seq<CalleeRegionBind>,
    fallthrough: u64,
    post_push_core: SymCoreState,
    post_push_ovs: Seq<TrackedMemByte>,
    env_pp: PubEnv,
    env_cal_base: PubEnv,
    env_cal: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    a: u64,
)
    requires
        spec_func_wf(callee, rdata_base, rdata),
        spec_regions_wf(caller_regions, caller_nodes.len() as int),
        spec_overrides_default_compat(caller_regions, post_push_ovs),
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
            && spec_callee_bind_default_ok(
                caller_nodes, caller_regions, post_push_ovs, callee.func_nodes@, vs_entry,
                callee.regions@[cr], binds[cr], env_pp,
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
        ({
            let rel_pp = spec_instantiate_rel(
                caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags,
                post_push_core.rip, post_push_ovs, env_pp,
            );
            let rel_cal_in = spec_func_entry_rel(callee, env_cal);
            rel_cal_in.mem_readable[a]
                && rel_matches(rel_pp, param_env1, s1_m)
                && rel_matches(rel_pp, param_env2, s2_m)
        }),
    ensures
        ({
            let rel_cal_in = spec_func_entry_rel(callee, env_cal);
            s1_m.mem_dma[a] == rel_cal_in.mem_dma[a]
                && s2_m.mem_dma[a] == rel_cal_in.mem_dma[a]
                && sec_byte_matches(rel_cal_in.mem[a], s1_m.regs, s1_m.mem[a])
                && sec_byte_matches(rel_cal_in.mem[a], s2_m.regs, s2_m.mem[a])
        }),
{
    let cal_efn = callee.entry_func_node_len as usize;
    let rel_pp = spec_instantiate_rel(
        caller_nodes, caller_regions, post_push_core.regs@, post_push_core.flags,
        post_push_core.rip, post_push_ovs, env_pp,
    );
    let rel_cal_in = spec_func_entry_rel(callee, env_cal);
    lemma_all_u64_contains(a);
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
    assert(spec_callee_bind_default_ok(caller_nodes, caller_regions, post_push_ovs, callee.func_nodes@, vs_entry, c_reg, bind, env_pp));
    assert(spec_callee_region_kind_ok(c_reg, h_reg, bind, fallthrough, post_push_ovs));
    let hb = spec_region_base(caller_nodes, h_reg, env_pp);
    let hl = spec_region_len(caller_nodes, h_reg, env_pp);
    assert(spec_region_contains(hb, hl, a));
    assert(rel_pp.mem_readable[a]);
    lemma_scan_region_byte_exact(caller_nodes, caller_regions, rdata_base, rdata, post_push_ovs, env_pp, hr, a, 0);
    assert(sec_byte_matches(rel_pp.mem[a], param_env1, s1_m.mem[a]));
    assert(sec_byte_matches(rel_pp.mem[a], param_env2, s2_m.mem[a]));
    assert(s1_m.mem_dma[a] == rel_pp.mem_dma[a] && s2_m.mem_dma[a] == rel_pp.mem_dma[a]);

    if rel_cal_in.mem_dma[a] {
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
        assert(rel_pp.mem_dma[a]);
    }
    if rel_pp.mem_dma[a] {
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
        assert(rel_cal_in.mem_dma[a]);
    }

    let c_off_a = (a as int) - (cb as int);
    let h_off_a = (a as int) - (hb as int);
    assert(((cb as int) - (hb as int)) + c_off_a == h_off_a);
    match c_reg.kind {
        RegionKind::SecretRo => {}
        RegionKind::ImageRdata | RegionKind::PublicRo => {
            assert(spec_region_is_pub_ro(h_reg.kind));
            assert(rel_cal_in.mem[a] == SecByte::Public(env_pp.pub_mem[a]));
            assert(rel_pp.mem[a] == SecByte::Public(env_pp.pub_mem[a]));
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
            assert(rel_pp.mem[a] == SecByte::Public(spec_extract_byte(fallthrough, c_off_a)));
            assert(rel_cal_in.mem[a] == SecByte::Public(spec_extract_byte(fallthrough, c_off_a)));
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
                    assert(rel_cal_in.mem[a] == cal_sb);
                    if cal_sb != SecByte::Secret {
                        let sub_off = bind.const_sub_off.unwrap();
                        assert((cb as int) == (hb as int) + (sub_off as int));
                        assert(h_off_a == (sub_off as int) + c_off_a);
                        assert(sec_byte_subsumes(cal_sb, rel_pp.mem[a]));
                        assert(matches!(cal_sb, SecByte::Public(_)));
                    }
                }
                None => {
                    if spec_region_default_is_pub(c_reg.default_class, c_off_a) {
                        assert(rel_cal_in.mem[a] == SecByte::Public(s1_m.mem[a]));
                        assert(0 <= c_off_a && c_off_a < (cl as int));
                        if spec_region_is_pub_ro(h_reg.kind) {
                            assert(rel_pp.mem[a] == SecByte::Public(env_pp.pub_mem[a]));
                        } else if spec_region_default_is_pub(h_reg.default_class, h_off_a) {
                            lemma_region_one_byte_default_pub_is_public(
                                caller_nodes, caller_regions, hr as u8, post_push_ovs, env_pp, a,
                            );
                        } else {
                            let ab = spec_lookup_override_opt(post_push_ovs, bind.caller_region_idx, h_off_a).unwrap();
                            assert(spec_abs_byte_is_pub(ab));
                            assert(match rel_pp.mem[a] { SecByte::Public(_) => true, _ => false });
                        }
                        assert(s1_m.mem[a] == s2_m.mem[a]);
                    }
                }
            }
        }
    }
}

} // verus!
