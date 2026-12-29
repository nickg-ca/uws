//! Unified single-pass basic-block verifier (`check_symbolic_block_cert`),
//! terminator dispatch, single-trace promotion, and M2 CFI/RSP prefix safety.

use crate::isa::decoder::*;
use crate::isa::model::*;
use crate::isa::refinement::*;
use crate::isa::semantics::*;
use crate::symbolic::call::*;
use crate::symbolic::cert::*;
use crate::symbolic::domain::*;
use crate::symbolic::edge::*;
use crate::symbolic::exec::*;
use crate::symbolic::release::*;
use crate::symbolic::step::*;
use crate::symbolic::term::*;
use crate::symbolic::term_rep::*;
use vstd::prelude::*;

verus! {

/// Pure M3 semantic transition contract of certified basic block `(fn_idx, b_idx)` modulo `rps`.
pub open spec fn spec_m3_block_local_sound_core(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    rps: Seq<ReleasePointSpec>,
    single_trace: bool,
) -> bool {
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let m: nat = (block.inst_hints@.len() + 1) as nat;
    forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        ==> (
            // (1) Both traces execute safely without faulting up to step `m`.
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            // (2) Prefix release equality implies equal block releases, suffixes, observations, and RIPs.
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            // (3) When released values match over the block, the terminator transitions cleanly in M3.
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==> match block.term {
                    BlockTermCert::Jmp { .. }
                    | BlockTermCert::Jcc { .. }
                    | BlockTermCert::Rep(_)
                    | BlockTermCert::Fallthrough { .. } =>
                        exists|next_b: int, next_env: PubEnv|
                            0 <= next_b < func.blocks@.len()
                            && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                            && spec_all_constraints_hold(
                                func.blocks@[next_b].nodes@,
                                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                                next_env,
                            )
                            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                            && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), spec_eff_m3_untouched(m3_func_opt, b_idx))
                            && spec_untouched_mem_holds(
                                func.blocks@[next_b].nodes@,
                                func.regions@,
                                spec_eff_m3_untouched(m3_func_opt, next_b),
                                next_env,
                                s1,
                                s1_m,
                            )
                            && spec_untouched_mem_holds(
                                func.blocks@[next_b].nodes@,
                                func.regions@,
                                spec_eff_m3_untouched(m3_func_opt, next_b),
                                next_env,
                                s2,
                                s2_m,
                            )
                            && #[trigger] rel_matches(
                                spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                                param_env1,
                                s1_m,
                            )
                            && rel_matches(
                                spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                                param_env2,
                                s2_m,
                            )
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                            && spec_expected_irq_matches(func, s1_m)
                            && spec_expected_irq_matches(func, s2_m)
                            && spec_isr_frame_inv_holds(func, next_env, s1_m)
                            && spec_isr_frame_inv_holds(func, next_env, s2_m),
                    BlockTermCert::Ret { .. } | BlockTermCert::Iretq(_) =>
                        s1_m.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                        && s2_m.rip == s1_m.rip
                        && (exists|use_alt: bool, exit_env: PubEnv|
                            spec_func_exit_ok(func, use_alt)
                            && exit_env.vars.len() >= (func.num_exit_vars as nat)
                            && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                            && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(func, use_alt), exit_env)
                            && (use_alt ==> (
                                spec_mask_subset(spec_eff_m3_func_alt_exit_untouched(m3_func_opt), spec_eff_m3_untouched(m3_func_opt, b_idx))
                                && spec_untouched_mem_holds(
                                    func.func_nodes@,
                                    func.regions@,
                                    spec_eff_m3_func_alt_exit_untouched(m3_func_opt),
                                    exit_env,
                                    s1,
                                    s1_m,
                                )
                                && spec_untouched_mem_holds(
                                    func.func_nodes@,
                                    func.regions@,
                                    spec_eff_m3_func_alt_exit_untouched(m3_func_opt),
                                    exit_env,
                                    s2,
                                    s2_m,
                                )
                            ))
                            && #[trigger] rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env1, s1_m)
                            && rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env2, s2_m)
                            && spec_func_region_invs_hold(func, exit_env, s1_m)
                            && spec_func_region_invs_hold(func, exit_env, s2_m)),
                    BlockTermCert::Call(cc) => {
                        let cidx = cc.callee_idx as int;
                        func.isr_frame_region.is_none()
                        && fn_idx < cidx
                        && cidx < funcs.len()
                                                && exists|pre_call_untouched: u64, env_cal: PubEnv|
                            spec_mask_subset(pre_call_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx))
                            && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s1, s1_m)
                            && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s2, s2_m)
                            && #[trigger] spec_m3_call_witness_valid(
                                func, m3_func_opt, funcs[cidx], spec_m3_opt_at(m3_funcs_opt, cidx), rdata_base, rdata,
                                env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_cal,
                            )
                    }
                    BlockTermCert::Hlt(_) =>
                        (exists|next_b: int, next_env: PubEnv|
                            0 <= next_b < func.blocks@.len()
                            && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                            && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                            && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                            && spec_all_constraints_hold(
                                func.blocks@[next_b].nodes@,
                                func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                                next_env,
                            )
                            && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                            && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), spec_eff_m3_untouched(m3_func_opt, b_idx))
                            && spec_untouched_mem_holds(
                                func.blocks@[next_b].nodes@,
                                func.regions@,
                                spec_eff_m3_untouched(m3_func_opt, next_b),
                                next_env,
                                s1,
                                s1_m,
                            )
                            && spec_untouched_mem_holds(
                                func.blocks@[next_b].nodes@,
                                func.regions@,
                                spec_eff_m3_untouched(m3_func_opt, next_b),
                                next_env,
                                s2,
                                s2_m,
                            )
                            && #[trigger] rel_matches(
                                spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                                param_env1,
                                s1_m,
                            )
                            && rel_matches(
                                spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                                param_env2,
                                s2_m,
                            )
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                            && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                            && spec_expected_irq_matches(func, s1_m)
                            && spec_expected_irq_matches(func, s2_m)
                            && spec_isr_frame_inv_holds(func, next_env, s1_m)
                            && spec_isr_frame_inv_holds(func, next_env, s2_m))
                        ||
                        (func.isr_frame_region.is_none()
                            && exists|isr_idx: int, pre_call_untouched: u64, env_isr: PubEnv|
                                fn_idx < isr_idx
                                && isr_idx < funcs.len()
                                                                && spec_mask_subset(pre_call_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx))
                                && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s1, s1_m)
                                && spec_untouched_mem_holds(block.nodes@, func.regions@, pre_call_untouched, env, s2, s2_m)
                                && #[trigger] spec_m3_call_witness_valid(
                                    func, m3_func_opt, funcs[isr_idx], spec_m3_opt_at(m3_funcs_opt, isr_idx), rdata_base, rdata,
                                    env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_isr,
                                )),
                    BlockTermCert::Ud2Unreachable(_) => false,
                }
            })
        )
}


#[verifier::rlimit(100)]

/// For diverging M2/M3 bundles (`policy.diverging_root`), enforces that interrupts remain
/// masked (`IF == 0`) everywhere except inside the atomic `sti; hlt; cli` sequence:
/// - Function entry blocks (`b_idx == 0`) start with `IF == Const(false)`.
/// - Every block starts with `IF == Const(false)` or `IF == Const(true)`.
/// - A block starting with `IF == Const(true)` must either begin with `Cli` (`nh > 0`)
///   or be a `Hlt` stay-loop block (`nh == 0 && BlockTermCert::Hlt(_)`).
/// - Any non-terminator `Sti` must be the final instruction before an interruptible `Hlt` terminator.
/// - Any `Hlt` with `irq.is_some()` must stay on an empty `Hlt` block and resume on a block
///   whose first instruction is `Cli`.
pub open spec fn spec_m2_m3_block_if_ok(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
) -> bool {
    let nh = block.inst_hints@.len();
    let entry_if = block.entry_core.flags.if_flag;
    (b_idx == 0 ==> entry_if == AbsFlag::Const(false))
        && (entry_if == AbsFlag::Const(false) || entry_if == AbsFlag::Const(true))
        && (entry_if == AbsFlag::Const(true) ==> (
            (nh > 0 && match spec_fetch_decode(code, code_base, block.entry_core.rip) {
                Some((X86Inst::Cli, _)) => true,
                _ => false,
            })
            || (nh == 0 && matches!(block.term, BlockTermCert::Hlt(_))
                && match spec_fetch_decode(code, code_base, block.entry_core.rip) {
                    Some((X86Inst::Hlt, _)) => true,
                    _ => false,
                })
        ))
        && (forall|k: nat| k < nh ==>
            match #[trigger] spec_block_inst_rip(code, code_base, block.entry_core.rip, k) {
                Some(r) => match spec_fetch_decode(code, code_base, r) {
                    Some((X86Inst::Sti, _)) =>
                        k + 1 == nh
                        && (match block.term {
                            BlockTermCert::Hlt(hc) => hc.irq.is_some(),
                            _ => false,
                        })
                        && match spec_block_inst_rip(code, code_base, block.entry_core.rip, nh) {
                            Some(tr) => match spec_fetch_decode(code, code_base, tr) {
                                Some((X86Inst::Hlt, _)) => true,
                                _ => false,
                            },
                            None => false,
                        },
                    Some(_) => true,
                    None => false,
                },
                None => false,
            })
        && (match block.term {
            BlockTermCert::Hlt(hc) => match hc.irq {
                Some(irq) => {
                    let stay_tb = hc.stay_edge.target_block as int;
                    let res_tb = irq.resume_edge.target_block as int;
                    0 <= stay_tb && stay_tb < func.blocks@.len()
                        && 0 <= res_tb && res_tb < func.blocks@.len()
                        && func.blocks@[stay_tb].inst_hints@.len() == 0
                        && (match func.blocks@[stay_tb].term { BlockTermCert::Hlt(_) => true, _ => false })
                        && func.blocks@[res_tb].inst_hints@.len() > 0
                        && match spec_fetch_decode(code, code_base, func.blocks@[res_tb].entry_core.rip) {
                            Some((X86Inst::Cli, _)) => true,
                            _ => false,
                        }
                }
                None => true,
            },
            _ => true,
        })
}

fn check_step_if_pre_ok(idx: usize, if_flag: AbsFlag, inst: X86Inst) -> (ok: bool) {
    match if_flag {
        AbsFlag::Const(false) => true,
        AbsFlag::Const(true) => idx == 0 && matches!(inst, X86Inst::Cli),
        AbsFlag::Secret | AbsFlag::Sym(_) => false,
    }
}

fn check_step_if_post_ok(idx: usize, num_hints: usize, if_flag: AbsFlag, inst: X86Inst) -> (ok: bool)
    requires
        idx < num_hints,
    ensures
        ok ==> match if_flag {
            AbsFlag::Const(false) => true,
            AbsFlag::Const(true) => matches!(inst, X86Inst::Sti) && idx + 1 == num_hints,
            AbsFlag::Secret | AbsFlag::Sym(_) => false,
        },
{
    match if_flag {
        AbsFlag::Const(false) => true,
        AbsFlag::Const(true) => matches!(inst, X86Inst::Sti) && idx + 1 == num_hints,
        AbsFlag::Secret | AbsFlag::Sym(_) => false,
    }
}

fn check_term_if_policy_ok(
    func: &FuncCert<'_>,
    block: &BlockCert<'_>,
    code: &[u8],
    code_base: u64,
    core: &SymCoreState,
    term_inst: X86Inst,
    saw_sti: bool,
) -> (ok: bool)
    requires
        (code_base as int) + (code@.len() as int) <= (u64::MAX as int) + 1,
        spec_fetch_decode(code@, code_base, core.rip).is_some(),
        match spec_fetch_decode(code@, code_base, core.rip) {
            Some((ti, _)) => ti == term_inst,
            None => false,
        },
        saw_sti ==> core.flags.if_flag == AbsFlag::Const(true),
    ensures
        ok ==> (
            (saw_sti ==> (
                matches!(term_inst, X86Inst::Hlt)
                && match block.term {
                    BlockTermCert::Hlt(hc) => hc.irq.is_some(),
                    _ => false,
                }
            ))
            && (match block.term {
                BlockTermCert::Hlt(hc) => match hc.irq {
                    Some(irq) => {
                        let stay_tb = hc.stay_edge.target_block as int;
                        let res_tb = irq.resume_edge.target_block as int;
                        0 <= stay_tb && stay_tb < func.blocks@.len()
                            && 0 <= res_tb && res_tb < func.blocks@.len()
                            && func.blocks@[stay_tb].inst_hints@.len() == 0
                            && (match func.blocks@[stay_tb].term { BlockTermCert::Hlt(_) => true, _ => false })
                            && func.blocks@[res_tb].inst_hints@.len() > 0
                            && match spec_fetch_decode(code@, code_base, func.blocks@[res_tb].entry_core.rip) {
                                Some((X86Inst::Cli, _)) => true,
                                _ => false,
                            }
                    }
                    None => true,
                },
                _ => true,
            })
        ),
{
    match core.flags.if_flag {
        AbsFlag::Const(false) => {
            if saw_sti {
                return false;
            }
        }
        AbsFlag::Const(true) => {
            if !matches!(term_inst, X86Inst::Hlt) {
                return false;
            }
            match block.term {
                BlockTermCert::Hlt(ref hc) => {
                    if hc.irq.is_none() {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        AbsFlag::Secret | AbsFlag::Sym(_) => return false,
    }
    if let BlockTermCert::Hlt(ref hc) = block.term {
        if let Some(ref irq) = hc.irq {
            let stay_tb = hc.stay_edge.target_block as usize;
            let res_tb = irq.resume_edge.target_block as usize;
            if stay_tb >= func.blocks.len() || res_tb >= func.blocks.len() {
                return false;
            }
            let stay_blk = &func.blocks[stay_tb];
            let res_blk = &func.blocks[res_tb];
            if !stay_blk.inst_hints.is_empty()
                || !matches!(stay_blk.term, BlockTermCert::Hlt(_))
            {
                return false;
            }
            if res_blk.inst_hints.is_empty() {
                return false;
            }
            let Some((res_inst0, _)) = check_decode_at(code, code_base, res_blk.entry_core.rip) else {
                return false;
            };
            if !matches!(res_inst0, X86Inst::Cli) {
                return false;
            }
        }
    }
    true
}

/// Unified Milestone M1/M2/M3 per-block local soundness predicate parameterized by `SymbolicPolicy`.
pub open spec fn spec_symbolic_block_local_sound(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    rps: Seq<ReleasePointSpec>,
    policy: SymbolicPolicy,
) -> bool {
    spec_m3_block_local_sound_core(
        funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, policy.single_trace,
    )
        && (policy.check_cfi_and_stack ==> spec_m2_block_safety_funcs(
            funcs, fn_idx, b_idx, code, code_base, rdata_base, rdata,
        ))
        && (policy.diverging_root ==> spec_m2_m3_block_if_ok(
            funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], b_idx, code, code_base,
        ))
}

#[verifier::rlimit(80)]
pub(crate) proof fn lemma_extend_block_hw_rng_st(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    post_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    post_cur_var: u16,
    inst: X86Inst,
    inst_len: u64,
    has_cf: bool,
    has_val: bool,
    entry_env: PubEnv,
    env_cur: PubEnv,
    param_env: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s: SpecConcreteState,
    idx: nat,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(pre_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(pre_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }),
        spec_fetch_decode(code, code_base, pre_core.rip) == Some((inst, inst_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_ext_vars_decl_ok(
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_cur_var,
            post_cur_var,
        ),
        (post_cur_var > pre_cur_var) ==> spec_state_var_bounds_ok(block.nodes@, func.regions@, pre_core, pre_ovs, pre_cur_var),
        ({
            let k_bound = ((post_cur_var as int) - (pre_cur_var as int)) as nat;
            (forall|ext_any: ExtStepInput, s_any: SpecConcreteState|
                #[trigger] spec_hw_rng_st_vals(inst, has_cf, has_val, ext_any, s_any).len() == k_bound)
            && (forall|e: PubEnv, pe: Seq<u8>, ext_any: ExtStepInput, s_any: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext_any, s_any),
                    rel_matches(
                        spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, e),
                        pe,
                        s_any,
                    )
                ]
                (spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, e)
                    && spec_hw_rng_st_env_ok(pre_cur_var, inst, has_cf, has_val, ext_any, s_any, e)
                    && rel_matches(
                        spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, e),
                        pe,
                        s_any,
                    ))
                ==> ({
                    let opt_c = eval_inst_ext_spec(inst, inst_len, ext_any, s_any);
                    let rel_post = spec_instantiate_rel(
                        block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, pre_ovs, e,
                    );
                    opt_c.is_some()
                        && opt_c.unwrap().0.mem == s_any.mem
                        && opt_c.unwrap().0.mem_readable == s_any.mem_readable
                        && opt_c.unwrap().0.mem_writable == s_any.mem_writable
                        && opt_c.unwrap().0.mem_sink == s_any.mem_sink
                        && opt_c.unwrap().0.mem_dma == s_any.mem_dma
                        && opt_c.unwrap().1.mem_write.is_none()
                        && rel_matches(rel_post, pe, opt_c.unwrap().0)
                }))
        }),
        forall|t: nat| t <= idx ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some()
        ),
        spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, pre_ovs, Seq::empty(), entry_env, env_cur, param_env, param_env,
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx).unwrap().final_state,
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx).unwrap().final_state,
        ),
    ensures
        forall|t: nat| t <= idx + 1 ==> (
            #[trigger] spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some()
        ),
        exists|env_next: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, post_core, pre_ovs, Seq::empty(), entry_env, env_next, param_env, param_env,
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx + 1).unwrap().final_state,
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx + 1).unwrap().final_state,
        ),
{
    assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx).is_some());
    let s_i = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx).unwrap().final_state;
    let ext = spec_ext_head(spec_ext_drop(ext_tape, idx));
    lemma_m3_block_mid_apply_dma(
        func, block, rdata_base, rdata, pre_core, pre_ovs, Seq::empty(), entry_env, env_cur,
        param_env, param_env, s_i, s_i, ext.dma_writes,
    );
    let rel_cur = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_cur);
    let env_dma = PubEnv {
        rw_pub_mem: spec_apply_dma_mem(rel_cur.mem_dma, env_cur.rw_pub_mem, ext.dma_writes),
        ..env_cur
    };
    let s_dma = spec_apply_dma(s_i, ext.dma_writes);

    let k_bound = ((post_cur_var as int) - (pre_cur_var as int)) as nat;
    let vals = spec_hw_rng_st_vals(inst, has_cf, has_val, ext, s_dma);
    assert(vals.len() == k_bound);
    lemma_bind_unconstrained_vars_preserves_block_env(
        func, block, rdata_base, rdata, pre_core, pre_ovs, pre_cur_var, post_cur_var, vals, env_dma,
    );
    let env_ext = spec_bind_ext_vars_env(env_dma, pre_cur_var, vals);
    assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_ext));
    let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_ext);
    assert(rel_matches(rel_pre, param_env, s_dma));
    assert(spec_hw_rng_st_env_ok(pre_cur_var, inst, has_cf, has_val, ext, s_dma, env_ext)) by {
        assert forall|t: int| 0 <= t < vals.len() implies
            #[trigger] env_ext.vars[(pre_cur_var as int) + t] == vals[t]
        by {};
    };
    let opt_c = eval_inst_ext_spec(inst, inst_len, ext, s_dma);
    assert(opt_c.is_some());
    assert(s_dma.rip == pre_core.rip);
    assert(spec_collect_releases_at_rip(Seq::empty(), s_dma) == Some(Seq::<ReleasedValue>::empty()));
    let drop_t = spec_ext_drop(ext_tape, idx);
    assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), spec_ext_tail(drop_t), opt_c.unwrap().0, 0).is_some());
    let tr_one = spec_exec_concrete_steps(code, code_base, Seq::empty(), drop_t, s_i, 1);
    assert(tr_one.is_some());
    assert(tr_one.unwrap().final_state == opt_c.unwrap().0);
    lemma_exec_concrete_steps_concat(code, code_base, Seq::empty(), ext_tape, s, idx, 1);
    let s_n = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx + 1).unwrap().final_state;
    assert(s_n == opt_c.unwrap().0);
    lemma_region_invs_hold_eq_mem(block.nodes@, func.regions@, func.region_invs@, env_ext, s_n, s_dma);
    assert(spec_m3_block_mid_env_valid(
        func, block, rdata_base, rdata, post_core, pre_ovs, Seq::empty(), entry_env, env_ext, param_env, param_env, s_n, s_n,
    ));
}

pub open spec fn spec_st_promote_val(
    prom: SingleTracePromote,
    s: SpecConcreteState,
) -> u64 {
    match prom {
        SingleTracePromote::Flag { which, .. } => {
            let b = match which {
                FlagId::Cf => s.flags.cf,
                FlagId::Pf => s.flags.pf,
                FlagId::Af => s.flags.af,
                FlagId::Zf => s.flags.zf,
                FlagId::Sf => s.flags.sf,
                FlagId::Of => s.flags.of,
            };
            if b { 1u64 } else { 0u64 }
        }
        SingleTracePromote::Reg { reg, width, .. } => {
            let base = (reg as int) * 8;
            let nb = width.spec_bytes();
            let b0 = s.regs[base];
            let b1 = if nb >= 2 { s.regs[base + 1] } else { 0u8 };
            let b2 = if nb >= 4 { s.regs[base + 2] } else { 0u8 };
            let b3 = if nb >= 4 { s.regs[base + 3] } else { 0u8 };
            let b4 = if nb >= 8 { s.regs[base + 4] } else { 0u8 };
            let b5 = if nb >= 8 { s.regs[base + 5] } else { 0u8 };
            let b6 = if nb >= 8 { s.regs[base + 6] } else { 0u8 };
            let b7 = if nb >= 8 { s.regs[base + 7] } else { 0u8 };
            spec_pack_u64(b0, b1, b2, b3, b4, b5, b6, b7)
        }
    }
}

pub open spec fn spec_apply_st_promote_core(
    core: SymCoreState,
    prom: SingleTracePromote,
) -> SymCoreState {
    match prom {
        SingleTracePromote::Flag { which, var_node } => {
            let f = core.flags;
            let nf = match which {
                FlagId::Cf => SymFlags { cf: AbsFlag::Sym(var_node), ..f },
                FlagId::Pf => SymFlags { pf: AbsFlag::Sym(var_node), ..f },
                FlagId::Af => SymFlags { af: AbsFlag::Sym(var_node), ..f },
                FlagId::Zf => SymFlags { zf: AbsFlag::Sym(var_node), ..f },
                FlagId::Sf => SymFlags { sf: AbsFlag::Sym(var_node), ..f },
                FlagId::Of => SymFlags { of: AbsFlag::Sym(var_node), ..f },
            };
            SymCoreState { flags: nf, ..core }
        }
        SingleTracePromote::Reg { reg, width, var_node } => {
            let base = (reg as int) * 8;
            let nb = width.spec_bytes();
            SymCoreState {
                regs: core.regs,
                ..core
            }
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn apply_st_promote_exec(
    nodes: &[SymNode],
    bctx: StepBlockCtx<'_>,
    core: &mut SymCoreState,
    cur_var: &mut u16,
    prom: SingleTracePromote,
) -> (ok: bool)
    requires
        spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
        spec_sym_flags_wf(old(core).flags, nodes@.len() as int),
    ensures
        ok ==> (
            spec_abs_regs_wf(final(core).regs@, nodes@.len() as int)
            && spec_sym_flags_wf(final(core).flags, nodes@.len() as int)
            && final(core).rip == old(core).rip
            && (*final(cur_var) as int) == (*old(cur_var) as int) + 1
            && spec_ext_vars_decl_ok(bctx, *old(cur_var), *final(cur_var))
            && match prom {
                SingleTracePromote::Flag { which, var_node } =>
                    (var_node as usize) < nodes@.len()
                    && nodes@[var_node as int] == SymNode::Var(*old(cur_var))
                    && final(core).regs@ == old(core).regs@
                    && final(core).flags == spec_apply_st_promote_core(*old(core), prom).flags,
                SingleTracePromote::Reg { reg, width, var_node } =>
                    reg < 16
                    && (var_node as usize) < nodes@.len()
                    && nodes@[var_node as int] == SymNode::Var(*old(cur_var))
                    && final(core).flags == old(core).flags
                    && (forall|i: int| 0 <= i < 128 ==> #[trigger] final(core).regs@[i] == (
                        if (reg as int) * 8 <= i && i < (reg as int) * 8 + width.spec_bytes() {
                            AbsByte::PubExpr { node: var_node, byte_idx: (i - (reg as int) * 8) as u8 }
                        } else {
                            old(core).regs@[i]
                        }
                    )),
            }
        ),
{
    match prom {
        SingleTracePromote::Flag { which, var_node } => {
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, var_node) {
                return false;
            }
            match which {
                FlagId::Cf => core.flags.cf = AbsFlag::Sym(var_node),
                FlagId::Pf => core.flags.pf = AbsFlag::Sym(var_node),
                FlagId::Af => core.flags.af = AbsFlag::Sym(var_node),
                FlagId::Zf => core.flags.zf = AbsFlag::Sym(var_node),
                FlagId::Sf => core.flags.sf = AbsFlag::Sym(var_node),
                FlagId::Of => core.flags.of = AbsFlag::Sym(var_node),
            }
            true
        }
        SingleTracePromote::Reg { reg, width, var_node } => {
            if reg >= 16 {
                return false;
            }
            if !alloc_ext_unconstrained_var_exec(nodes, bctx, cur_var, var_node) {
                return false;
            }
            let base = (reg as usize) * 8;
            let nb = width.byte_len();
            let mut k: usize = 0;
            while k < nb
                invariant
                    0 <= k <= nb,
                    nb == width.spec_bytes(),
                    base == (reg as usize) * 8,
                    reg < 16,
                    (var_node as usize) < nodes@.len(),
                    spec_abs_regs_wf(old(core).regs@, nodes@.len() as int),
                    forall|i: int| 0 <= i < 128 ==> #[trigger] core.regs@[i] == (
                        if (base as int) <= i && i < (base as int) + (k as int) {
                            AbsByte::PubExpr { node: var_node, byte_idx: (i - (base as int)) as u8 }
                        } else {
                            old(core).regs@[i]
                        }
                    ),
                decreases nb - k,
            {
                core.regs[base + k] = AbsByte::PubExpr { node: var_node, byte_idx: k as u8 };
                k += 1;
            }
            proof {
                assert forall|i: int| 0 <= i < 128 implies #[trigger] spec_abs_byte_wf(core.regs@[i], nodes@.len() as int) by {
                    if !((base as int) <= i && i < (base as int) + (nb as int)) {
                        assert(spec_abs_byte_wf(old(core).regs@[i], nodes@.len() as int));
                    }
                };
            }
            true
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_apply_st_promote_mid_env(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    prom_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    prom_cur_var: u16,
    prom: SingleTracePromote,
    entry_env: PubEnv,
    env_cur: PubEnv,
    param_env: Seq<u8>,
    s: SpecConcreteState,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(pre_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(pre_core.flags, block.nodes@.len() as int),
        spec_abs_regs_wf(prom_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(prom_core.flags, block.nodes@.len() as int),
        prom_core.rip == pre_core.rip,
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        (prom_cur_var as int) == (pre_cur_var as int) + 1,
        spec_ext_vars_decl_ok(
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_cur_var,
            prom_cur_var,
        ),
        spec_state_var_bounds_ok(block.nodes@, func.regions@, pre_core, pre_ovs, pre_cur_var),
        match prom {
            SingleTracePromote::Flag { which, var_node } =>
                (var_node as usize) < block.nodes@.len()
                && block.nodes@[var_node as int] == SymNode::Var(pre_cur_var)
                && prom_core.regs@ == pre_core.regs@
                && prom_core.flags == spec_apply_st_promote_core(pre_core, prom).flags,
            SingleTracePromote::Reg { reg, width, var_node } =>
                reg < 16
                && (var_node as usize) < block.nodes@.len()
                && block.nodes@[var_node as int] == SymNode::Var(pre_cur_var)
                && prom_core.flags == pre_core.flags
                && (forall|i: int| 0 <= i < 128 ==> #[trigger] prom_core.regs@[i] == (
                    if (reg as int) * 8 <= i && i < (reg as int) * 8 + width.spec_bytes() {
                        AbsByte::PubExpr { node: var_node, byte_idx: (i - (reg as int) * 8) as u8 }
                    } else {
                        pre_core.regs@[i]
                    }
                )),
        },
        spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, pre_ovs, Seq::empty(), entry_env, env_cur, param_env, param_env, s, s,
        ),
    ensures
        exists|env_prom: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, prom_core, pre_ovs, Seq::empty(), entry_env, env_prom, param_env, param_env, s, s,
        ),
{
    let val = spec_st_promote_val(prom, s);
    let vals = seq![val];
    assert(vals.len() == 1);
    assert(((prom_cur_var as int) - (pre_cur_var as int)) as nat == 1);
    lemma_bind_unconstrained_vars_preserves_block_env(
        func, block, rdata_base, rdata, pre_core, pre_ovs, pre_cur_var, prom_cur_var, vals, env_cur,
    );
    let env_prom = spec_bind_ext_vars_env(env_cur, pre_cur_var, vals);
    assert((pre_cur_var as int) < env_prom.vars.len());
    assert(env_prom.vars[pre_cur_var as int] == val);
    let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_prom);
    let rel_prom = spec_instantiate_rel(block.nodes@, func.regions@, prom_core.regs@, prom_core.flags, prom_core.rip, pre_ovs, env_prom);
    assert(rel_matches(rel_pre, param_env, s));
    assert(rel_prom.mem == rel_pre.mem);
    assert(rel_prom.mem_readable == rel_pre.mem_readable);
    assert(rel_prom.mem_writable == rel_pre.mem_writable);
    assert(rel_prom.mem_sink == rel_pre.mem_sink);
    assert(rel_prom.mem_dma == rel_pre.mem_dma);
    assert(rel_prom.rip == rel_pre.rip);
    assert(env_prom.vars[pre_cur_var as int] == val);
    match prom {
        SingleTracePromote::Flag { which, var_node } => {
            lemma_eval_var_node(block.nodes@, var_node as nat, pre_cur_var, env_prom);
            assert(spec_eval_node(block.nodes@, var_node as nat, env_prom) == val);
            assert(rel_prom.regs == rel_pre.regs);
            assert(rel_matches(rel_prom, param_env, s));
        }
        SingleTracePromote::Reg { reg, width, var_node } => {
            lemma_eval_var_node(block.nodes@, var_node as nat, pre_cur_var, env_prom);
            assert(spec_eval_node(block.nodes@, var_node as nat, env_prom) == val);
            assert(rel_prom.flags == rel_pre.flags);
            let base = (reg as int) * 8;
            let nb = width.spec_bytes();
            let b0 = s.regs[base];
            let b1 = if nb >= 2 { s.regs[base + 1] } else { 0u8 };
            let b2 = if nb >= 4 { s.regs[base + 2] } else { 0u8 };
            let b3 = if nb >= 4 { s.regs[base + 3] } else { 0u8 };
            let b4 = if nb >= 8 { s.regs[base + 4] } else { 0u8 };
            let b5 = if nb >= 8 { s.regs[base + 5] } else { 0u8 };
            let b6 = if nb >= 8 { s.regs[base + 6] } else { 0u8 };
            let b7 = if nb >= 8 { s.regs[base + 7] } else { 0u8 };
            lemma_pack_extract_roundtrip(b0, b1, b2, b3, b4, b5, b6, b7);
            assert forall|i: int| 0 <= i < 128 implies sec_byte_matches(#[trigger] rel_prom.regs[i], param_env, s.regs[i]) by {
                if base <= i && i < base + nb {
                    assert(prom_core.regs@[i] == AbsByte::PubExpr { node: var_node, byte_idx: (i - base) as u8 });
                    assert(rel_prom.regs[i] == SecByte::Public(spec_extract_byte(val, i - base)));
                    assert(spec_extract_byte(val, i - base) == s.regs[i]);
                } else {
                    assert(prom_core.regs@[i] == pre_core.regs@[i]);
                    assert(rel_prom.regs[i] == rel_pre.regs[i]);
                    assert(sec_byte_matches(rel_pre.regs[i], param_env, s.regs[i]));
                }
            };
            assert(rel_matches(rel_prom, param_env, s));
        }
    }
    assert(spec_m3_block_mid_env_valid(
        func, block, rdata_base, rdata, prom_core, pre_ovs, Seq::empty(), entry_env, env_prom, param_env, param_env, s, s,
    ));
}


// 3. Per-Block M2 CFI & 512 KiB Stack-Pointer Verification
// ============================================================================

/// Helper predicate: all 8 RSP register bytes (`32..40`) match between `regs` and `s_regs`.
pub open spec fn spec_rsp_bytes_match(
    nodes: Seq<SymNode>,
    regs: Seq<AbsByte>,
    env: PubEnv,
    param_env: Seq<u8>,
    s_regs: Seq<u8>,
) -> bool {
    forall|k: int| 0 <= k < 8 ==>
        #[trigger] sec_byte_matches(
            spec_instantiate_byte(nodes, regs[32 + k], env),
            param_env,
            s_regs[32 + k],
        )
}

/// Direct relational predicate: any concrete register bank `s_regs` matching `regs[32..40]`
/// under `env` satisfies `stack_base(env) <= RSP <= stack_base(env) + stack_len(env)`
/// whenever `stack_base(env) + stack_len(env) <= u64::MAX` (always true for `[stack_floor, stack_top]`).
pub open spec fn spec_sym_rsp_bounded_by_region(
    nodes: Seq<SymNode>,
    steps: Seq<VerifiedStep>,
    stack_base: u16,
    stack_len: u16,
    regs: Seq<AbsByte>,
) -> bool {
    forall|env: PubEnv, param_env: Seq<u8>, s_regs: Seq<u8>|
        s_regs.len() == 128
        && spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
        && (spec_eval_node(nodes, stack_base as nat, env) as int)
            + (spec_eval_node(nodes, stack_len as nat, env) as int)
            <= (u64::MAX as int)
        && #[trigger] spec_rsp_bytes_match(nodes, regs, env, param_env, s_regs)
        ==> ({
            let rsp = spec_read_reg_concrete(s_regs, 4u8, Width::W64, true);
            let sb = spec_eval_node(nodes, stack_base as nat, env);
            let sl = spec_eval_node(nodes, stack_len as nat, env);
            sb <= rsp && (rsp as int) <= (sb as int) + (sl as int)
        })
}

pub(crate) proof fn lemma_rsp_matches_pub_node(
    nodes: Seq<SymNode>,
    regs: Seq<AbsByte>,
    env: PubEnv,
    param_env: Seq<u8>,
    s_regs: Seq<u8>,
    node_id: u16,
)
    requires
        regs.len() == 128,
        s_regs.len() == 128,
        forall|j: int| 0 <= j < 8 ==> #[trigger] regs[32 + j] == (AbsByte::PubExpr { node: node_id, byte_idx: j as u8 }),
        forall|j: int| 0 <= j < 8 ==>
            #[trigger] sec_byte_matches(spec_instantiate_byte(nodes, regs[32 + j], env), param_env, s_regs[32 + j]),
    ensures
        spec_read_reg_concrete(s_regs, 4u8, Width::W64, true) == spec_eval_node(nodes, node_id as nat, env),
{
    reveal(spec_read_reg_concrete);
    let v = spec_eval_node(nodes, node_id as nat, env);
    assert(regs[32 + 0int] == (AbsByte::PubExpr { node: node_id, byte_idx: 0u8 }));
    assert(regs[32 + 1int] == (AbsByte::PubExpr { node: node_id, byte_idx: 1u8 }));
    assert(regs[32 + 2int] == (AbsByte::PubExpr { node: node_id, byte_idx: 2u8 }));
    assert(regs[32 + 3int] == (AbsByte::PubExpr { node: node_id, byte_idx: 3u8 }));
    assert(regs[32 + 4int] == (AbsByte::PubExpr { node: node_id, byte_idx: 4u8 }));
    assert(regs[32 + 5int] == (AbsByte::PubExpr { node: node_id, byte_idx: 5u8 }));
    assert(regs[32 + 6int] == (AbsByte::PubExpr { node: node_id, byte_idx: 6u8 }));
    assert(regs[32 + 7int] == (AbsByte::PubExpr { node: node_id, byte_idx: 7u8 }));
    assert(sec_byte_matches(spec_instantiate_byte(nodes, regs[32 + 0int], env), param_env, s_regs[32 + 0int]));
    assert(sec_byte_matches(spec_instantiate_byte(nodes, regs[32 + 1int], env), param_env, s_regs[32 + 1int]));
    assert(sec_byte_matches(spec_instantiate_byte(nodes, regs[32 + 2int], env), param_env, s_regs[32 + 2int]));
    assert(sec_byte_matches(spec_instantiate_byte(nodes, regs[32 + 3int], env), param_env, s_regs[32 + 3int]));
    assert(sec_byte_matches(spec_instantiate_byte(nodes, regs[32 + 4int], env), param_env, s_regs[32 + 4int]));
    assert(sec_byte_matches(spec_instantiate_byte(nodes, regs[32 + 5int], env), param_env, s_regs[32 + 5int]));
    assert(sec_byte_matches(spec_instantiate_byte(nodes, regs[32 + 6int], env), param_env, s_regs[32 + 6int]));
    assert(sec_byte_matches(spec_instantiate_byte(nodes, regs[32 + 7int], env), param_env, s_regs[32 + 7int]));
    let b0 = s_regs[32];
    let b1 = s_regs[33];
    let b2 = s_regs[34];
    let b3 = s_regs[35];
    let b4 = s_regs[36];
    let b5 = s_regs[37];
    let b6 = s_regs[38];
    let b7 = s_regs[39];
    let rsp_val = spec_read_reg_concrete(s_regs, 4u8, Width::W64, true);
    assert(rsp_val == v) by (bit_vector)
        requires
            b0 == (v & 0xffu64) as u8,
            b1 == ((v >> 8u64) & 0xffu64) as u8,
            b2 == ((v >> 16u64) & 0xffu64) as u8,
            b3 == ((v >> 24u64) & 0xffu64) as u8,
            b4 == ((v >> 32u64) & 0xffu64) as u8,
            b5 == ((v >> 40u64) & 0xffu64) as u8,
            b6 == ((v >> 48u64) & 0xffu64) as u8,
            b7 == ((v >> 56u64) & 0xffu64) as u8,
            rsp_val
                == (b0 as u64)
                | ((b1 as u64) << 8u64)
                | ((b2 as u64) << 16u64)
                | ((b3 as u64) << 24u64)
                | ((b4 as u64) << 32u64)
                | ((b5 as u64) << 40u64)
                | ((b6 as u64) << 48u64)
                | ((b7 as u64) << 56u64);
}

/// Helper: `spec_eval_alu_val(AluOp::Add, Width::W64, a, b, false) == a.wrapping_add(b)`.
pub(crate) proof fn lemma_eval_add_w64(a: u64, b: u64)
    ensures
        spec_eval_alu_val(AluOp::Add, Width::W64, a, b, false) == a.wrapping_add(b),
{
    reveal(spec_eval_alu_val);
    reveal(spec_compute_alu);
    assert(((a & u64::MAX).wrapping_add(b & u64::MAX) & u64::MAX) == a.wrapping_add(b)) by (bit_vector);
}

/// Checks if `steps` contains `Ule(a, b)` for `a == lhs` and `b == rhs`.
pub(crate) fn steps_has_ule(steps: &[VerifiedStep], lhs: u16, rhs: u16) -> (found: bool)
    ensures
        found ==> exists|si: int| 0 <= si < steps@.len()
            && (#[trigger] steps@[si]).out == (Constraint::Ule { a: lhs, b: rhs }),
{
    let mut i: usize = 0;
    while i < steps.len()
        invariant
            0 <= i <= steps@.len(),
        decreases steps@.len() - i,
    {
        if let Constraint::Ule { a, b } = steps[i].out {
            if a == lhs && b == rhs {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Checks if `steps` proves `stack_base <= node <= stack_base + stack_len`
/// (assuming `stack_base + stack_len <= u64::MAX`).
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
fn check_node_in_stack_bounds(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    stack_base: u16,
    stack_len: u16,
    r4_n: u16,
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        (stack_base as int) < nodes@.len(),
        (stack_len as int) < nodes@.len(),
        (r4_n as int) < nodes@.len(),
    ensures
        ok ==> forall|env: PubEnv|
            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            && (spec_eval_node(nodes@, stack_base as nat, env) as int)
                + (spec_eval_node(nodes@, stack_len as nat, env) as int)
                <= (u64::MAX as int)
            ==> ({
                let v = spec_eval_node(nodes@, r4_n as nat, env);
                let sb = spec_eval_node(nodes@, stack_base as nat, env);
                let sl = spec_eval_node(nodes@, stack_len as nat, env);
                sb <= v && (v as int) <= (sb as int) + (sl as int)
            }),
{
    // Fast path 1: `r4_n == stack_base`.
    if r4_n == stack_base {
        return true;
    }
    // Fast path 2: `r4_n == AddrVal(Some(stack_base), None, _, disp, MAX)` with `disp <= stack_len`.
    if let SymNode::AddrVal { base: Some(b0), index: None, scale, disp, mask } = nodes[r4_n as usize] {
        if b0 == stack_base && mask == u64::MAX {
            if let SymNode::Const(sl_c) = nodes[stack_len as usize] {
                if disp <= sl_c {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && (spec_eval_node(nodes@, stack_base as nat, env) as int)
                                + (spec_eval_node(nodes@, stack_len as nat, env) as int)
                                <= (u64::MAX as int)
                        implies ({
                            let v = spec_eval_node(nodes@, r4_n as nat, env);
                            let sb = spec_eval_node(nodes@, stack_base as nat, env);
                            let sl = spec_eval_node(nodes@, stack_len as nat, env);
                            sb <= v && (v as int) <= (sb as int) + (sl as int)
                        }) by {
                            lemma_eval_addr_val_node(nodes@, num_vars as int, r4_n as nat, Some(b0), None, scale, disp, mask, env);
                            lemma_eval_const_node(nodes@, stack_len as nat, sl_c, env);
                            let sb = spec_eval_node(nodes@, stack_base as nat, env);
                            let raw = sb.wrapping_add(0u64).wrapping_add(disp);
                            assert((raw & u64::MAX) == raw) by (bit_vector);
                        };
                    }
                    return true;
                }
            }
            let mut si: usize = 0;
            while si < steps.len()
                invariant
                    0 <= si <= steps@.len(),
                    spec_nodes_wf(nodes@, num_vars as int),
                    (stack_base as int) < nodes@.len(),
                    (stack_len as int) < nodes@.len(),
                    (r4_n as int) < nodes@.len(),
                    nodes@[r4_n as int] == (SymNode::AddrVal { base: Some(b0), index: None, scale, disp, mask }),
                    b0 == stack_base,
                    mask == u64::MAX,
                decreases steps@.len() - si,
            {
                if let Constraint::Ule { a, b } = steps[si].out {
                    if b == stack_len && (a as usize) < nodes.len() {
                        if let SymNode::Const(ca) = nodes[a as usize] {
                            if disp <= ca {
                                proof {
                                    assert forall|env: PubEnv|
                                        spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                        && (spec_eval_node(nodes@, stack_base as nat, env) as int)
                                            + (spec_eval_node(nodes@, stack_len as nat, env) as int)
                                            <= (u64::MAX as int)
                                    implies ({
                                        let v = spec_eval_node(nodes@, r4_n as nat, env);
                                        let sb = spec_eval_node(nodes@, stack_base as nat, env);
                                        let sl = spec_eval_node(nodes@, stack_len as nat, env);
                                        sb <= v && (v as int) <= (sb as int) + (sl as int)
                                    }) by {
                                        assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                                        lemma_eval_addr_val_node(nodes@, num_vars as int, r4_n as nat, Some(b0), None, scale, disp, mask, env);
                                        lemma_eval_const_node(nodes@, a as nat, ca, env);
                                        let sb = spec_eval_node(nodes@, stack_base as nat, env);
                                        let raw = sb.wrapping_add(0u64).wrapping_add(disp);
                                        assert((raw & u64::MAX) == raw) by (bit_vector);
                                    };
                                }
                                return true;
                            }
                        }
                    }
                }
                si += 1;
            }
        }
    }
    // Fast path 2b: `stack_base == AddrVal(Some(r4_n), None, _, -d, MAX)` and `stack_len == Const(sl_c)`
    // with `d <= sl_c`: since `sb + sl_c <= u64::MAX` (< 2^64), underflow `r4_n < d` would give
    // `sb = 2^64 + r4_n - d >= 2^64 - sl_c`, hence `sb + sl_c >= 2^64`, contradiction!
    // Therefore `r4_n >= d`, `sb = r4_n - d <= r4_n`, and `r4_n = sb + d <= sb + sl_c` AUTOMATICALLY!
    if let SymNode::AddrVal { base: Some(b0), index: None, scale, disp, mask } = nodes[stack_base as usize] {
        if b0 == r4_n && mask == u64::MAX {
            if let SymNode::Const(sl_c) = nodes[stack_len as usize] {
                let d: u64 = 0u64.wrapping_sub(disp);
                if d <= sl_c && disp == 0u64.wrapping_sub(d) {
                    proof {
                        assert forall|env: PubEnv|
                            spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                            && (spec_eval_node(nodes@, stack_base as nat, env) as int)
                                + (spec_eval_node(nodes@, stack_len as nat, env) as int)
                                <= (u64::MAX as int)
                        implies ({
                            let v = spec_eval_node(nodes@, r4_n as nat, env);
                            let sb = spec_eval_node(nodes@, stack_base as nat, env);
                            let sl = spec_eval_node(nodes@, stack_len as nat, env);
                            sb <= v && (v as int) <= (sb as int) + (sl as int)
                        }) by {
                            lemma_eval_addr_val_node(nodes@, num_vars as int, stack_base as nat, Some(b0), None, scale, disp, mask, env);
                            lemma_eval_const_node(nodes@, stack_len as nat, sl_c, env);
                            let v = spec_eval_node(nodes@, r4_n as nat, env);
                            let sb = spec_eval_node(nodes@, stack_base as nat, env);
                            let raw = v.wrapping_add(0u64).wrapping_add(disp);
                            assert((raw & u64::MAX) == raw && raw == v.wrapping_add(disp)) by (bit_vector)
                                requires raw == v.wrapping_add(0u64).wrapping_add(disp);
                            assert(sb == v.wrapping_add(disp));
                            assert(sb <= v && (v as int) <= (sb as int) + (sl_c as int)) by (bit_vector)
                                requires
                                    sb == v.wrapping_add(disp),
                                    d == 0u64.wrapping_sub(disp),
                                    d <= sl_c,
                                    (sb as int) + (sl_c as int) <= (u64::MAX as int);
                        };
                    }
                    return true;
                }
            }
        }
    }
    // Fast path 3: `r4_n == Const(c)`, `stack_base == Const(sb_c)`, `stack_len == Const(sl_c)`.
    if let (SymNode::Const(c), SymNode::Const(sb_c), SymNode::Const(sl_c)) = (
        nodes[r4_n as usize],
        nodes[stack_base as usize],
        nodes[stack_len as usize],
    ) {
        if sb_c <= c && (c as u128) <= (sb_c as u128) + (sl_c as u128) {
            proof {
                assert forall|env: PubEnv|
                    spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                    && (spec_eval_node(nodes@, stack_base as nat, env) as int)
                        + (spec_eval_node(nodes@, stack_len as nat, env) as int)
                        <= (u64::MAX as int)
                implies ({
                    let v = spec_eval_node(nodes@, r4_n as nat, env);
                    let sb = spec_eval_node(nodes@, stack_base as nat, env);
                    let sl = spec_eval_node(nodes@, stack_len as nat, env);
                    sb <= v && (v as int) <= (sb as int) + (sl as int)
                }) by {
                    lemma_eval_const_node(nodes@, r4_n as nat, c, env);
                    lemma_eval_const_node(nodes@, stack_base as nat, sb_c, env);
                    lemma_eval_const_node(nodes@, stack_len as nat, sl_c, env);
                };
            }
            return true;
        }
    }
    // General path 4: `steps` proves `Ule(stack_base, r4_n)` AND `Ule(r4_n, end_n)` where `end_n`
    // evaluates to `<= stack_base + stack_len` (no wrap since `sb + sl <= u64::MAX`).
    if steps_has_ule(steps, stack_base, r4_n) {
        let mut si: usize = 0;
        while si < steps.len()
            invariant
                0 <= si <= steps@.len(),
                spec_nodes_wf(nodes@, num_vars as int),
                (stack_base as int) < nodes@.len(),
                (stack_len as int) < nodes@.len(),
                (r4_n as int) < nodes@.len(),
                exists|j: int| 0 <= j < steps@.len() && (#[trigger] steps@[j]).out == (Constraint::Ule { a: stack_base, b: r4_n }),
            decreases steps@.len() - si,
        {
            if let Constraint::Ule { a, b: end_n } = steps[si].out {
                if a == r4_n && (end_n as usize) < nodes.len() {
                    let is_end = match nodes[end_n as usize] {
                        SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: xa, b: xb, cf_in: AbsFlagPub::Const(false) } =>
                            (xa == stack_base && xb == stack_len) || (xa == stack_len && xb == stack_base),
                        SymNode::AddrVal { base: Some(b0), index: None, scale: _, disp, mask } => {
                            if b0 == stack_base && mask == u64::MAX {
                                match nodes[stack_len as usize] {
                                    SymNode::Const(sl_c) => disp <= sl_c,
                                    _ => false,
                                }
                            } else {
                                false
                            }
                        }
                        SymNode::Const(ce) => match (nodes[stack_base as usize], nodes[stack_len as usize]) {
                            (SymNode::Const(sb_c), SymNode::Const(sl_c)) => (ce as u128) <= (sb_c as u128) + (sl_c as u128),
                            _ => false,
                        },
                        _ => false,
                    };
                    if is_end {
                        proof {
                            let j = choose|j: int| 0 <= j < steps@.len() && (#[trigger] steps@[j]).out == (Constraint::Ule { a: stack_base, b: r4_n });
                            assert forall|env: PubEnv|
                                spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                                && (spec_eval_node(nodes@, stack_base as nat, env) as int)
                                    + (spec_eval_node(nodes@, stack_len as nat, env) as int)
                                    <= (u64::MAX as int)
                            implies ({
                                let v = spec_eval_node(nodes@, r4_n as nat, env);
                                let sb = spec_eval_node(nodes@, stack_base as nat, env);
                                let sl = spec_eval_node(nodes@, stack_len as nat, env);
                                sb <= v && (v as int) <= (sb as int) + (sl as int)
                            }) by {
                                assert(spec_eval_constraint(nodes@, steps@[j].out, env));
                                assert(spec_eval_constraint(nodes@, steps@[si as int].out, env));
                                match nodes@[end_n as int] {
                                    SymNode::AluVal { bin_op: AluOp::Add, w: Width::W64, a: xa, b: xb, cf_in: AbsFlagPub::Const(false) } => {
                                        lemma_eval_alu_val_node(nodes@, num_vars as int, end_n as nat, AluOp::Add, Width::W64, xa, xb, false, env);
                                        lemma_eval_add_w64(spec_eval_node(nodes@, xa as nat, env), spec_eval_node(nodes@, xb as nat, env));
                                    }
                                    SymNode::AddrVal { base: Some(b0), index: None, scale, disp, mask } => {
                                        lemma_eval_addr_val_node(nodes@, num_vars as int, end_n as nat, Some(b0), None, scale, disp, mask, env);
                                        if let SymNode::Const(sl_c) = nodes@[stack_len as int] {
                                            lemma_eval_const_node(nodes@, stack_len as nat, sl_c, env);
                                        }
                                        let sb = spec_eval_node(nodes@, stack_base as nat, env);
                                        let raw = sb.wrapping_add(0u64).wrapping_add(disp);
                                        assert((raw & u64::MAX) == raw) by (bit_vector);
                                    }
                                    SymNode::Const(ce) => {
                                        lemma_eval_const_node(nodes@, end_n as nat, ce, env);
                                        if let (SymNode::Const(sb_c), SymNode::Const(sl_c)) = (nodes@[stack_base as int], nodes@[stack_len as int]) {
                                            lemma_eval_const_node(nodes@, stack_base as nat, sb_c, env);
                                            lemma_eval_const_node(nodes@, stack_len as nat, sl_c, env);
                                        }
                                    }
                                    _ => {}
                                }
                            };
                        }
                        return true;
                    }
                }
            }
            si += 1;
        }
    }
    false
}

/// Checks `spec_sym_rsp_bounded_by_region` for symbolic register bank `regs`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn check_sym_rsp_in_stack_region(
    nodes: &[SymNode],
    num_vars: u16,
    steps: &[VerifiedStep],
    stack_base: u16,
    stack_len: u16,
    regs: &[AbsByte; 128],
) -> (ok: bool)
    requires
        spec_nodes_wf(nodes@, num_vars as int),
        spec_abs_regs_wf(regs@, nodes@.len() as int),
        (stack_base as int) < nodes@.len(),
        (stack_len as int) < nodes@.len(),
    ensures
        ok ==> spec_sym_rsp_bounded_by_region(nodes@, steps@, stack_base, stack_len, regs@),
{
    if let (
        AbsByte::Const(b0),
        AbsByte::Const(b1),
        AbsByte::Const(b2),
        AbsByte::Const(b3),
        AbsByte::Const(b4),
        AbsByte::Const(b5),
        AbsByte::Const(b6),
        AbsByte::Const(b7),
    ) = (
        regs[32], regs[33], regs[34], regs[35], regs[36], regs[37], regs[38], regs[39],
    ) {
        let c: u64 = (b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64);
        if let (SymNode::Const(sb_c), SymNode::Const(sl_c)) =
            (nodes[stack_base as usize], nodes[stack_len as usize])
        {
            if sb_c <= c && (c as u128) <= (sb_c as u128) + (sl_c as u128) {
                proof {
                    assert forall|env: PubEnv, param_env: Seq<u8>, s_regs: Seq<u8>|
                        s_regs.len() == 128
                        && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
                        && (spec_eval_node(nodes@, stack_base as nat, env) as int)
                            + (spec_eval_node(nodes@, stack_len as nat, env) as int)
                            <= (u64::MAX as int)
                        && #[trigger] spec_rsp_bytes_match(nodes@, regs@, env, param_env, s_regs)
                    implies ({
                        let rsp = spec_read_reg_concrete(s_regs, 4u8, Width::W64, true);
                        let sb = spec_eval_node(nodes@, stack_base as nat, env);
                        let sl = spec_eval_node(nodes@, stack_len as nat, env);
                        sb <= rsp && (rsp as int) <= (sb as int) + (sl as int)
                    }) by {
                        reveal(spec_read_reg_concrete);
                        lemma_eval_const_node(nodes@, stack_base as nat, sb_c, env);
                        lemma_eval_const_node(nodes@, stack_len as nat, sl_c, env);
                        assert(sec_byte_matches(spec_instantiate_byte(nodes@, regs@[32 + 0int], env), param_env, s_regs[32 + 0int]));
                        assert(sec_byte_matches(spec_instantiate_byte(nodes@, regs@[32 + 1int], env), param_env, s_regs[32 + 1int]));
                        assert(sec_byte_matches(spec_instantiate_byte(nodes@, regs@[32 + 2int], env), param_env, s_regs[32 + 2int]));
                        assert(sec_byte_matches(spec_instantiate_byte(nodes@, regs@[32 + 3int], env), param_env, s_regs[32 + 3int]));
                        assert(sec_byte_matches(spec_instantiate_byte(nodes@, regs@[32 + 4int], env), param_env, s_regs[32 + 4int]));
                        assert(sec_byte_matches(spec_instantiate_byte(nodes@, regs@[32 + 5int], env), param_env, s_regs[32 + 5int]));
                        assert(sec_byte_matches(spec_instantiate_byte(nodes@, regs@[32 + 6int], env), param_env, s_regs[32 + 6int]));
                        assert(sec_byte_matches(spec_instantiate_byte(nodes@, regs@[32 + 7int], env), param_env, s_regs[32 + 7int]));
                        let rsp_val = spec_read_reg_concrete(s_regs, 4u8, Width::W64, true);
                        assert(rsp_val == c) by (bit_vector)
                            requires
                                c == (b0 as u64)
                                    | ((b1 as u64) << 8u64)
                                    | ((b2 as u64) << 16u64)
                                    | ((b3 as u64) << 24u64)
                                    | ((b4 as u64) << 32u64)
                                    | ((b5 as u64) << 40u64)
                                    | ((b6 as u64) << 48u64)
                                    | ((b7 as u64) << 56u64),
                                rsp_val
                                    == (b0 as u64)
                                    | ((b1 as u64) << 8u64)
                                    | ((b2 as u64) << 16u64)
                                    | ((b3 as u64) << 24u64)
                                    | ((b4 as u64) << 32u64)
                                    | ((b5 as u64) << 40u64)
                                    | ((b6 as u64) << 48u64)
                                    | ((b7 as u64) << 56u64);
                    };
                }
                return true;
            }
        }
        return false;
    }

    let r4_n = match regs[32] {
        AbsByte::PubExpr { node, byte_idx: 0u8 } => node,
        _ => return false,
    };
    proof {
        assert(spec_abs_byte_wf(regs@[32], nodes@.len() as int));
    }
    let mut k: usize = 1;
    while k < 8
        invariant
            1 <= k <= 8,
            (r4_n as int) < nodes@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] regs@[32 + j] == (AbsByte::PubExpr { node: r4_n, byte_idx: j as u8 }),
        decreases 8 - k,
    {
        match regs[32 + k] {
            AbsByte::PubExpr { node, byte_idx } => {
                if node != r4_n || (byte_idx as usize) != k {
                    return false;
                }
            }
            _ => return false,
        }
        k += 1;
    }
    if !check_node_in_stack_bounds(nodes, num_vars, steps, stack_base, stack_len, r4_n) {
        return false;
    }
    proof {
        assert forall|env: PubEnv, param_env: Seq<u8>, s_regs: Seq<u8>|
            s_regs.len() == 128
            && spec_steps_hold_prefix(nodes@, steps@, steps@.len() as int, env)
            && (spec_eval_node(nodes@, stack_base as nat, env) as int)
                + (spec_eval_node(nodes@, stack_len as nat, env) as int)
                <= (u64::MAX as int)
            && #[trigger] spec_rsp_bytes_match(nodes@, regs@, env, param_env, s_regs)
        implies ({
            let rsp = spec_read_reg_concrete(s_regs, 4u8, Width::W64, true);
            let sb = spec_eval_node(nodes@, stack_base as nat, env);
            let sl = spec_eval_node(nodes@, stack_len as nat, env);
            sb <= rsp && (rsp as int) <= (sb as int) + (sl as int)
        }) by {
            let v = spec_eval_node(nodes@, r4_n as nat, env);
            lemma_rsp_matches_pub_node(nodes@, regs@, env, param_env, s_regs, r4_n);
            assert(spec_read_reg_concrete(s_regs, 4u8, Width::W64, true) == v);
        };
    }
    true
}

/// Prefix safety invariant for the first `lim` non-terminator steps of `block` in `func`.
pub open spec fn spec_m2_block_prefix_safe(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    lim: nat,
) -> bool {
    forall|env: PubEnv, param_env: Seq<u8>, ext_tape: Seq<ExtStepInput>, s: SpecConcreteState, t: nat|
        #![trigger rel_matches(spec_block_entry_rel(func, block, env), param_env, s),
                   spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t)]
        t <= lim
            && env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && (spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env) as int)
                + (spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env) as int)
                <= (u64::MAX as int)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env, s)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s)
        ==> ({
            let tr_t = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).unwrap();
            let sb = spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env);
            let sl = spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env);
            let rsp_t = spec_read_reg_concrete(tr_t.final_state.regs, 4u8, Width::W64, true);
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some()
                && spec_block_inst_rip(code, code_base, block.entry_core.rip, t) == Some(tr_t.final_state.rip)
                && sb <= rsp_t
                && (rsp_t as int) <= (sb as int) + (sl as int)
        })
}

/// Prefix safety invariant for a `uses_simd == true` leaf block (matches `spec_eff_m3_block_entry_rel`).
pub open spec fn spec_m2_simd_block_prefix_safe(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    bi: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    lim: nat,
) -> bool {
    forall|env: PubEnv, param_env: Seq<u8>, ext_tape: Seq<ExtStepInput>, s: SpecConcreteState, t: nat|
        #![trigger rel_matches(spec_eff_m3_block_entry_rel(func, block, None, bi, env), param_env, s),
                   spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t)]
        t <= lim
            && env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && (spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env) as int)
                + (spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env) as int)
                <= (u64::MAX as int)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, None, bi, env), param_env, s)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s)
        ==> ({
            let tr_t = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).unwrap();
            let sb = spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env);
            let sl = spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env);
            let rsp_t = spec_read_reg_concrete(tr_t.final_state.regs, 4u8, Width::W64, true);
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some()
                && spec_block_inst_rip(code, code_base, block.entry_core.rip, t) == Some(tr_t.final_state.rip)
                && sb <= rsp_t
                && (rsp_t as int) <= (sb as int) + (sl as int)
        })
}

/// Pure semantic M2 per-block safety invariant:
/// - Every instruction index `0 <= k <= block.inst_hints.len()` decodes cleanly (establishing
///   `spec_cert_listed_inst_boundary` for every instruction in the block including entry & terminator).
/// - If `block.term` is `BlockTermCert::Hlt(_)`, the terminator instruction at `k = inst_hints.len()`
///   is `X86Inst::Hlt`.
/// - For any concrete state `s` matching `spec_block_entry_rel(func, block, env)` and any prefix
///   `0 <= t <= block.inst_hints.len()`, `tr_t.final_state.rip == spec_block_inst_rip(..., t)` and
///   `tr_t.final_state.rsp` stays inside `[func.regions[0].base, func.regions[0].base + func.regions[0].len]`.
pub open spec fn spec_m2_block_safety(
    bundle: CertBundle<'_>,
    fi: int,
    bi: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
) -> bool {
    spec_m2_block_safety_funcs(bundle.funcs@, fi, bi, code, code_base, rdata_base, rdata)
}

pub open spec fn spec_m2_block_safety_funcs(
    funcs: Seq<FuncCert<'_>>,
    fi: int,
    bi: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
) -> bool {
    let func = funcs[fi];
    let block = func.blocks@[bi];
    let nh: nat = block.inst_hints@.len();
    func.regions@.len() >= 1
        && (block.nodes@.len() > func.regions@[0].base_node as int)
        && (block.nodes@.len() > func.regions@[0].len_node as int)
        && (forall|k: nat| k <= nh ==>
            match #[trigger] spec_block_inst_rip(code, code_base, block.entry_core.rip, k) {
                Some(r) => spec_fetch_decode(code, code_base, r).is_some(),
                None => false,
            })
        && (matches!(block.term, BlockTermCert::Hlt(_)) ==>
            match spec_block_inst_rip(code, code_base, block.entry_core.rip, nh) {
                Some(r) => match spec_fetch_decode(code, code_base, r) {
                    Some((X86Inst::Hlt, _)) => true,
                    _ => false,
                },
                None => false,
            })
        && (if func.uses_simd {
            spec_m2_simd_block_prefix_safe(func, block, bi, code, code_base, rdata_base, rdata, nh)
        } else {
            spec_m2_block_prefix_safe(func, block, code, code_base, rdata_base, rdata, nh)
        })
}

/// Evaluates `func.regions[0].base_node` and `len_node` identically under `block.nodes`/`func.func_nodes`
/// and any `env_cur` agreeing with `env` on `0..func.num_func_vars`.
pub(crate) proof fn lemma_stack_region_nodes_agree(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    env_cur: PubEnv,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        func.regions@.len() >= 1,
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env_cur, env),
    ensures
        spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env_cur)
            == spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env),
        spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env_cur)
            == spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env),
        spec_eval_node(block.nodes@, func.regions@[0].base_node as nat, env)
            == spec_eval_node(func.func_nodes@, func.regions@[0].base_node as nat, env),
        spec_eval_node(block.nodes@, func.regions@[0].len_node as nat, env)
            == spec_eval_node(func.func_nodes@, func.regions@[0].len_node as nat, env),
{
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    assert(spec_region_wf(func.regions@[0], func.entry_func_node_len as int));
    let sb = func.regions@[0].base_node as nat;
    let sl = func.regions@[0].len_node as nat;
    assert(entry_fn =~= block.nodes@.subrange(0, func.entry_func_node_len as int));
    lemma_eval_node_prefix(entry_fn, block.nodes@, sb, env);
    lemma_eval_node_prefix(entry_fn, block.nodes@, sb, env_cur);
    lemma_eval_node_prefix(entry_fn, func.func_nodes@, sb, env);
    lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, sb, env_cur, env);
    lemma_eval_node_prefix(entry_fn, block.nodes@, sl, env);
    lemma_eval_node_prefix(entry_fn, block.nodes@, sl, env_cur);
    lemma_eval_node_prefix(entry_fn, func.func_nodes@, sl, env);
    lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, sl, env_cur, env);
}

/// Pure helper lemma: extends `spec_m2_block_prefix_safe` by one step (`idx -> idx + 1`)
/// using `spec_block_hints_inv(..., idx + 1)` and `spec_sym_rsp_bounded_by_region`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_m2_extend_prefix_safe(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    post_ovs: Seq<TrackedMemByte>,
    idx: nat,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        func.regions@.len() >= 1,
        (func.regions@[0].base_node as int) < block.nodes@.len(),
        (func.regions@[0].len_node as int) < block.nodes@.len(),
        forall|env: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, env)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env),
        spec_block_inst_rip(code, code_base, block.entry_core.rip, idx + 1) == Some(core.rip),
        spec_sym_rsp_bounded_by_region(
            block.nodes@, block.steps@, func.regions@[0].base_node, func.regions@[0].len_node, core.regs@,
        ),
        spec_m3_block_hints_inv(func, block, None, code, code_base, Seq::empty(), rdata_base, rdata, core, post_ovs, Seq::empty(), 0u64, idx + 1, single_trace),
        spec_m2_block_prefix_safe(func, block, code, code_base, rdata_base, rdata, idx),
    ensures
        spec_m2_block_prefix_safe(func, block, code, code_base, rdata_base, rdata, idx + 1),
{
    let stack_base = func.regions@[0].base_node;
    let stack_len = func.regions@[0].len_node;
    assert forall|env: PubEnv, param_env: Seq<u8>, ext_tape: Seq<ExtStepInput>, s: SpecConcreteState, t: nat|
        #![trigger rel_matches(spec_block_entry_rel(func, block, env), param_env, s),
                   spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t)]
        t <= idx + 1
            && env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && (spec_eval_node(block.nodes@, stack_base as nat, env) as int)
                + (spec_eval_node(block.nodes@, stack_len as nat, env) as int)
                <= (u64::MAX as int)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env, s)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s)
        implies ({
            let tr_t = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).unwrap();
            let sb = spec_eval_node(block.nodes@, stack_base as nat, env);
            let sl = spec_eval_node(block.nodes@, stack_len as nat, env);
            let rsp_t = spec_read_reg_concrete(tr_t.final_state.regs, 4u8, Width::W64, true);
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some()
                && spec_block_inst_rip(code, code_base, block.entry_core.rip, t) == Some(tr_t.final_state.rip)
                && sb <= rsp_t
                && (rsp_t as int) <= (sb as int) + (sl as int)
        })
    by {
        assert(spec_eff_m3_block_opt_entry_rel(func, block, None, env) == spec_block_entry_rel(func, block, env));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env, s));
        if t <= idx {
            assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some());
        } else {
            assert(t == idx + 1);
            assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx + 1).is_some());
            let s_next = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, idx + 1).unwrap().final_state;
            let env_next = choose|env_next: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, core, post_ovs, Seq::empty(), env, env_next, param_env, param_env, s_next, s_next,
            );
            lemma_stack_region_nodes_agree(func, block, rdata_base, rdata, env, env_next);
            assert(spec_env_rdata_ok(rdata_base, rdata, env_next));
            assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_next));
            assert(spec_rsp_bytes_match(block.nodes@, core.regs@, env_next, param_env, s_next.regs)) by {
                let rel_next = spec_instantiate_rel(
                    block.nodes@, func.regions@, core.regs@, core.flags, core.rip, post_ovs, env_next,
                );
                assert forall|j: int| 0 <= j < 8 implies
                    #[trigger] sec_byte_matches(spec_instantiate_byte(block.nodes@, core.regs@[32 + j], env_next), param_env, s_next.regs[32 + j])
                by {
                    assert(0 <= 32 + j < 128);
                    assert(rel_next.regs[32 + j] == spec_instantiate_byte(block.nodes@, core.regs@[32 + j], env_next));
                    assert(sec_byte_matches(rel_next.regs[32 + j], param_env, s_next.regs[32 + j]));
                };
            };
            assert(s_next.rip == core.rip);
        }
    };
}

/// Pure helper lemma: establishes `spec_m2_block_prefix_safe(..., 0)` from entry RSP check.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_m2_zero_prefix_safe(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        func.regions@.len() >= 1,
        (func.regions@[0].base_node as int) < block.nodes@.len(),
        (func.regions@[0].len_node as int) < block.nodes@.len(),
        forall|env: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, env)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env),
        spec_sym_rsp_bounded_by_region(
            block.nodes@, block.steps@, func.regions@[0].base_node, func.regions@[0].len_node, block.entry_core.regs@,
        ),
        spec_m3_block_hints_inv(func, block, None, code, code_base, Seq::empty(), rdata_base, rdata, block.entry_core, block.entry_overrides@, Seq::empty(), 0u64, 0, single_trace),
    ensures
        spec_m2_block_prefix_safe(func, block, code, code_base, rdata_base, rdata, 0),
{
    let stack_base = func.regions@[0].base_node;
    let stack_len = func.regions@[0].len_node;
    assert forall|env: PubEnv, param_env: Seq<u8>, ext_tape: Seq<ExtStepInput>, s: SpecConcreteState, t: nat|
        #![trigger rel_matches(spec_block_entry_rel(func, block, env), param_env, s),
                   spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t)]
        t <= 0
            && env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && (spec_eval_node(block.nodes@, stack_base as nat, env) as int)
                + (spec_eval_node(block.nodes@, stack_len as nat, env) as int)
                <= (u64::MAX as int)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env, s)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s)
        implies ({
            let tr_t = spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).unwrap();
            let sb = spec_eval_node(block.nodes@, stack_base as nat, env);
            let sl = spec_eval_node(block.nodes@, stack_len as nat, env);
            let rsp_t = spec_read_reg_concrete(tr_t.final_state.regs, 4u8, Width::W64, true);
            spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, t).is_some()
                && spec_block_inst_rip(code, code_base, block.entry_core.rip, t) == Some(tr_t.final_state.rip)
                && sb <= rsp_t
                && (rsp_t as int) <= (sb as int) + (sl as int)
        })
    by {
        assert(t == 0);
        assert(spec_eff_m3_block_opt_entry_rel(func, block, None, env) == spec_block_entry_rel(func, block, env));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env, s));
        assert(spec_exec_concrete_steps(code, code_base, Seq::empty(), ext_tape, s, 0).is_some());
        let env_cur = choose|env_cur: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, block.entry_core, block.entry_overrides@, Seq::empty(),
            env, env_cur, param_env, param_env, s, s,
        );
        lemma_stack_region_nodes_agree(func, block, rdata_base, rdata, env, env_cur);
        assert(spec_env_rdata_ok(rdata_base, rdata, env_cur));
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur));
        assert(spec_rsp_bytes_match(block.nodes@, block.entry_core.regs@, env_cur, param_env, s.regs)) by {
            let rel_cur = spec_instantiate_rel(
                block.nodes@, func.regions@, block.entry_core.regs@, block.entry_core.flags,
                block.entry_core.rip, block.entry_overrides@, env_cur,
            );
            assert forall|j: int| 0 <= j < 8 implies
                #[trigger] sec_byte_matches(spec_instantiate_byte(block.nodes@, block.entry_core.regs@[32 + j], env_cur), param_env, s.regs[32 + j])
            by {
                assert(0 <= 32 + j < 128);
                assert(rel_cur.regs[32 + j] == spec_instantiate_byte(block.nodes@, block.entry_core.regs@[32 + j], env_cur));
                assert(sec_byte_matches(rel_cur.regs[32 + j], param_env, s.regs[32 + j]));
            };
        };
    };
}

/// Verifies a single basic block certificate (`BlockCert`) and proves `spec_block_local_sound_mode`.

// ============================================================================
// 1. Sequence, `rps`-Aware Concrete Execution & Permission-Framing Helpers
// ============================================================================

pub(crate) proof fn lemma_seq_common_prefix_cancel<T>(p: Seq<T>, a: Seq<T>, b: Seq<T>)
    requires
        p.add(a) == p.add(b),
    ensures
        a == b,
{
    let n = p.len();
    let pa = p.add(a);
    let pb = p.add(b);
    assert(pa.len() == n + a.len() && pb.len() == n + b.len());
    assert(pa.len() == pb.len());
    assert(a.len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
        assert(pa[n + i] == a[i]);
        assert(pb[n + i] == b[i]);
    };
    assert(a =~= b);
}

pub(crate) proof fn lemma_seq_same_len_prefix_eq<T>(
    a1: Seq<T>,
    a2: Seq<T>,
    b1: Seq<T>,
    b2: Seq<T>,
)
    requires
        a1.len() == a2.len(),
        a1.add(b1) == a2.add(b2),
    ensures
        a1 == a2,
        b1 == b2,
{
    let n = a1.len();
    let c1 = a1.add(b1);
    let c2 = a2.add(b2);
    assert(c1.len() == c2.len());
    assert forall|i: int| 0 <= i < n implies #[trigger] a1[i] == a2[i] by {
        assert(c1[i] == a1[i]);
        assert(c2[i] == a2[i]);
    };
    assert(a1 =~= a2);
    assert forall|j: int| 0 <= j < b1.len() implies #[trigger] b1[j] == b2[j] by {
        assert(c1[n + j] == b1[j]);
        assert(c2[n + j] == b2[j]);
    };
    assert(b1 =~= b2);
}


#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(crate) proof fn lemma_m3_isr_frame_inv_preserved_steps(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    m3_block_opt: Option<M3BlockCert<'_>>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env: PubEnv,
    env2: PubEnv,
    param_env: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    dma_writes: Seq<(u64, u8)>,
    s: SpecConcreteState,
    k: nat,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        env.vars.len() >= (block.num_entry_vars as nat),
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env2, env),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env),
        rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env, s),
        spec_expected_irq_matches(func, s),
        spec_isr_frame_inv_holds(func, env, s),
        spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, k).is_some(),
    ensures
        ({
            let s_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, k).unwrap().final_state;
            let s_dma = spec_apply_dma(s_k, dma_writes);
            spec_expected_irq_matches(func, s_k)
                && spec_expected_irq_matches(func, s_dma)
                && spec_isr_frame_inv_holds(func, env2, s_k)
                && spec_isr_frame_inv_holds(func, env2, s_dma)
        }),
{
    assert(spec_perm_substate(s, s));
    lemma_exec_steps_perm_frame(code, code_base, rps, ext_tape, s, s, k);
    let s_k = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s, k).unwrap().final_state;
    let s_dma = spec_apply_dma(s_k, dma_writes);
    if let Some(fr) = func.isr_frame_region {
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        let f_reg = func.regions@[fr as int];
        assert(spec_region_wf(f_reg, func.entry_func_node_len as int));
        lemma_eval_node_prefix(entry_fn, func.func_nodes@, f_reg.base_node as nat, env);
        lemma_eval_node_prefix(entry_fn, func.func_nodes@, f_reg.base_node as nat, env2);
        lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, f_reg.base_node as nat, env2, env);
        lemma_eval_node_prefix(entry_fn, block.nodes@, f_reg.base_node as nat, env);
        assert(block.nodes@[f_reg.len_node as int] == func.func_nodes@[f_reg.len_node as int]);
        lemma_eval_const_node(block.nodes@, f_reg.len_node as nat, 40u64, env);
        let rbase = spec_region_base(func.func_nodes@, f_reg, env);
        assert(spec_region_base(func.func_nodes@, f_reg, env2) == rbase);
        assert(spec_region_base(block.nodes@, f_reg, env) == rbase);
        assert(spec_region_len(block.nodes@, f_reg, env) == 40u64);
        let rel_b = spec_block_entry_rel(func, block, env);
        let rel_w = spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env);
        lemma_with_pub_ranges_subsumes_base(block.nodes@, func.regions@, match m3_block_opt { Some(mb) => mb.entry_pub_ranges@, None => Seq::empty() }, env, rel_b);
        lemma_rel_subsumes_matches(rel_b, rel_w, param_env, s);
        assert forall|j: int| 0 <= j < 8 implies (
            #[trigger] s_k.mem[((rbase + 16) as u64 + j) as u64] == s.mem[((rbase + 16) as u64 + j) as u64]
            && s_dma.mem[((rbase + 16) as u64 + j) as u64] == s.mem[((rbase + 16) as u64 + j) as u64]
        ) by {
            let a: u64 = ((rbase + 16) as u64 + j) as u64;
            lemma_all_u64_contains(a);
            assert(a == (rbase + (16 + j)) as u64);
            assert(spec_region_contains(rbase, 40u64, a));
            assert(spec_region_contains(
                spec_region_base(block.nodes@, func.regions@[fr as int], env),
                spec_region_len(block.nodes@, func.regions@[fr as int], env),
                a,
            ));
            assert(rel_b.mem_readable[a]);
            if rel_b.mem_writable[a] {
                let rw = choose|rw: int| 0 <= rw < func.regions@.len()
                    && spec_region_is_writable((#[trigger] func.regions@[rw]).kind)
                    && spec_region_contains(
                        spec_region_base(block.nodes@, func.regions@[rw], env),
                        spec_region_len(block.nodes@, func.regions@[rw], env),
                        a,
                    );
                assert(rw != (fr as int));
                assert(!spec_regions_may_overlap(f_reg.kind, func.regions@[rw].kind));
                assert(false);
            }
            if rel_b.mem_dma[a] {
                let rd = choose|rd: int| 0 <= rd < func.regions@.len()
                    && (#[trigger] func.regions@[rd]).is_dma
                    && spec_region_contains(
                        spec_region_base(block.nodes@, func.regions@[rd], env),
                        spec_region_len(block.nodes@, func.regions@[rd], env),
                        a,
                    );
                assert(spec_region_wf(func.regions@[rd], func.entry_func_node_len as int));
                assert(rd != (fr as int));
                assert(!spec_regions_may_overlap(f_reg.kind, func.regions@[rd].kind));
                assert(false);
            }
            assert(!s.mem_writable[a] && !s.mem_dma[a]);
            assert(!s_k.mem_dma[a]);
            lemma_apply_dma_preserves_non_dma(s_k.mem_dma, s_k.mem, dma_writes, a);
        };
        assert(((rbase + 16) as u64 + 0) as u64 == (rbase + 16) as u64);
        assert(s_k.mem[(rbase + 16) as u64] == s_k.mem[((rbase + 16) as u64 + 0) as u64]);
        assert(s_dma.mem[(rbase + 16) as u64] == s_dma.mem[((rbase + 16) as u64 + 0) as u64]);
        assert(s.mem[(rbase + 16) as u64] == s.mem[((rbase + 16) as u64 + 0) as u64]);
    }
}

proof fn lemma_m3_call_witness_env_prefix(
    func: FuncCert<'_>,
    m3_func: Option<M3FuncCert<'_>>,
    callee: FuncCert<'_>,
    m3_callee: Option<M3FuncCert<'_>>,
    rdata_base: u64,
    rdata: Seq<u8>,
    env_mid: PubEnv,
    entry_env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    caller_untouched: u64,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    env_cal: PubEnv,
)
    requires
        spec_env_agrees_func_prefix(func.num_func_vars as nat, env_mid, entry_env),
        spec_m3_call_witness_valid(
            func, m3_func, callee, m3_callee, rdata_base, rdata,
            env_mid, param_env1, param_env2, caller_untouched, s1_m, s2_m, env_cal,
        ),
    ensures
        spec_m3_call_witness_valid(
            func, m3_func, callee, m3_callee, rdata_base, rdata,
            entry_env, param_env1, param_env2, caller_untouched, s1_m, s2_m, env_cal,
        ),
{
}

// ============================================================================
// 2. M3 Mid-Block Invariants & Single-Step Lift Lemmas
// ============================================================================

/// M3 mid-block symbolic relation & invariant validity predicate.
pub open spec fn spec_m3_block_mid_env_valid(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    ovs: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    entry_env: PubEnv,
    env_cur: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_i: SpecConcreteState,
    s2_i: SpecConcreteState,
) -> bool {
    let rel_base = spec_instantiate_rel(
        block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env_cur,
    );
    let rel_w = spec_with_pub_ranges(block.nodes@, func.regions@, prs, env_cur, rel_base);
    env_cur.vars.len() == (block.num_vars as nat)
        && spec_pub_mem_matches_rdata(rdata_base, rdata, env_cur.pub_mem)
        && spec_env_agrees_func_prefix(func.num_func_vars as nat, env_cur, entry_env)
        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env_cur)
        && spec_all_constraints_hold(block.nodes@, block.assumptions@, env_cur)
        && spec_block_fresh_invs_ok(func, block, env_cur)
        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_cur)
        && rel_matches(rel_w, param_env1, s1_i)
        && rel_matches(rel_w, param_env2, s2_i)
        && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s1_i)
        && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_cur, s2_i)
}

/// Loop invariant for M3 basic-block non-terminator stepping `0..nh`.
pub open spec fn spec_m3_block_hints_inv(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    m3_block_opt: Option<M3BlockCert<'_>>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_prs: Seq<PubMemRange>,
    k_untouched: u64,
    nh: nat,
    single_trace: bool,
) -> bool {
    spec_untouched_mask_wf(k_untouched, func.regions@)
        && spec_mask_subset(k_untouched, match m3_block_opt { Some(mb) => mb.entry_untouched_regions, None => 0u64 })
        && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        ==> (
            // (1) Safe non-faulting execution up to `nh`.
            (forall|t: nat| t <= nh ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            // (2) Prefix release equality implies equal releases, suffixes, observations, and RIPs.
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= nh
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            // (3) Released agreement up to `nh` gives valid M3 mid-block environment & relation.
            && ({
                let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
                let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
                tr1_nh.released == tr2_nh.released
                    ==> (
                        spec_untouched_mem_holds(
                            block.nodes@, func.regions@, k_untouched, env, s1, tr1_nh.final_state,
                        )
                        && spec_untouched_mem_holds(
                            block.nodes@, func.regions@, k_untouched, env, s2, tr2_nh.final_state,
                        )
                        && (exists|env_cur: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                            func, block, rdata_base, rdata, k_core, k_ovs, k_prs,
                            env, env_cur, param_env1, param_env2, tr1_nh.final_state, tr2_nh.final_state,
                        ))
                    )
            })
        ))
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(crate) proof fn lemma_m3_block_hints_inv_zero(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    m3_block_opt: Option<M3BlockCert<'_>>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        match m3_block_opt { Some(mb) => spec_eff_m3_func_wf_block_part(func, block, mb, true), None => true },
    ensures
        spec_m3_block_hints_inv(
            func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
            block.entry_core, block.entry_overrides@, match m3_block_opt { Some(mb) => mb.entry_pub_ranges@, None => Seq::empty() },
            match m3_block_opt { Some(mb) => mb.entry_untouched_regions, None => 0u64 }, 0nat, single_trace,
        ),
{
    let entry_prs = match m3_block_opt { Some(mb) => mb.entry_pub_ranges@, None => Seq::empty() };
    let entry_u = match m3_block_opt { Some(mb) => mb.entry_untouched_regions, None => 0u64 };
    lemma_mask_subset_refl(entry_u);
    if m3_block_opt.is_none() {
        lemma_untouched_mask_wf_zero(func.regions@);
    }
    assert(spec_untouched_mask_wf(entry_u, func.regions@));
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let b_ent_nodes = block.nodes@.subrange(0, block.entry_node_len as int);
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 0nat)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
        implies (
            (forall|t: nat| t <= 0nat ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= 0nat
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 0nat).unwrap();
                let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, 0nat).unwrap();
                tr1_nh.released == tr2_nh.released
                    ==> (
                        spec_untouched_mem_holds(
                            block.nodes@, func.regions@, entry_u, env, s1, tr1_nh.final_state,
                        )
                        && spec_untouched_mem_holds(
                            block.nodes@, func.regions@, entry_u, env, s2, tr2_nh.final_state,
                        )
                        && (exists|env_cur: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                            func, block, rdata_base, rdata,
                            block.entry_core, block.entry_overrides@, entry_prs,
                            env, env_cur, param_env1, param_env2, tr1_nh.final_state, tr2_nh.final_state,
                        ))
                    )
            })
        )
    by {
        reveal_with_fuel(spec_exec_concrete_steps, 1);
        let rel_e = spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env);
        assert(rel_e.rip == block.entry_core.rip);
        assert(s1.rip == block.entry_core.rip && s2.rip == block.entry_core.rip);
        assert forall|t: nat| t <= 0nat implies (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ) by {
            assert(t == 0nat);
        };
        assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
            #![trigger
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
            ]
            t <= 0nat
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                    == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
            implies ({
                let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                tr1.released == tr2.released
                    && suf1 == suf2
                    && tr1.obs == tr2.obs
                    && tr1.final_state.rip == tr2.final_state.rip
            })
        by {
            assert(t == 0nat);
            let e_rv = Seq::<ReleasedValue>::empty();
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
            assert(tr1.final_state == s1 && tr2.final_state == s2);
            assert(tr1.obs == Seq::<SpecObs>::empty() && tr2.obs == Seq::<SpecObs>::empty());
            assert(tr1.released == e_rv && tr2.released == e_rv);
            assert(e_rv.add(suf1) =~= suf1);
            assert(e_rv.add(suf2) =~= suf2);
        };
        let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 0nat).unwrap();
        let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, 0nat).unwrap();
        assert(tr1_nh.final_state == s1 && tr2_nh.final_state == s2);
        assert(spec_untouched_mem_holds(
            block.nodes@, func.regions@, match m3_block_opt { Some(mb) => mb.entry_untouched_regions, None => 0u64 }, env, s1, tr1_nh.final_state,
        ));
        assert(spec_untouched_mem_holds(
            block.nodes@, func.regions@, match m3_block_opt { Some(mb) => mb.entry_untouched_regions, None => 0u64 }, env, s2, tr2_nh.final_state,
        ));
        lemma_canonical_fresh_vars_witness(func, block, rdata_base, rdata, env);
        let env0 = spec_canonical_block_env(func, block, env);
        lemma_regions_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, rdata_base, rdata, env0, env,
        );
        lemma_region_invs_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@,
            func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env0, env, s1,
        );
        lemma_region_invs_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@,
            func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env0, env, s2,
        );
        let rel_b0 = spec_block_entry_rel(func, block, env0);
        let rel_w0 = spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env0);
        let rel_w = spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.entry_node_len as int);
        lemma_regions_wf_monotone(func.regions@, block.entry_node_len as int, block.nodes@.len() as int);
        assert forall|a: u64| #[trigger] rel_w0.mem[a] == rel_w.mem[a] by {
            lemma_all_u64_contains(a);
            lemma_pub_ranges_prefix_env_eq(
                b_ent_nodes, block.num_entry_vars as nat, block.nodes@, block.nodes@,
                func.regions@, match m3_block_opt { Some(mb) => mb.entry_pub_ranges@, None => Seq::empty() }, env0, env, a,
            );
        };
        assert(rel_w0.mem =~= rel_w.mem);
        assert(rel_w0 == rel_w);
        assert(spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata,
            block.entry_core, block.entry_overrides@, entry_prs,
            env, env0, param_env1, param_env2, tr1_nh.final_state, tr2_nh.final_state,
        ));
    };
    assert(spec_m3_block_hints_inv(
        func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
        block.entry_core, block.entry_overrides@, entry_prs, entry_u, 0nat, single_trace,
    ));
}


pub open spec fn spec_m3_func_wf_block_part(func: FuncCert<'_>, block: BlockCert<'_>, m3_block: M3BlockCert<'_>) -> bool {
    spec_is_empty_m3_block(m3_block) || spec_eff_m3_func_wf_block_part(func, block, m3_block, true)
}

/// Applies external DMA writes `(s1_i, s2_i) -> (s1_dma, s2_dma)` while preserving `spec_m3_block_mid_env_valid`
/// and `PubMemRange` bytes (because `spec_pub_ranges_wf` excludes DMA regions, and no DMA `BufferRw` region may overlap).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m3_block_mid_apply_dma(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    core: SymCoreState,
    ovs: Seq<TrackedMemByte>,
    prs: Seq<PubMemRange>,
    entry_env: PubEnv,
    env_cur: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_i: SpecConcreteState,
    s2_i: SpecConcreteState,
    dma_writes: Seq<(u64, u8)>,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, ovs),
        spec_pub_ranges_wf(prs, func.regions@, block.nodes@.len() as int),
        spec_m3_block_mid_env_valid(func, block, rdata_base, rdata, core, ovs, prs, entry_env, env_cur, param_env1, param_env2, s1_i, s2_i),
    ensures
        ({
            let rel_cur = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env_cur);
            let env_dma = PubEnv {
                rw_pub_mem: spec_apply_dma_mem(rel_cur.mem_dma, env_cur.rw_pub_mem, dma_writes),
                ..env_cur
            };
            let s1_dma = spec_apply_dma(s1_i, dma_writes);
            let s2_dma = spec_apply_dma(s2_i, dma_writes);
            env_dma.vars == env_cur.vars
                && env_dma.pub_mem == env_cur.pub_mem
                && spec_m3_block_mid_env_valid(func, block, rdata_base, rdata, core, ovs, prs, entry_env, env_dma, param_env1, param_env2, s1_dma, s2_dma)
        }),
{
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let rel_cur = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env_cur);
    let rel_w_cur = spec_with_pub_ranges(block.nodes@, func.regions@, prs, env_cur, rel_cur);
    lemma_with_pub_ranges_subsumes_base(block.nodes@, func.regions@, prs, env_cur, rel_cur);
    lemma_rel_subsumes_matches(rel_cur, rel_w_cur, param_env1, s1_i);
    lemma_rel_subsumes_matches(rel_cur, rel_w_cur, param_env2, s2_i);
    lemma_overrides_default_compat_implies_no_dma(func.regions@, ovs);
    lemma_apply_dma_preserves_rel_and_invs(
        block.nodes@, func.regions@, func.region_invs@, func.func_nodes@, func.precond_steps@,
        rdata_base, rdata, core.regs@, core.flags, core.rip, ovs, env_cur,
        param_env1, param_env2, s1_i, s2_i, dma_writes,
    );
    let env_dma = PubEnv {
        rw_pub_mem: spec_apply_dma_mem(rel_cur.mem_dma, env_cur.rw_pub_mem, dma_writes),
        ..env_cur
    };
    let rel_dma = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, ovs, env_dma);
    let rel_w_dma = spec_with_pub_ranges(block.nodes@, func.regions@, prs, env_dma, rel_dma);
    let s1_dma = spec_apply_dma(s1_i, dma_writes);
    let s2_dma = spec_apply_dma(s2_i, dma_writes);
    lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), env_dma, env_cur);
    lemma_constraints_and_steps_same_sym(block.nodes@, block.assumptions@, Seq::empty(), env_dma, env_cur);
    assert forall|j: int| 0 <= j < block.fresh_vars@.len() implies ({
        let fv = (block.num_entry_vars as int) + j;
        match #[trigger] block.fresh_vars@[j] {
            FreshVarDecl::Unconstrained => true,
            FreshVarDecl::RegionInv { inv_idx, .. } =>
                spec_inv_value_ok(block.nodes@, func.regions@, func.region_invs@[inv_idx as int], env_dma, env_dma.vars[fv]),
        }
    }) by {
        let fv = (block.num_entry_vars as int) + j;
        if let FreshVarDecl::RegionInv { inv_idx, .. } = block.fresh_vars@[j] {
            lemma_fresh_var_decl_has_valid_inv(func, block, j as nat, 0, block.num_entry_assumptions as nat);
            let inv = func.region_invs@[inv_idx as int];
            assert(spec_region_inv_wf(inv, func.regions@, entry_fn, func.precond_steps@));
            if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                let treg = func.regions@[target_region as int];
                assert(spec_region_wf(treg, entry_fn.len() as int));
                lemma_eval_node_same_sym(block.nodes@, treg.base_node as nat, env_dma, env_cur);
                lemma_eval_node_same_sym(block.nodes@, treg.len_node as nat, env_dma, env_cur);
            }
            assert(spec_inv_value_ok(block.nodes@, func.regions@, inv, env_cur, env_cur.vars[fv]));
        }
    };
    assert forall|a: u64| #[trigger] rel_w_dma.mem_readable[a] implies (
        sec_byte_matches(rel_w_dma.mem[a], param_env1, s1_dma.mem[a])
        && sec_byte_matches(rel_w_dma.mem[a], param_env2, s2_dma.mem[a])
    ) by {
        lemma_all_u64_contains(a);
        reveal(spec_addr_in_pub_ranges);
        if prs.len() > 0 && rel_dma.mem[a] == SecByte::Secret && spec_addr_in_pub_ranges(block.nodes@, func.regions@, prs, env_dma, a) {
            let pj = choose|pj: int| 0 <= pj < prs.len() && spec_addr_in_pub_range(block.nodes@, func.regions@, #[trigger] prs[pj], env_dma, a);
            let pr = prs[pj];
            assert(spec_pub_range_wf(pr, func.regions@, block.nodes@.len() as int));
            let pr_reg = func.regions@[pr.region_idx as int];
            if rel_cur.mem_dma[a] {
                let rd = choose|rd: int| 0 <= rd < func.regions@.len()
                    && (#[trigger] func.regions@[rd]).is_dma
                    && spec_region_contains(
                        spec_region_base(block.nodes@, func.regions@[rd], env_cur),
                        spec_region_len(block.nodes@, func.regions@[rd], env_cur),
                        a,
                    );
                assert(spec_region_wf(pr_reg, block.nodes@.len() as int));
                assert(spec_region_wf(func.regions@[rd], block.nodes@.len() as int));
                assert(rd != (pr.region_idx as int));
                assert(!spec_regions_may_overlap(pr_reg.kind, func.regions@[rd].kind));
                lemma_eval_node_same_sym(block.nodes@, pr_reg.base_node as nat, env_dma, env_cur);
                lemma_eval_node_same_sym(block.nodes@, pr_reg.len_node as nat, env_dma, env_cur);
                assert(false);
            }
            lemma_apply_dma_preserves_non_dma(rel_cur.mem_dma, env_cur.rw_pub_mem, dma_writes, a);
            assert(env_dma.rw_pub_mem[a] == env_cur.rw_pub_mem[a]);
            lemma_scan_region_byte_rw_pointwise(block.nodes@, func.regions@, ovs, env_dma, env_cur, a, 0);
            lemma_addr_in_pub_ranges_same_sym(block.nodes@, func.regions@, prs, env_dma, env_cur, a);
            assert(rel_cur.mem[a] == SecByte::Secret);
            assert(rel_w_cur.mem_readable[a]);
            assert(rel_w_cur.mem[a] == SecByte::Public(env_cur.rw_pub_mem[a]));
            assert(!s1_i.mem_dma[a] && !s2_i.mem_dma[a]);
            lemma_apply_dma_preserves_non_dma(s1_i.mem_dma, s1_i.mem, dma_writes, a);
            lemma_apply_dma_preserves_non_dma(s2_i.mem_dma, s2_i.mem, dma_writes, a);
            assert(s1_dma.mem[a] == env_dma.rw_pub_mem[a]);
            assert(s2_dma.mem[a] == env_dma.rw_pub_mem[a]);
        } else {
            assert(rel_w_dma.mem[a] == rel_dma.mem[a]);
        }
    };
}

/// Updates an arbitrary slice `k = post_cur_var - pre_cur_var >= 0` of `FreshVarDecl::Unconstrained`
/// variables via `spec_bind_ext_vars_env`, preserving `spec_m3_block_mid_env_valid` and `rel_w` (with no `k <= 4` cap).
// (`lemma_m3_bind_unconstrained_vars` moved to `crate::m3_term` for reuse by B1 `rep` support.)

pub open spec fn spec_m3_releases_step_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    ovs: Seq<TrackedMemByte>,
    bctx: StepBlockCtx<'_>,
    pre_core: SymCoreState,
    rel_core: SymCoreState,
    pre_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    pre_cur_var: u16,
    rel_cur_var: u16,
    rps: Seq<ReleasePointSpec>,
    witnesses: Seq<ReleaseWitness>,
) -> bool {
    rel_core.flags == pre_core.flags
        && rel_core.rip == pre_core.rip
        && (pre_cur_var as int) <= (rel_cur_var as int)
        && (rel_cur_var as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
        && ((rel_cur_var > pre_cur_var) ==> (
            (bctx.num_entry_vars as int) <= (pre_cur_var as int)
            && (rel_cur_var as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && (forall|t: int| 0 <= t < ((rel_cur_var as int) - (pre_cur_var as int)) ==>
                #[trigger] bctx.fresh_vars@[(pre_cur_var as int) - (bctx.num_entry_vars as int) + t]
                    == FreshVarDecl::Unconstrained)
            && spec_state_var_bounds_ok(nodes, regions, pre_core, ovs, pre_cur_var)
            && spec_pub_ranges_var_bounds_ok(nodes, pre_prs, pre_cur_var)
        ))
        && (forall|s: SpecConcreteState|
            #[trigger] spec_release_reg_vals(rps, witnesses, s).len()
                == ((rel_cur_var as int) - (pre_cur_var as int)) as nat)
        && (forall|env_v: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger
                rel_matches(
                    spec_with_pub_ranges(
                        nodes, regions, pre_prs, env_v,
                        spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v),
                    ),
                    param_env1, s1,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes, regions, pre_prs, env_v,
                        spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v),
                    ),
                    param_env2, s2,
                )
            ]
            (spec_steps_hold_prefix(nodes, steps, steps.len() as int, env_v)
                && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_v)
                && env_v.vars.len() >= (rel_cur_var as nat)
                && s1.rip == pre_core.rip
                && s2.rip == pre_core.rip
                && (forall|t: int| 0 <= t < ((rel_cur_var as int) - (pre_cur_var as int)) ==>
                    #[trigger] env_v.vars[(pre_cur_var as int) + t]
                        == spec_release_reg_vals(rps, witnesses, s1)[t])
                && rel_matches(
                    spec_with_pub_ranges(
                        nodes, regions, pre_prs, env_v,
                        spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v),
                    ),
                    param_env1, s1,
                )
                && rel_matches(
                    spec_with_pub_ranges(
                        nodes, regions, pre_prs, env_v,
                        spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v),
                    ),
                    param_env2, s2,
                ))
            ==> ({
                let rel_pre_v = spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v);
                let env_out = spec_bind_releases_rw_pub_mem(nodes, regions, pre_prs, rel_prs, env_v, rel_pre_v.mem, s1);
                let rel_out = spec_instantiate_rel(nodes, regions, rel_core.regs@, rel_core.flags, rel_core.rip, ovs, env_out);
                let rel_w_out = spec_with_pub_ranges(nodes, regions, rel_prs, env_out, rel_out);
                spec_collect_releases_at_rip(rps, s1).is_some()
                    && rel_matches(rel_w_out, param_env1, s1)
                    && (spec_collect_releases_at_rip(rps, s1) == spec_collect_releases_at_rip(rps, s2)
                        ==> rel_matches(rel_w_out, param_env2, s2))
            }))
}

/// Evaluates `check_releases_at_rip_exec` against a valid mid-block pair `(s1_dma, s2_dma)`:
/// - Always proves `spec_collect_releases_at_rip(rps, s1_dma)` and `(rps, s2_dma)` are `Some` of identical length.
/// - Whenever `rel1 == rel2`, produces `env_rel` preserving `spec_m3_block_mid_env_valid`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m3_block_mid_apply_releases(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    rel_core: SymCoreState,
    ovs: Seq<TrackedMemByte>,
    pre_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    pre_cur_var: u16,
    rel_cur_var: u16,
    rps: Seq<ReleasePointSpec>,
    witnesses: Seq<ReleaseWitness>,
    entry_env: PubEnv,
    env_dma: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_dma: SpecConcreteState,
    s2_dma: SpecConcreteState,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        block.num_vars < 65535,
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(pre_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(pre_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_pub_ranges_wf(pre_prs, func.regions@, block.nodes@.len() as int),
        spec_pub_ranges_wf(rel_prs, func.regions@, block.nodes@.len() as int),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_m3_releases_step_ok(
            block.nodes@, func.regions@, block.steps@, rdata_base, rdata, ovs,
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_core, rel_core, pre_prs, rel_prs, pre_cur_var, rel_cur_var, rps, witnesses,
        ),
        spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, ovs, pre_prs,
            entry_env, env_dma, param_env1, param_env2, s1_dma, s2_dma,
        ),
    ensures
        spec_collect_releases_at_rip(rps, s1_dma).is_some(),
        spec_collect_releases_at_rip(rps, s2_dma).is_some(),
        spec_collect_releases_at_rip(rps, s1_dma).unwrap().len()
            == spec_collect_releases_at_rip(rps, s2_dma).unwrap().len(),
        spec_collect_releases_at_rip(rps, s1_dma) == spec_collect_releases_at_rip(rps, s2_dma) ==> (
            exists|env_rel: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, ovs, rel_prs,
                entry_env, env_rel, param_env1, param_env2, s1_dma, s2_dma,
            )
        ),
{
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let vals1 = spec_release_reg_vals(rps, witnesses, s1_dma);
    lemma_m3_bind_unconstrained_vars(
        func, block, rdata_base, rdata, pre_core, ovs, pre_prs,
        pre_cur_var, rel_cur_var, vals1, env_dma,
    );
    let env_v1 = spec_bind_ext_vars_env(env_dma, pre_cur_var, vals1);
    assert(env_v1.vars.len() >= (rel_cur_var as nat));
    assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_v1));
    assert(rel_matches(
        spec_with_pub_ranges(
            block.nodes@, func.regions@, pre_prs, env_v1,
            spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v1),
        ),
        param_env1, s1_dma,
    ));
    assert(rel_matches(
        spec_with_pub_ranges(
            block.nodes@, func.regions@, pre_prs, env_v1,
            spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v1),
        ),
        param_env2, s2_dma,
    ));
    assert(s1_dma.rip == pre_core.rip && s2_dma.rip == pre_core.rip);
    assert(spec_collect_releases_at_rip(rps, s1_dma).is_some());

    let vals2 = spec_release_reg_vals(rps, witnesses, s2_dma);
    lemma_m3_bind_unconstrained_vars(
        func, block, rdata_base, rdata, pre_core, ovs, pre_prs,
        pre_cur_var, rel_cur_var, vals2, env_dma,
    );
    let env_v2 = spec_bind_ext_vars_env(env_dma, pre_cur_var, vals2);
    assert(env_v2.vars.len() >= (rel_cur_var as nat));
    assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_v2));
    assert(rel_matches(
        spec_with_pub_ranges(
            block.nodes@, func.regions@, pre_prs, env_v2,
            spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v2),
        ),
        param_env2, s2_dma,
    ));
    assert(spec_collect_releases_at_rip(rps, s2_dma).is_some());
    lemma_collect_releases_len_depends_only_on_rip(rps, s1_dma);
    lemma_collect_releases_len_depends_only_on_rip(rps, s2_dma);

    if spec_collect_releases_at_rip(rps, s1_dma) == spec_collect_releases_at_rip(rps, s2_dma) {
        let rel_pre_v = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v1);
        let env_rel = spec_bind_releases_rw_pub_mem(
            block.nodes@, func.regions@, pre_prs, rel_prs, env_v1, rel_pre_v.mem, s1_dma,
        );
        lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), env_rel, env_v1);
        lemma_constraints_and_steps_same_sym(block.nodes@, block.assumptions@, Seq::empty(), env_rel, env_v1);
        lemma_regions_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, rdata_base, rdata, env_rel, env_v1,
        );
        lemma_region_invs_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@,
            func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_rel, env_v1, s1_dma,
        );
        lemma_region_invs_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@,
            func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_rel, env_v1, s2_dma,
        );
        assert forall|j: int| 0 <= j < block.fresh_vars@.len() implies ({
            let fv = (block.num_entry_vars as int) + j;
            match #[trigger] block.fresh_vars@[j] {
                FreshVarDecl::Unconstrained => true,
                FreshVarDecl::RegionInv { inv_idx, .. } =>
                    spec_inv_value_ok(block.nodes@, func.regions@, func.region_invs@[inv_idx as int], env_rel, env_rel.vars[fv]),
            }
        }) by {
            let fv = (block.num_entry_vars as int) + j;
            if let FreshVarDecl::RegionInv { inv_idx, .. } = block.fresh_vars@[j] {
                lemma_fresh_var_decl_has_valid_inv(func, block, j as nat, 0, block.num_entry_assumptions as nat);
                let inv = func.region_invs@[inv_idx as int];
                assert(spec_region_inv_wf(inv, func.regions@, entry_fn, func.precond_steps@));
                if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                    let treg = func.regions@[target_region as int];
                    assert(spec_region_wf(treg, entry_fn.len() as int));
                    lemma_eval_node_same_sym(block.nodes@, treg.base_node as nat, env_rel, env_v1);
                    lemma_eval_node_same_sym(block.nodes@, treg.len_node as nat, env_rel, env_v1);
                }
                assert(spec_inv_value_ok(block.nodes@, func.regions@, inv, env_v1, env_v1.vars[fv]));
            }
        };
        assert(spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, ovs, rel_prs,
            entry_env, env_rel, param_env1, param_env2, s1_dma, s2_dma,
        ));
    }
}

/// Abstract step contract mirroring `step_m3_inst_exec` + post-checks in `check_m3_block_cert`.
pub open spec fn spec_m3_inst_step_ok(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    bctx: StepBlockCtx<'_>,
    pre_core: SymCoreState,
    post_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    post_ovs: Seq<TrackedMemByte>,
    pre_prs: Seq<PubMemRange>,
    post_prs: Seq<PubMemRange>,
    pre_cur_var: u16,
    post_cur_var: u16,
    bound_load: Option<FreshLoadBind>,
    used_pub_r_idx: Option<u8>,
    written_region: Option<u8>,
    inst: X86Inst,
    inst_len: u64,
) -> bool {
    post_core.rip == pre_core.rip.wrapping_add(inst_len)
        && (pre_cur_var as int) <= (post_cur_var as int)
        && ((post_cur_var > pre_cur_var) ==> (
            (bctx.num_entry_vars as int) <= (pre_cur_var as int)
            && (post_cur_var as int) <= (bctx.num_entry_vars as int) + (bctx.fresh_vars@.len() as int)
            && spec_state_var_bounds_ok(nodes, regions, pre_core, pre_ovs, pre_cur_var)
            && spec_pub_ranges_var_bounds_ok(nodes, pre_prs, pre_cur_var)
        ))
        && (if spec_is_ext_nonterm_inst(inst) {
            bound_load == None
                && used_pub_r_idx == None
                && spec_ext_vars_decl_ok(bctx, pre_cur_var, post_cur_var)
                && (forall|ext: ExtStepInput|
                    #[trigger] spec_ext_step_vals(inst, ((post_cur_var as int) - (pre_cur_var as int)) as nat, ext).len()
                        == ((post_cur_var as int) - (pre_cur_var as int)) as nat)
        } else {
            match used_pub_r_idx {
                None =>
                    spec_load_bind_step_ok(
                        nodes, regions, rdata_base, rdata, steps, pre_ovs,
                        bctx, pre_cur_var, post_cur_var, None, bound_load,
                    )
                    && match bound_load {
                        None => true,
                        Some(flb) => spec_node_var_bound(nodes, flb.addr_node as nat) <= pre_cur_var,
                    },
                Some(r_idx) =>
                    (r_idx as int) < regions.len()
                    && match bound_load {
                        None => post_cur_var == pre_cur_var,
                        Some(flb) =>
                            flb.inv_idx.is_none()
                            && flb.var_idx == pre_cur_var
                            && (pre_cur_var as int) < 65535
                            && (post_cur_var as int) == (pre_cur_var as int) + 1
                            && (bctx.num_entry_vars as int) <= (flb.var_idx as int)
                            && (flb.var_idx as int) - (bctx.num_entry_vars as int) < bctx.fresh_vars@.len()
                            && bctx.fresh_vars@[(flb.var_idx - bctx.num_entry_vars) as int] == FreshVarDecl::Unconstrained,
                    },
            }
        })
        && (forall|env: PubEnv, ext: ExtStepInput, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
            #![trigger
                eval_inst_ext_spec(inst, inst_len, ext, s1),
                eval_inst_ext_spec(inst, inst_len, ext, s2),
                spec_m3_post_env(
                    nodes, regions, pre_core, pre_ovs,
                    pre_cur_var, post_cur_var, bound_load, used_pub_r_idx,
                    inst, inst_len, ext, env,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes, regions, pre_prs, env,
                        spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env),
                    ),
                    param_env1, s1,
                ),
                rel_matches(
                    spec_with_pub_ranges(
                        nodes, regions, pre_prs, env,
                        spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env),
                    ),
                    param_env2, s2,
                )
            ]
            ({
                let env_ext = spec_m3_post_env(
                    nodes, regions, pre_core, pre_ovs,
                    pre_cur_var, post_cur_var, bound_load, used_pub_r_idx,
                    inst, inst_len, ext, env,
                );
                let env_ld = if spec_is_ext_nonterm_inst(inst) {
                    env_ext
                } else {
                    match used_pub_r_idx {
                        Some(r_idx) => match bound_load {
                            None => env,
                            Some(flb) => spec_bind_fresh_load_env(
                                nodes, spec_m3_step_regions(regions, r_idx), spec_m3_strip_secret_ovs(pre_ovs, r_idx), flb, env,
                            ),
                        },
                        None => match bound_load {
                            None => env,
                            Some(flb) => spec_bind_fresh_load_env(nodes, regions, pre_ovs, flb, env),
                        },
                    }
                };
                (spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                    && spec_steps_hold_prefix(nodes, steps, steps.len() as int, env_ld)
                    && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env)
                    && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_ld)
                    && ((post_cur_var > pre_cur_var) ==> env.vars.len() >= (post_cur_var as nat))
                    && ((used_pub_r_idx == None && !spec_is_ext_nonterm_inst(inst)) ==>
                        spec_fresh_load_env_ok(nodes, regions, pre_ovs, bound_load, env_ld))
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes, regions, pre_prs, env,
                            spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env),
                        ),
                        param_env1, s1,
                    )
                    && rel_matches(
                        spec_with_pub_ranges(
                            nodes, regions, pre_prs, env,
                            spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env),
                        ),
                        param_env2, s2,
                    )
                    && spec_region_invs_hold(nodes, regions, bctx.region_invs@, env, s1)
                    && spec_region_invs_hold(nodes, regions, bctx.region_invs@, env, s2))
                ==> ({
                    let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                    let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                    let rel_post = spec_instantiate_rel(nodes, regions, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_ext);
                    let rel_w_post = spec_with_pub_ranges(nodes, regions, post_prs, env_ext, rel_post);
                    opt1.is_some()
                        && opt2.is_some()
                        && opt1.unwrap().1 == opt2.unwrap().1
                        && opt1.unwrap().0.rip == post_core.rip
                        && opt2.unwrap().0.rip == post_core.rip
                        && rel_matches(rel_w_post, param_env1, opt1.unwrap().0)
                        && rel_matches(rel_w_post, param_env2, opt2.unwrap().0)
                        && (if used_pub_r_idx == None && !spec_is_ext_nonterm_inst(inst) {
                            spec_region_invs_hold(nodes, regions, bctx.region_invs@, env_ext, opt1.unwrap().0)
                            && spec_region_invs_hold(nodes, regions, bctx.region_invs@, env_ext, opt2.unwrap().0)
                        } else {
                            opt1.unwrap().0.mem == s1.mem && opt2.unwrap().0.mem == s2.mem
                        })
                        && (forall|r: int, a: u64|
                            #![trigger regions[r], s1.mem[a]]
                            0 <= r < regions.len()
                                && regions[r].kind == RegionKind::BufferRw
                                && written_region != Some(r as u8)
                                && spec_region_contains(
                                    spec_region_base(nodes, regions[r], env_ext),
                                    spec_region_len(nodes, regions[r], env_ext),
                                    a,
                                )
                            ==> opt1.unwrap().0.mem[a] == s1.mem[a] && opt2.unwrap().0.mem[a] == s2.mem[a])
                })
            }))
}

/// Steps one M3 instruction across `ext`, `Branch B` (`used_pub_r_idx == Some(r_idx)`), or
/// `Branch A` (`used_pub_r_idx == None`), preserving `spec_m3_block_mid_env_valid` and producing equal `SpecObs`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_m3_block_mid_step_inst(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    post_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    post_ovs: Seq<TrackedMemByte>,
    pre_prs: Seq<PubMemRange>,
    post_prs: Seq<PubMemRange>,
    pre_cur_var: u16,
    post_cur_var: u16,
    bound_load: Option<FreshLoadBind>,
    used_pub_r_idx: Option<u8>,
    written_region: Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    entry_env: PubEnv,
    env_rel: PubEnv,
    ext: ExtStepInput,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    s1_dma: SpecConcreteState,
    s2_dma: SpecConcreteState,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        block.num_vars < 65535,
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(pre_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(pre_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        spec_pub_ranges_wf(pre_prs, func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(post_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(post_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(post_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, post_ovs),
        spec_pub_ranges_wf(post_prs, func.regions@, block.nodes@.len() as int),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_m3_inst_step_ok(
            block.nodes@, func.regions@, block.steps@, rdata_base, rdata,
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_core, post_core, pre_ovs, post_ovs, pre_prs, post_prs,
            pre_cur_var, post_cur_var, bound_load, used_pub_r_idx, written_region, inst, inst_len,
        ),
        spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs,
            entry_env, env_rel, param_env1, param_env2, s1_dma, s2_dma,
        ),
    ensures
        ({
            let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1_dma);
            let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2_dma);
            let env_next = spec_m3_post_env(
                block.nodes@, func.regions@, pre_core, pre_ovs,
                pre_cur_var, post_cur_var, bound_load, used_pub_r_idx,
                inst, inst_len, ext, env_rel,
            );
            opt1.is_some()
                && opt2.is_some()
                && opt1.unwrap().1 == opt2.unwrap().1
                && opt1.unwrap().0.rip == post_core.rip
                && opt2.unwrap().0.rip == post_core.rip
                && spec_m3_block_mid_env_valid(
                    func, block, rdata_base, rdata, post_core, post_ovs, post_prs,
                    entry_env, env_next, param_env1, param_env2,
                    opt1.unwrap().0, opt2.unwrap().0,
                )
                && (forall|r: int, a: u64|
                    #![trigger func.regions@[r], s1_dma.mem[a]]
                    0 <= r < func.regions@.len()
                        && func.regions@[r].kind == RegionKind::BufferRw
                        && written_region != Some(r as u8)
                        && spec_region_contains(
                            spec_region_base(block.nodes@, func.regions@[r], env_next),
                            spec_region_len(block.nodes@, func.regions@[r], env_next),
                            a,
                        )
                    ==> opt1.unwrap().0.mem[a] == s1_dma.mem[a] && opt2.unwrap().0.mem[a] == s2_dma.mem[a])
        }),
{
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let bctx = StepBlockCtx {
        num_entry_vars: block.num_entry_vars,
        fresh_vars: block.fresh_vars,
        region_invs: func.region_invs,
    };
    let env_next = spec_m3_post_env(
        block.nodes@, func.regions@, pre_core, pre_ovs,
        pre_cur_var, post_cur_var, bound_load, used_pub_r_idx,
        inst, inst_len, ext, env_rel,
    );
    if spec_is_ext_nonterm_inst(inst) {
        let k_bound = ((post_cur_var as int) - (pre_cur_var as int)) as nat;
        let vals = spec_ext_step_vals(inst, k_bound, ext);
        assert(vals.len() == k_bound);
        lemma_m3_bind_unconstrained_vars(
            func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs,
            pre_cur_var, post_cur_var, vals, env_rel,
        );
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_next));
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_rel));
        let (s1_n, _) = eval_inst_ext_spec(inst, inst_len, ext, s1_dma).unwrap();
        let (s2_n, _) = eval_inst_ext_spec(inst, inst_len, ext, s2_dma).unwrap();
        lemma_region_invs_hold_eq_mem_local(block.nodes@, func.regions@, func.region_invs@, env_next, s1_n, s1_dma);
        lemma_region_invs_hold_eq_mem_local(block.nodes@, func.regions@, func.region_invs@, env_next, s2_n, s2_dma);
        assert(spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, post_core, post_ovs, post_prs,
            entry_env, env_next, param_env1, param_env2, s1_n, s2_n,
        ));
    } else if let Some(r_idx) = used_pub_r_idx {
        let env_ld = match bound_load {
            None => env_rel,
            Some(flb) => spec_bind_fresh_load_env(
                block.nodes@,
                spec_m3_step_regions(func.regions@, r_idx),
                spec_m3_strip_secret_ovs(pre_ovs, r_idx),
                flb,
                env_rel,
            ),
        };
        assert(env_next == env_ld);
        if let Some(flb) = bound_load {
            let ea = spec_eval_node(block.nodes@, flb.addr_node as nat, env_rel);
            let val = spec_mem_pub_word_at(
                block.nodes@,
                spec_m3_step_regions(func.regions@, r_idx),
                spec_m3_strip_secret_ovs(pre_ovs, r_idx),
                env_rel, ea, flb.width,
            );
            lemma_m3_bind_unconstrained_vars(
                func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs,
                pre_cur_var, post_cur_var, seq![val], env_rel,
            );
            assert(env_ld.vars =~= spec_bind_ext_vars_env(env_rel, pre_cur_var, seq![val]).vars);
            assert(env_ld == spec_bind_ext_vars_env(env_rel, pre_cur_var, seq![val]));
        }
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_rel));
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_ld));
        let (s1_n, _) = eval_inst_ext_spec(inst, inst_len, ext, s1_dma).unwrap();
        let (s2_n, _) = eval_inst_ext_spec(inst, inst_len, ext, s2_dma).unwrap();
        lemma_region_invs_hold_eq_mem_local(block.nodes@, func.regions@, func.region_invs@, env_next, s1_n, s1_dma);
        lemma_region_invs_hold_eq_mem_local(block.nodes@, func.regions@, func.region_invs@, env_next, s2_n, s2_dma);
        assert(spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, post_core, post_ovs, post_prs,
            entry_env, env_next, param_env1, param_env2, s1_n, s2_n,
        ));
    } else {
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_rel));
        let rel_pre_b = spec_instantiate_rel(
            block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_rel,
        );
        let rel_pre_w = spec_with_pub_ranges(block.nodes@, func.regions@, pre_prs, env_rel, rel_pre_b);
        lemma_with_pub_ranges_subsumes_base(block.nodes@, func.regions@, pre_prs, env_rel, rel_pre_b);
        lemma_rel_subsumes_matches(rel_pre_b, rel_pre_w, param_env1, s1_dma);

        let env_ld = match bound_load {
            None => env_rel,
            Some(flb) => {
                lemma_bind_fresh_load_preserves_block_env(
                    func, block, rdata_base, rdata, block.steps@, pre_core, pre_ovs,
                    pre_cur_var, post_cur_var, flb, env_rel, param_env1, s1_dma,
                );
                spec_bind_fresh_load_env(block.nodes@, func.regions@, pre_ovs, flb, env_rel)
            }
        };
        if let Some(flb) = bound_load {
            lemma_m3_instantiate_rel_var_bound_eq(
                block.nodes@, block.num_vars as int, func.regions@, pre_prs, pre_core, pre_ovs, pre_cur_var, env_rel, env_ld,
            );
        }
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_ld));
        let (s1_n, _) = eval_inst_ext_spec(inst, inst_len, ext, s1_dma).unwrap();
        let (s2_n, _) = eval_inst_ext_spec(inst, inst_len, ext, s2_dma).unwrap();

        lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), env_next, env_ld);
        lemma_constraints_and_steps_same_sym(block.nodes@, block.assumptions@, Seq::empty(), env_next, env_ld);
        lemma_regions_prefix_env_invariant(
            entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, rdata_base, rdata, env_next, env_ld,
        );
        assert forall|j: int| 0 <= j < block.fresh_vars@.len() implies ({
            let fv = (block.num_entry_vars as int) + j;
            match #[trigger] block.fresh_vars@[j] {
                FreshVarDecl::Unconstrained => true,
                FreshVarDecl::RegionInv { inv_idx, .. } =>
                    spec_inv_value_ok(block.nodes@, func.regions@, func.region_invs@[inv_idx as int], env_next, env_next.vars[fv]),
            }
        }) by {
            let fv = (block.num_entry_vars as int) + j;
            if let FreshVarDecl::RegionInv { inv_idx, .. } = block.fresh_vars@[j] {
                lemma_fresh_var_decl_has_valid_inv(func, block, j as nat, 0, block.num_entry_assumptions as nat);
                let inv = func.region_invs@[inv_idx as int];
                assert(spec_region_inv_wf(inv, func.regions@, entry_fn, func.precond_steps@));
                if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                    let treg = func.regions@[target_region as int];
                    assert(spec_region_wf(treg, entry_fn.len() as int));
                    lemma_eval_node_same_sym(block.nodes@, treg.base_node as nat, env_next, env_ld);
                    lemma_eval_node_same_sym(block.nodes@, treg.len_node as nat, env_next, env_ld);
                }
                assert(spec_inv_value_ok(block.nodes@, func.regions@, inv, env_ld, env_ld.vars[fv]));
            }
        };
        assert(spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, post_core, post_ovs, post_prs,
            entry_env, env_next, param_env1, param_env2, s1_n, s2_n,
        ));
    }
}

/// Extends `spec_m3_block_hints_inv` from step `idx` to `idx + 1`.
#[verifier::spinoff_prover]
#[verifier::rlimit(110)]
pub(crate) proof fn lemma_m3_hints_inv_step(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    m3_block_opt: Option<M3BlockCert<'_>>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    rel_core: SymCoreState,
    post_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    post_ovs: Seq<TrackedMemByte>,
    pre_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    post_prs: Seq<PubMemRange>,
    pre_untouched: u64,
    pre_cur_var: u16,
    rel_cur_var: u16,
    post_cur_var: u16,
    bound_load: Option<FreshLoadBind>,
    used_pub_r_idx: Option<u8>,
    written_region: Option<u8>,
    inst: X86Inst,
    inst_len: u64,
    witnesses: Seq<ReleaseWitness>,
    idx: nat,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        match m3_block_opt { Some(mb) => spec_m3_func_wf_block_part(func, block, mb), None => true },
        block.num_vars < 65535,
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_untouched_mask_wf(pre_untouched, func.regions@),
        spec_abs_regs_wf(pre_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(pre_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        spec_pub_ranges_wf(pre_prs, func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(rel_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(rel_core.flags, block.nodes@.len() as int),
        spec_pub_ranges_wf(rel_prs, func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(post_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(post_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(post_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, post_ovs),
        spec_pub_ranges_wf(post_prs, func.regions@, block.nodes@.len() as int),
        spec_fetch_decode(code, code_base, rel_core.rip) == Some((inst, inst_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_m3_releases_step_ok(
            block.nodes@, func.regions@, block.steps@, rdata_base, rdata, pre_ovs,
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_core, rel_core, pre_prs, rel_prs, pre_cur_var, rel_cur_var, rps, witnesses,
        ),
        spec_m3_inst_step_ok(
            block.nodes@, func.regions@, block.steps@, rdata_base, rdata,
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            rel_core, post_core, pre_ovs, post_ovs, rel_prs, post_prs,
            rel_cur_var, post_cur_var, bound_load, used_pub_r_idx, written_region, inst, inst_len,
        ),
        spec_m3_block_hints_inv(
            func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
            pre_core, pre_ovs, pre_prs, pre_untouched, idx, single_trace,
        ),
    ensures
        ({
            let next_untouched = match written_region {
                Some(wr) => spec_clear_region_bit(pre_untouched, wr as int),
                None => pre_untouched,
            };
            spec_m3_block_hints_inv(
                func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
                post_core, post_ovs, post_prs, next_untouched, idx + 1, single_trace,
            )
        }),
{
    let next_untouched = match written_region {
        Some(wr) => spec_clear_region_bit(pre_untouched, wr as int),
        None => pre_untouched,
    };
    if let Some(wr) = written_region {
        lemma_untouched_mask_wf_clear(pre_untouched, func.regions@, wr as int);
        lemma_mask_subset_clear(pre_untouched, wr as int);
        lemma_mask_subset_trans(next_untouched, pre_untouched, match m3_block_opt { Some(mb) => mb.entry_untouched_regions, None => 0u64 });
    }
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
    assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);

    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx + 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= idx + 1 ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= idx + 1
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx + 1).unwrap();
                let tr2_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx + 1).unwrap();
                tr1_n.released == tr2_n.released
                    ==> (
                        spec_untouched_mem_holds(
                            block.nodes@, func.regions@, next_untouched, env, s1, tr1_n.final_state,
                        )
                        && spec_untouched_mem_holds(
                            block.nodes@, func.regions@, next_untouched, env, s2, tr2_n.final_state,
                        )
                        && (exists|env_cur: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                            func, block, rdata_base, rdata, post_core, post_ovs, post_prs,
                            env, env_cur, param_env1, param_env2, tr1_n.final_state, tr2_n.final_state,
                        ))
                    )
            })
        )
    by {
        reveal_with_fuel(spec_exec_concrete_steps, 2);
        let tail_tape = spec_ext_drop(ext_tape, idx);
        let ext = spec_ext_head(tail_tape);

        // Safety for s1 at idx + 1 (instantiate inv(idx) on (s1, s1)):
        let _ = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx);
        let tr1_i = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx).unwrap();
        let s1_i = tr1_i.final_state;
        let s1_dma = spec_apply_dma(s1_i, ext.dma_writes);
        let env1_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs, env, ec, param_env1, param_env1, s1_i, s1_i,
        );
        lemma_m3_block_mid_apply_dma(
            func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs,
            env, env1_cur, param_env1, param_env1, s1_i, s1_i, ext.dma_writes,
        );
        let rel1_cur = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env1_cur);
        let env1_dma = PubEnv { rw_pub_mem: spec_apply_dma_mem(rel1_cur.mem_dma, env1_cur.rw_pub_mem, ext.dma_writes), ..env1_cur };
        lemma_m3_block_mid_apply_releases(
            func, block, rdata_base, rdata, pre_core, rel_core, pre_ovs, pre_prs, rel_prs,
            pre_cur_var, rel_cur_var, rps, witnesses,
            env, env1_dma, param_env1, param_env1, s1_dma, s1_dma,
        );
        let env1_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, pre_ovs, rel_prs, env, er, param_env1, param_env1, s1_dma, s1_dma,
        );
        lemma_m3_block_mid_step_inst(
            func, block, rdata_base, rdata, rel_core, post_core, pre_ovs, post_ovs, rel_prs, post_prs,
            rel_cur_var, post_cur_var, bound_load, used_pub_r_idx, written_region, inst, inst_len,
            env, env1_rel, ext, param_env1, param_env1, s1_dma, s1_dma,
        );
        let (s1_n, o1_n) = eval_inst_ext_spec(inst, inst_len, ext, s1_dma).unwrap();
        let rn1 = spec_collect_releases_at_rip(rps, s1_dma).unwrap();
        assert(seq![o1_n].add(Seq::empty()) =~= seq![o1_n]);
        assert(rn1.add(Seq::<ReleasedValue>::empty()) =~= rn1);
        assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, s1_i, 1)
            == Some(ConcreteExecTrace { final_state: s1_n, obs: seq![o1_n], released: rn1 }));
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, idx, 1);

        // Safety for s2 at idx + 1 (instantiate inv(idx) on (s2, s2)):
        let _ = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx);
        let tr2_i = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx).unwrap();
        let s2_i = tr2_i.final_state;
        let s2_dma = spec_apply_dma(s2_i, ext.dma_writes);
        let env2_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs, env, ec, param_env2, param_env2, s2_i, s2_i,
        );
        lemma_m3_block_mid_apply_dma(
            func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs,
            env, env2_cur, param_env2, param_env2, s2_i, s2_i, ext.dma_writes,
        );
        let rel2_cur = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env2_cur);
        let env2_dma = PubEnv { rw_pub_mem: spec_apply_dma_mem(rel2_cur.mem_dma, env2_cur.rw_pub_mem, ext.dma_writes), ..env2_cur };
        lemma_m3_block_mid_apply_releases(
            func, block, rdata_base, rdata, pre_core, rel_core, pre_ovs, pre_prs, rel_prs,
            pre_cur_var, rel_cur_var, rps, witnesses,
            env, env2_dma, param_env2, param_env2, s2_dma, s2_dma,
        );
        let env2_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, pre_ovs, rel_prs, env, er, param_env2, param_env2, s2_dma, s2_dma,
        );
        lemma_m3_block_mid_step_inst(
            func, block, rdata_base, rdata, rel_core, post_core, pre_ovs, post_ovs, rel_prs, post_prs,
            rel_cur_var, post_cur_var, bound_load, used_pub_r_idx, written_region, inst, inst_len,
            env, env2_rel, ext, param_env2, param_env2, s2_dma, s2_dma,
        );
        let (s2_n, o2_n) = eval_inst_ext_spec(inst, inst_len, ext, s2_dma).unwrap();
        let rn2 = spec_collect_releases_at_rip(rps, s2_dma).unwrap();
        assert(seq![o2_n].add(Seq::empty()) =~= seq![o2_n]);
        assert(rn2.add(Seq::<ReleasedValue>::empty()) =~= rn2);
        assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, s2_i, 1)
            == Some(ConcreteExecTrace { final_state: s2_n, obs: seq![o2_n], released: rn2 }));
        lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, idx, 1);

        assert forall|t: nat| t <= idx + 1 implies (
            #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
        ) by {};

        let tr1_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx + 1).unwrap();
        let tr2_n = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx + 1).unwrap();
        assert(tr1_n.released == tr1_i.released.add(rn1));
        assert(tr2_n.released == tr2_i.released.add(rn2));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2));

        assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
            #![trigger
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
            ]
            t <= idx + 1
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                    == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
            implies ({
                let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                tr1.released == tr2.released
                    && suf1 == suf2
                    && tr1.obs == tr2.obs
                    && tr1.final_state.rip == tr2.final_state.rip
            })
        by {
            if t == idx + 1 {
                let s1_comb = rn1.add(suf1);
                let s2_comb = rn2.add(suf2);
                assert(tr1_n.released.add(suf1) =~= tr1_i.released.add(s1_comb));
                assert(tr2_n.released.add(suf2) =~= tr2_i.released.add(s2_comb));
                assert(tr1_i.released.add(s1_comb) == tr2_i.released.add(s2_comb));
                assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, idx).unwrap().released.add(s1_comb)
                    == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, idx).unwrap().released.add(s2_comb));
                assert(tr1_i.released == tr2_i.released && s1_comb == s2_comb && tr1_i.obs == tr2_i.obs && tr1_i.final_state.rip == tr2_i.final_state.rip);
                let env_pair = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                    func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs, env, ec, param_env1, param_env2, s1_i, s2_i,
                );
                lemma_m3_block_mid_apply_dma(
                    func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs,
                    env, env_pair, param_env1, param_env2, s1_i, s2_i, ext.dma_writes,
                );
                let rel_pair = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_pair);
                let env_p_dma = PubEnv { rw_pub_mem: spec_apply_dma_mem(rel_pair.mem_dma, env_pair.rw_pub_mem, ext.dma_writes), ..env_pair };
                lemma_m3_block_mid_apply_releases(
                    func, block, rdata_base, rdata, pre_core, rel_core, pre_ovs, pre_prs, rel_prs,
                    pre_cur_var, rel_cur_var, rps, witnesses,
                    env, env_p_dma, param_env1, param_env2, s1_dma, s2_dma,
                );
                lemma_seq_same_len_prefix_eq(rn1, rn2, suf1, suf2);
                let env_p_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                    func, block, rdata_base, rdata, rel_core, pre_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
                );
                lemma_m3_block_mid_step_inst(
                    func, block, rdata_base, rdata, rel_core, post_core, pre_ovs, post_ovs, rel_prs, post_prs,
                    rel_cur_var, post_cur_var, bound_load, used_pub_r_idx, written_region, inst, inst_len,
                    env, env_p_rel, ext, param_env1, param_env2, s1_dma, s2_dma,
                );
                assert(tr1_n.obs == tr1_i.obs.add(seq![o1_n]));
                assert(tr2_n.obs == tr2_i.obs.add(seq![o2_n]));
            } else {
                assert(t <= idx);
                assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                    == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2));
            }
        };

        if tr1_n.released == tr2_n.released {
            let empty_s = Seq::<ReleasedValue>::empty();
            assert(tr1_n.released.add(empty_s) =~= tr1_i.released.add(rn1));
            assert(tr2_n.released.add(empty_s) =~= tr2_i.released.add(rn2));
            assert(tr1_i.released.add(rn1) == tr2_i.released.add(rn2));
            assert(tr1_i.released == tr2_i.released && rn1 == rn2);
            let env_pair = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs, env, ec, param_env1, param_env2, s1_i, s2_i,
            );
            lemma_m3_block_mid_apply_dma(
                func, block, rdata_base, rdata, pre_core, pre_ovs, pre_prs,
                env, env_pair, param_env1, param_env2, s1_i, s2_i, ext.dma_writes,
            );
            let rel_pair = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_pair);
            let env_p_dma = PubEnv { rw_pub_mem: spec_apply_dma_mem(rel_pair.mem_dma, env_pair.rw_pub_mem, ext.dma_writes), ..env_pair };
            lemma_m3_block_mid_apply_releases(
                func, block, rdata_base, rdata, pre_core, rel_core, pre_ovs, pre_prs, rel_prs,
                pre_cur_var, rel_cur_var, rps, witnesses,
                env, env_p_dma, param_env1, param_env2, s1_dma, s2_dma,
            );
            let env_p_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, pre_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            );
            lemma_m3_block_mid_step_inst(
                func, block, rdata_base, rdata, rel_core, post_core, pre_ovs, post_ovs, rel_prs, post_prs,
                rel_cur_var, post_cur_var, bound_load, used_pub_r_idx, written_region, inst, inst_len,
                env, env_p_rel, ext, param_env1, param_env2, s1_dma, s2_dma,
            );
            let env_next = spec_m3_post_env(
                block.nodes@, func.regions@, rel_core, pre_ovs,
                rel_cur_var, post_cur_var, bound_load, used_pub_r_idx,
                inst, inst_len, ext, env_p_rel,
            );
            let (s1_next, _) = eval_inst_ext_spec(inst, inst_len, ext, s1_dma).unwrap();
            let (s2_next, _) = eval_inst_ext_spec(inst, inst_len, ext, s2_dma).unwrap();
            assert forall|a: u64|
                #[trigger] spec_addr_in_region_mask(block.nodes@, func.regions@, pre_untouched, env_pair, a)
            implies s1_i.mem[a] == s1.mem[a] && s2_i.mem[a] == s2.mem[a] by {
                lemma_untouched_mask_prefix_env_eq(
                    entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, pre_untouched, env, env_pair, a,
                );
            };
            lemma_apply_dma_preserves_untouched_mem(
                block.nodes@, func.regions@, pre_prs, rdata_base, rdata,
                pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs,
                pre_untouched, env_pair, param_env1, s1, s1_i, ext.dma_writes,
            );
            lemma_apply_dma_preserves_untouched_mem(
                block.nodes@, func.regions@, pre_prs, rdata_base, rdata,
                pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs,
                pre_untouched, env_pair, param_env2, s2, s2_i, ext.dma_writes,
            );
            assert forall|a: u64|
                #[trigger] spec_addr_in_region_mask(block.nodes@, func.regions@, next_untouched, env, a)
            implies tr1_n.final_state.mem[a] == s1.mem[a] && tr2_n.final_state.mem[a] == s2.mem[a] by {
                lemma_untouched_mask_prefix_env_eq(
                    entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, next_untouched, env, env_pair, a,
                );
                lemma_untouched_mask_prefix_env_eq(
                    entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, next_untouched, env_pair, env_p_dma, a,
                );
                lemma_untouched_mask_prefix_env_eq(
                    entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, next_untouched, env_p_dma, env_next, a,
                );
                let r = choose|r: int|
                    0 <= r < func.regions@.len()
                    && spec_mask_has_region(next_untouched, r)
                    && spec_region_contains(
                        spec_region_base(block.nodes@, func.regions@[r], env_next),
                        spec_region_len(block.nodes@, func.regions@[r], env_next),
                        a,
                    );
                assert(spec_untouched_mask_wf(next_untouched, func.regions@));
                assert(func.regions@[r].kind == RegionKind::BufferRw);
                if let Some(wr) = written_region {
                    lemma_clear_region_bit_spec(pre_untouched, wr as int, r);
                    assert(r != (wr as int));
                }
                lemma_untouched_mem_holds_subset(
                    block.nodes@, func.regions@, next_untouched, pre_untouched, env_p_dma, s1, s1_dma,
                );
                lemma_untouched_mem_holds_subset(
                    block.nodes@, func.regions@, next_untouched, pre_untouched, env_p_dma, s2, s2_dma,
                );
                assert(spec_region_wf(func.regions@[r], func.entry_func_node_len as int));
                assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
                lemma_eval_node_prefix(entry_fn, block.nodes@, func.regions@[r].base_node as nat, env_next);
                lemma_eval_node_prefix(entry_fn, block.nodes@, func.regions@[r].base_node as nat, env);
                lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, func.regions@[r].base_node as nat, env_next, env);
                lemma_eval_node_prefix(entry_fn, block.nodes@, func.regions@[r].len_node as nat, env_next);
                lemma_eval_node_prefix(entry_fn, block.nodes@, func.regions@[r].len_node as nat, env);
                lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, func.regions@[r].len_node as nat, env_next, env);
                assert(spec_region_contains(
                    spec_region_base(block.nodes@, func.regions@[r], env),
                    spec_region_len(block.nodes@, func.regions@[r], env),
                    a,
                ));
                assert(spec_addr_in_region_mask(block.nodes@, func.regions@, pre_untouched, env, a));
                assert(s1_i.mem[a] == s1.mem[a] && s2_i.mem[a] == s2.mem[a]);
                assert(s1_dma.mem[a] == s1.mem[a] && s2_dma.mem[a] == s2.mem[a]);
                assert(s1_next.mem[a] == s1_dma.mem[a] && s2_next.mem[a] == s2_dma.mem[a]);
                assert(s1_next == tr1_n.final_state && s2_next == tr2_n.final_state);
            };
            assert(spec_untouched_mem_holds(
                block.nodes@, func.regions@, next_untouched, env, s1, tr1_n.final_state,
            ));
            assert(spec_untouched_mem_holds(
                block.nodes@, func.regions@, next_untouched, env, s2, tr2_n.final_state,
            ));
        }
    };
}

// ============================================================================
// 3. Terminator Finishing Lemmas (`nh -> m = nh + 1` -> `spec_m3_block_local_sound`)
// ============================================================================

/// Evaluates `dma` + terminator `check_releases_at_rip_exec` for `(s1, s1)` and `(s2, s2)`
/// at step `nh`, and (when releases agree) for the paired state `(s1_dma, s2_dma)` with `env_rel`.
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
proof fn lemma_m3_block_finish_pre_term(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    m3_block_opt: Option<M3BlockCert<'_>>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    rel_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    k_untouched: u64,
    k_cur_var: u16,
    rel_cur_var: u16,
    witnesses: Seq<ReleaseWitness>,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        match m3_block_opt { Some(mb) => spec_m3_func_wf_block_part(func, block, mb), None => true },
        block.num_vars < 65535,
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_untouched_mask_wf(k_untouched, func.regions@),
        spec_abs_regs_wf(k_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(k_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(k_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, k_ovs),
        spec_pub_ranges_wf(k_prs, func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(rel_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(rel_core.flags, block.nodes@.len() as int),
        spec_pub_ranges_wf(rel_prs, func.regions@, block.nodes@.len() as int),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_m3_releases_step_ok(
            block.nodes@, func.regions@, block.steps@, rdata_base, rdata, k_ovs,
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            k_core, rel_core, k_prs, rel_prs, k_cur_var, rel_cur_var, rps, witnesses,
        ),
        spec_m3_block_hints_inv(
            func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
            k_core, k_ovs, k_prs, k_untouched, block.inst_hints@.len() as nat, single_trace,
        ),
        env.vars.len() >= (block.num_entry_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_all_constraints_hold(
            block.nodes@,
            block.assumptions@.subrange(0, block.num_entry_assumptions as int),
            env,
        ),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env),
        rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1),
        rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2),
        spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1),
        spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2),
        spec_expected_irq_matches(func, s1),
        spec_expected_irq_matches(func, s2),
        spec_isr_frame_inv_holds(func, env, s1),
        spec_isr_frame_inv_holds(func, env, s2),
        single_trace ==> s1 == s2 && param_env1 == param_env2,
    ensures
        ({
            let nh: nat = block.inst_hints@.len() as nat;
            let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
            let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
            let ext = spec_ext_head(spec_ext_drop(ext_tape, nh));
            let s1_dma = spec_apply_dma(tr1_nh.final_state, ext.dma_writes);
            let s2_dma = spec_apply_dma(tr2_nh.final_state, ext.dma_writes);
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).is_some()
                && spec_collect_releases_at_rip(rps, s1_dma).is_some()
                && spec_collect_releases_at_rip(rps, s2_dma).is_some()
                && (exists|env1_rel: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                    func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs,
                    env, env1_rel, param_env1, param_env1, s1_dma, s1_dma,
                ) && spec_expected_irq_matches(func, s1_dma)
                    && spec_isr_frame_inv_holds(func, env1_rel, s1_dma))
                && (exists|env2_rel: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                    func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs,
                    env, env2_rel, param_env2, param_env2, s2_dma, s2_dma,
                ) && spec_expected_irq_matches(func, s2_dma)
                    && spec_isr_frame_inv_holds(func, env2_rel, s2_dma))
                && (forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                    #![trigger
                        tr1_nh.released.add(spec_collect_releases_at_rip(rps, s1_dma).unwrap()).add(suf1),
                        tr2_nh.released.add(spec_collect_releases_at_rip(rps, s2_dma).unwrap()).add(suf2)
                    ]
                    tr1_nh.released.add(spec_collect_releases_at_rip(rps, s1_dma).unwrap()).add(suf1)
                        == tr2_nh.released.add(spec_collect_releases_at_rip(rps, s2_dma).unwrap()).add(suf2)
                    ==> (
                        tr1_nh.released == tr2_nh.released
                        && spec_collect_releases_at_rip(rps, s1_dma).unwrap()
                            == spec_collect_releases_at_rip(rps, s2_dma).unwrap()
                        && suf1 == suf2
                        && tr1_nh.obs == tr2_nh.obs
                        && tr1_nh.final_state.rip == tr2_nh.final_state.rip
                        && spec_untouched_mem_holds(
                            block.nodes@, func.regions@, k_untouched, env, s1, s1_dma,
                        )
                        && spec_untouched_mem_holds(
                            block.nodes@, func.regions@, k_untouched, env, s2, s2_dma,
                        )
                        && (exists|env_rel: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs,
                            env, env_rel, param_env1, param_env2, s1_dma, s2_dma,
                        ) && spec_expected_irq_matches(func, s1_dma)
                            && spec_expected_irq_matches(func, s2_dma)
                            && spec_isr_frame_inv_holds(func, env_rel, s1_dma)
                            && spec_isr_frame_inv_holds(func, env_rel, s2_dma))
                    ))
        }),
{
    let nh: nat = block.inst_hints@.len() as nat;
    let tail_tape = spec_ext_drop(ext_tape, nh);
    let ext = spec_ext_head(tail_tape);

    let _ = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh);
    let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
    let s1_nh = tr1_nh.final_state;
    let s1_dma = spec_apply_dma(s1_nh, ext.dma_writes);
    let env1_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
        func, block, rdata_base, rdata, k_core, k_ovs, k_prs, env, ec, param_env1, param_env1, s1_nh, s1_nh,
    );
    lemma_m3_block_mid_apply_dma(
        func, block, rdata_base, rdata, k_core, k_ovs, k_prs,
        env, env1_cur, param_env1, param_env1, s1_nh, s1_nh, ext.dma_writes,
    );
    let rel1_cur = spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env1_cur);
    let env1_dma = PubEnv { rw_pub_mem: spec_apply_dma_mem(rel1_cur.mem_dma, env1_cur.rw_pub_mem, ext.dma_writes), ..env1_cur };
    lemma_m3_block_mid_apply_releases(
        func, block, rdata_base, rdata, k_core, rel_core, k_ovs, k_prs, rel_prs,
        k_cur_var, rel_cur_var, rps, witnesses,
        env, env1_dma, param_env1, param_env1, s1_dma, s1_dma,
    );
    let env1_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
        func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env1, s1_dma, s1_dma,
    );
    lemma_m3_isr_frame_inv_preserved_steps(
        func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
        env, env1_rel, param_env1, ext_tape, ext.dma_writes, s1, nh,
    );

    let _ = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh);
    let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
    let s2_nh = tr2_nh.final_state;
    let s2_dma = spec_apply_dma(s2_nh, ext.dma_writes);
    let env2_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
        func, block, rdata_base, rdata, k_core, k_ovs, k_prs, env, ec, param_env2, param_env2, s2_nh, s2_nh,
    );
    lemma_m3_block_mid_apply_dma(
        func, block, rdata_base, rdata, k_core, k_ovs, k_prs,
        env, env2_cur, param_env2, param_env2, s2_nh, s2_nh, ext.dma_writes,
    );
    let rel2_cur = spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env2_cur);
    let env2_dma = PubEnv { rw_pub_mem: spec_apply_dma_mem(rel2_cur.mem_dma, env2_cur.rw_pub_mem, ext.dma_writes), ..env2_cur };
    lemma_m3_block_mid_apply_releases(
        func, block, rdata_base, rdata, k_core, rel_core, k_ovs, k_prs, rel_prs,
        k_cur_var, rel_cur_var, rps, witnesses,
        env, env2_dma, param_env2, param_env2, s2_dma, s2_dma,
    );
    let env2_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
        func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env2, param_env2, s2_dma, s2_dma,
    );
    lemma_m3_isr_frame_inv_preserved_steps(
        func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
        env, env2_rel, param_env2, ext_tape, ext.dma_writes, s2, nh,
    );

    let rn1 = spec_collect_releases_at_rip(rps, s1_dma).unwrap();
    let rn2 = spec_collect_releases_at_rip(rps, s2_dma).unwrap();
    assert forall|suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
        #![trigger tr1_nh.released.add(rn1).add(suf1), tr2_nh.released.add(rn2).add(suf2)]
        tr1_nh.released.add(rn1).add(suf1) == tr2_nh.released.add(rn2).add(suf2)
    implies (
        tr1_nh.released == tr2_nh.released
        && rn1 == rn2
        && suf1 == suf2
        && tr1_nh.obs == tr2_nh.obs
        && tr1_nh.final_state.rip == tr2_nh.final_state.rip
        && spec_untouched_mem_holds(
            block.nodes@, func.regions@, k_untouched, env, s1, s1_dma,
        )
        && spec_untouched_mem_holds(
            block.nodes@, func.regions@, k_untouched, env, s2, s2_dma,
        )
        && (exists|env_rel: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs,
            env, env_rel, param_env1, param_env2, s1_dma, s2_dma,
        ) && spec_expected_irq_matches(func, s1_dma)
            && spec_expected_irq_matches(func, s2_dma)
            && spec_isr_frame_inv_holds(func, env_rel, s1_dma)
            && spec_isr_frame_inv_holds(func, env_rel, s2_dma))
    ) by {
        let s1_comb = rn1.add(suf1);
        let s2_comb = rn2.add(suf2);
        assert(tr1_nh.released.add(rn1).add(suf1) =~= tr1_nh.released.add(s1_comb));
        assert(tr2_nh.released.add(rn2).add(suf2) =~= tr2_nh.released.add(s2_comb));
        assert(tr1_nh.released.add(s1_comb) == tr2_nh.released.add(s2_comb));
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap().released.add(s1_comb)
            == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap().released.add(s2_comb));
        assert(tr1_nh.released == tr2_nh.released && s1_comb == s2_comb && tr1_nh.obs == tr2_nh.obs);
        let env_pair = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, k_core, k_ovs, k_prs, env, ec, param_env1, param_env2, s1_nh, s2_nh,
        );
        lemma_m3_block_mid_apply_dma(
            func, block, rdata_base, rdata, k_core, k_ovs, k_prs,
            env, env_pair, param_env1, param_env2, s1_nh, s2_nh, ext.dma_writes,
        );
        let rel_pair = spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env_pair);
        let env_p_dma = PubEnv { rw_pub_mem: spec_apply_dma_mem(rel_pair.mem_dma, env_pair.rw_pub_mem, ext.dma_writes), ..env_pair };
        lemma_m3_block_mid_apply_releases(
            func, block, rdata_base, rdata, k_core, rel_core, k_ovs, k_prs, rel_prs,
            k_cur_var, rel_cur_var, rps, witnesses,
            env, env_p_dma, param_env1, param_env2, s1_dma, s2_dma,
        );
        lemma_seq_same_len_prefix_eq(rn1, rn2, suf1, suf2);
        let env_p_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
        );
        lemma_m3_isr_frame_inv_preserved_steps(
            func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
            env, env_p_rel, param_env1, ext_tape, ext.dma_writes, s1, nh,
        );
        lemma_m3_isr_frame_inv_preserved_steps(
            func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
            env, env_p_rel, param_env2, ext_tape, ext.dma_writes, s2, nh,
        );
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
        assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
        assert forall|a: u64|
            #[trigger] spec_addr_in_region_mask(block.nodes@, func.regions@, k_untouched, env_pair, a)
        implies s1_nh.mem[a] == s1.mem[a] && s2_nh.mem[a] == s2.mem[a] by {
            lemma_untouched_mask_prefix_env_eq(
                entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, k_untouched, env, env_pair, a,
            );
        };
        lemma_apply_dma_preserves_untouched_mem(
            block.nodes@, func.regions@, k_prs, rdata_base, rdata,
            k_core.regs@, k_core.flags, k_core.rip, k_ovs,
            k_untouched, env_pair, param_env1, s1, s1_nh, ext.dma_writes,
        );
        lemma_apply_dma_preserves_untouched_mem(
            block.nodes@, func.regions@, k_prs, rdata_base, rdata,
            k_core.regs@, k_core.flags, k_core.rip, k_ovs,
            k_untouched, env_pair, param_env2, s2, s2_nh, ext.dma_writes,
        );
        assert forall|a: u64|
            #[trigger] spec_addr_in_region_mask(block.nodes@, func.regions@, k_untouched, env, a)
        implies s1_dma.mem[a] == s1.mem[a] && s2_dma.mem[a] == s2.mem[a] by {
            lemma_untouched_mask_prefix_env_eq(
                entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, k_untouched, env, env_pair, a,
            );
            lemma_untouched_mask_prefix_env_eq(
                entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, k_untouched, env_pair, env_p_dma, a,
            );
            assert(spec_addr_in_region_mask(block.nodes@, func.regions@, k_untouched, env_p_dma, a));
        };
    };
}

/// Completes Clauses (1) and (2) of `spec_m3_block_local_sound` when step `m = nh + 1` succeeds on
/// both `(s1_dma, s2_dma)` and gives equal `SpecObs` whenever `rel1 == rel2`.
#[verifier::spinoff_prover]
#[verifier::rlimit(70)]
proof fn lemma_m3_block_finish_step_clauses(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    m3_block_opt: Option<M3BlockCert<'_>>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    rel_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    k_untouched: u64,
    k_cur_var: u16,
    rel_cur_var: u16,
    witnesses: Seq<ReleaseWitness>,
    term_inst: X86Inst,
    term_len: u64,
    env: PubEnv,
    param_env1: Seq<u8>,
    param_env2: Seq<u8>,
    ext_tape: Seq<ExtStepInput>,
    s1: SpecConcreteState,
    s2: SpecConcreteState,
    env1_rel: PubEnv,
    env2_rel: PubEnv,
    o1_m: SpecObs,
    o2_m: SpecObs,
    s1_m: SpecConcreteState,
    s2_m: SpecConcreteState,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        match m3_block_opt { Some(mb) => spec_m3_func_wf_block_part(func, block, mb), None => true },
        block.num_vars < 65535,
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_untouched_mask_wf(k_untouched, func.regions@),
        spec_abs_regs_wf(k_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(k_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(k_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, k_ovs),
        spec_pub_ranges_wf(k_prs, func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(rel_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(rel_core.flags, block.nodes@.len() as int),
        spec_pub_ranges_wf(rel_prs, func.regions@, block.nodes@.len() as int),
        spec_fetch_decode(code, code_base, rel_core.rip) == Some((term_inst, term_len)),
        spec_m3_block_hints_inv(
            func, block, m3_block_opt, code, code_base, rps, rdata_base, rdata,
            k_core, k_ovs, k_prs, k_untouched, block.inst_hints@.len() as nat, single_trace,
        ),
        env.vars.len() >= (block.num_entry_vars as nat),
        spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem),
        spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env),
        spec_all_constraints_hold(
            block.nodes@,
            block.assumptions@.subrange(0, block.num_entry_assumptions as int),
            env,
        ),
        spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env),
        rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1),
        rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2),
        spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1),
        spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2),
        single_trace ==> s1 == s2 && param_env1 == param_env2,
        ({
            let nh: nat = block.inst_hints@.len() as nat;
            let tail_tape = spec_ext_drop(ext_tape, nh);
            let ext = spec_ext_head(tail_tape);
            let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
            let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
            let s1_dma = spec_apply_dma(tr1_nh.final_state, ext.dma_writes);
            let s2_dma = spec_apply_dma(tr2_nh.final_state, ext.dma_writes);
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).is_some()
                && spec_collect_releases_at_rip(rps, s1_dma).is_some()
                && spec_collect_releases_at_rip(rps, s2_dma).is_some()
                && eval_inst_ext_spec(term_inst, term_len, ext, s1_dma) == Some((s1_m, o1_m))
                && eval_inst_ext_spec(term_inst, term_len, ext, s2_dma) == Some((s2_m, o2_m))
                && tr1_nh.final_state.rip == rel_core.rip
                && tr2_nh.final_state.rip == rel_core.rip
                && (tr1_nh.released == tr2_nh.released
                    && spec_collect_releases_at_rip(rps, s1_dma) == spec_collect_releases_at_rip(rps, s2_dma)
                    ==> o1_m == o2_m && s1_m.rip == s2_m.rip)
        }),
    ensures
        ({
            let nh: nat = block.inst_hints@.len() as nat;
            let m: nat = (block.inst_hints@.len() + 1) as nat;
            let tail_tape = spec_ext_drop(ext_tape, nh);
            let ext = spec_ext_head(tail_tape);
            let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
            let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
            let s1_dma = spec_apply_dma(tr1_nh.final_state, ext.dma_writes);
            let s2_dma = spec_apply_dma(tr2_nh.final_state, ext.dma_writes);
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().final_state == s1_m
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().final_state == s2_m
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some()
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap().released
                == tr1_nh.released.add(spec_collect_releases_at_rip(rps, s1_dma).unwrap())
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap().released
                == tr2_nh.released.add(spec_collect_releases_at_rip(rps, s2_dma).unwrap())
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
        }),
{
    reveal_with_fuel(spec_exec_concrete_steps, 2);
    let nh: nat = block.inst_hints@.len() as nat;
    let m: nat = (nh + 1) as nat;
    let tail_tape = spec_ext_drop(ext_tape, nh);
    let ext = spec_ext_head(tail_tape);
    let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
    let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
    let s1_nh = tr1_nh.final_state;
    let s2_nh = tr2_nh.final_state;
    let s1_dma = spec_apply_dma(s1_nh, ext.dma_writes);
    let s2_dma = spec_apply_dma(s2_nh, ext.dma_writes);
    let rn1 = spec_collect_releases_at_rip(rps, s1_dma).unwrap();
    let rn2 = spec_collect_releases_at_rip(rps, s2_dma).unwrap();

    assert(seq![o1_m].add(Seq::empty()) =~= seq![o1_m]);
    assert(rn1.add(Seq::<ReleasedValue>::empty()) =~= rn1);
    assert(seq![o2_m].add(Seq::empty()) =~= seq![o2_m]);
    assert(rn2.add(Seq::<ReleasedValue>::empty()) =~= rn2);
    assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, s1_nh, 1)
        == Some(ConcreteExecTrace { final_state: s1_m, obs: seq![o1_m], released: rn1 }));
    assert(spec_exec_concrete_steps(code, code_base, rps, tail_tape, s2_nh, 1)
        == Some(ConcreteExecTrace { final_state: s2_m, obs: seq![o2_m], released: rn2 }));
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s1, nh, 1);
    lemma_exec_concrete_steps_concat(code, code_base, rps, ext_tape, s2, nh, 1);

    let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
    let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();

    assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
        #![trigger
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
        ]
        t <= m
            && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
        implies ({
            let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
            let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
            tr1.released == tr2.released
                && suf1 == suf2
                && tr1.obs == tr2.obs
                && tr1.final_state.rip == tr2.final_state.rip
        })
    by {
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env1, s1));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, m3_block_opt, env), param_env2, s2));
        if t == m {
            let s1_comb = rn1.add(suf1);
            let s2_comb = rn2.add(suf2);
            assert(tr1_m.released.add(suf1) =~= tr1_nh.released.add(s1_comb));
            assert(tr2_m.released.add(suf2) =~= tr2_nh.released.add(s2_comb));
            assert(tr1_nh.released.add(s1_comb) == tr2_nh.released.add(s2_comb));
            assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap().released.add(s1_comb)
                == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap().released.add(s2_comb));
            assert(tr1_nh.released == tr2_nh.released && s1_comb == s2_comb && tr1_nh.obs == tr2_nh.obs && tr1_nh.final_state.rip == tr2_nh.final_state.rip);
            lemma_collect_releases_len_depends_only_on_rip(rps, s1_dma);
            lemma_collect_releases_len_depends_only_on_rip(rps, s2_dma);
            lemma_seq_same_len_prefix_eq(rn1, rn2, suf1, suf2);
            assert(tr1_m.obs == tr1_nh.obs.add(seq![o1_m]));
            assert(tr2_m.obs == tr2_nh.obs.add(seq![o2_m]));
        } else {
            assert(t <= nh);
            assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2));
        }
    };
}

/// Completes `spec_m3_block_local_sound` for `Jmp`, `Jcc`, and `Rep` terminators.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_m3_block_finish_jcc_single_trace(
    funcs: Seq<FuncCert<'_>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_cur_var: u16,
    term_inst: X86Inst,
    term_len: u64,
)
    requires
        0 <= fn_idx < funcs.len(),
        !funcs[fn_idx].uses_simd,
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        funcs[fn_idx].blocks@[b_idx].num_vars < 65535,
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_abs_regs_wf(k_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(k_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_wf(k_ovs, funcs[fn_idx].regions@.len() as int, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_default_compat(funcs[fn_idx].regions@, k_ovs),
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Jcc { .. } => true,
            _ => false,
        },
        matches!(term_inst, X86Inst::Jcc { .. }),
        spec_fetch_decode(code, code_base, k_core.rip) == Some((term_inst, term_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(
                funcs[fn_idx].blocks@[b_idx].nodes@,
                funcs[fn_idx].blocks@[b_idx].steps@,
                funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                e,
            ),
        spec_m3_releases_step_ok(
            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
            funcs[fn_idx].blocks@[b_idx].steps@, rdata_base, rdata, k_ovs,
            StepBlockCtx {
                num_entry_vars: funcs[fn_idx].blocks@[b_idx].num_entry_vars,
                fresh_vars: funcs[fn_idx].blocks@[b_idx].fresh_vars,
                region_invs: funcs[fn_idx].region_invs,
            },
            k_core, k_core, Seq::empty(), Seq::empty(), k_cur_var, k_cur_var, Seq::empty(), Seq::empty(),
        ),
        spec_m3_block_hints_inv(
            funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], None,
            code, code_base, Seq::empty(), rdata_base, rdata,
            k_core, k_ovs, Seq::empty(), 0u64, funcs[fn_idx].blocks@[b_idx].inst_hints@.len() as nat, true,
        ),
        forall|env: PubEnv, param_env: Seq<u8>, ext: ExtStepInput, s_pre: SpecConcreteState|
            #![trigger
                rel_matches(spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env), param_env, s_pre),
                eval_inst_ext_spec(term_inst, term_len, ext, s_pre)
            ]
            env.vars.len() >= (funcs[fn_idx].num_func_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_steps_hold_prefix(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].steps@, funcs[fn_idx].blocks@[b_idx].steps@.len() as int, env)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
                && rel_matches(
                    spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env),
                    param_env,
                    s_pre,
                )
                && spec_region_invs_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, env, s_pre)
            ==> (
                eval_inst_ext_spec(term_inst, term_len, ext, s_pre).is_some()
                && ({
                    let s_post = eval_inst_ext_spec(term_inst, term_len, ext, s_pre).unwrap().0;
                    exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < funcs[fn_idx].blocks@.len()
                        && next_env.vars.len() >= (funcs[fn_idx].blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, next_env, env)
                        && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, next_env)
                        && spec_all_constraints_hold(
                            funcs[fn_idx].blocks@[next_b].nodes@,
                            funcs[fn_idx].blocks@[next_b].assumptions@.subrange(0, funcs[fn_idx].blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(funcs[fn_idx].blocks@[next_b].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, next_env)
                        && #[trigger] rel_matches(spec_block_entry_rel(funcs[fn_idx], funcs[fn_idx].blocks@[next_b], next_env), param_env, s_post)
                        && spec_region_invs_hold(funcs[fn_idx].blocks@[next_b].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, next_env, s_post)
                })
            ),
    ensures
        spec_m3_block_local_sound_core(funcs, None, fn_idx, b_idx, code, code_base, rdata_base, rdata, Seq::empty(), true),
{
    let func = funcs[fn_idx];
    let block = func.blocks@[b_idx];
    let empty_rps = Seq::<ReleasePointSpec>::empty();
    let empty_prs = Seq::<PubMemRange>::empty();
    let nh: nat = block.inst_hints@.len() as nat;
    let m: nat = (nh + 1) as nat;
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, None, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && s1 == s2
            && param_env1 == param_env2
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==>
                    exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < func.blocks@.len()
                        && spec_m3_func_opt_block_lt(None, next_b)
                        && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                        && spec_all_constraints_hold(
                            func.blocks@[next_b].nodes@,
                            func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                        && spec_mask_subset(spec_eff_m3_untouched(None, next_b), spec_eff_m3_untouched(None, b_idx))
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@, func.regions@,
                            spec_eff_m3_untouched(None, next_b), next_env, s1, s1_m,
                        )
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@, func.regions@,
                            spec_eff_m3_untouched(None, next_b), next_env, s2, s2_m,
                        )
                        && #[trigger] rel_matches(
                            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], None, next_b, next_env),
                            param_env1, s1_m,
                        )
                        && rel_matches(
                            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], None, next_b, next_env),
                            param_env2, s2_m,
                        )
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                        && spec_expected_irq_matches(func, s1_m)
                        && spec_expected_irq_matches(func, s2_m)
                        && spec_isr_frame_inv_holds(func, next_env, s1_m)
                        && spec_isr_frame_inv_holds(func, next_env, s2_m)
            })
        )
    by {
        lemma_m3_block_finish_pre_term(
            func, block, None, code, code_base, empty_rps, rdata_base, rdata,
            k_core, k_core, k_ovs, empty_prs, empty_prs, 0u64, k_cur_var, k_cur_var, Seq::empty(),
            env, param_env1, param_env2, ext_tape, s1, s2, true,
        );
        let tr1_nh = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, nh).unwrap();
        let drop_t = spec_ext_drop(ext_tape, nh);
        let ext = spec_ext_head(drop_t);
        let s1_dma = spec_apply_dma(tr1_nh.final_state, ext.dma_writes);
        let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, k_core, k_ovs, empty_prs, env, er, param_env1, param_env1, s1_dma, s1_dma,
        );
        let rel_base = spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env_rel);
        lemma_with_pub_ranges_empty(block.nodes@, func.regions@, env_rel, rel_base);
        let opt_c = eval_inst_ext_spec(term_inst, term_len, ext, s1_dma);
        assert(opt_c.is_some());
        assert(s1_dma.rip == k_core.rip);
        assert(spec_collect_releases_at_rip(empty_rps, s1_dma) == Some(Seq::<ReleasedValue>::empty()));
        reveal_with_fuel(spec_exec_concrete_steps, 2);
        let tr_one = spec_exec_concrete_steps(code, code_base, empty_rps, drop_t, tr1_nh.final_state, 1);
        assert(tr_one.is_some());
        assert(tr_one.unwrap().final_state == opt_c.unwrap().0);
        lemma_exec_concrete_steps_concat(code, code_base, empty_rps, ext_tape, s1, nh, 1);
        let s1_m = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, m).unwrap().final_state;
        assert(s1_m == opt_c.unwrap().0);
        assert forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
            t <= m
                && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1)
                    == spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
            implies ({
                let tr1 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap();
                let tr2 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap();
                tr1.released == tr2.released
                    && suf1 == suf2
                    && tr1.obs == tr2.obs
                    && tr1.final_state.rip == tr2.final_state.rip
            })
        by {
            if t == m {
                assert(spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, m).is_some());
            } else {
                assert(t <= nh);
            }
            lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s1, t);
            assert(Seq::<ReleasedValue>::empty().add(suf1) =~= suf1);
            assert(Seq::<ReleasedValue>::empty().add(suf2) =~= suf2);
        };
        let (next_b, next_env) = choose|nb: int, ne: PubEnv|
            0 <= nb < func.blocks@.len()
            && ne.vars.len() >= (func.blocks@[nb].num_entry_vars as nat)
            && spec_env_agrees_func_prefix(func.num_func_vars as nat, ne, env_rel)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, ne)
            && spec_all_constraints_hold(
                func.blocks@[nb].nodes@,
                func.blocks@[nb].assumptions@.subrange(0, func.blocks@[nb].num_entry_assumptions as int),
                ne,
            )
            && spec_regions_env_valid(func.blocks@[nb].nodes@, func.regions@, rdata_base, rdata, ne)
            && #[trigger] rel_matches(spec_block_entry_rel(func, func.blocks@[nb], ne), param_env1, s1_m)
            && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s1_m);
        assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env));
        lemma_m3_isr_frame_inv_preserved_steps(
            func, block, None, code, code_base, empty_rps, rdata_base, rdata,
            env, next_env, param_env1, ext_tape, Seq::empty(), s1, m,
        );
        lemma_untouched_mem_holds_zero(func.blocks@[next_b].nodes@, func.regions@, next_env, s1, s1_m);
        assert(spec_mask_subset(0u64, 0u64));
        assert(spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], None, next_b, next_env)
            == spec_block_entry_rel(func, func.blocks@[next_b], next_env));
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_m3_block_finish_edge_term(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    rel_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    k_untouched: u64,
    k_cur_var: u16,
    rel_cur_var: u16,
    witnesses: Seq<ReleaseWitness>,
    term_inst: X86Inst,
    term_len: u64,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        !funcs[fn_idx].uses_simd,
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        funcs[fn_idx].blocks@[b_idx].num_vars < 65535,
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_untouched_mask_wf(k_untouched, funcs[fn_idx].regions@),
        spec_mask_subset(k_untouched, spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx)),
        spec_abs_regs_wf(k_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(k_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_wf(k_ovs, funcs[fn_idx].regions@.len() as int, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_default_compat(funcs[fn_idx].regions@, k_ovs),
        spec_pub_ranges_wf(k_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_abs_regs_wf(rel_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(rel_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_pub_ranges_wf(rel_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Jmp { .. } | BlockTermCert::Jcc { .. } | BlockTermCert::Rep(_) => true,
            _ => false,
        },
        spec_fetch_decode(code, code_base, rel_core.rip) == Some((term_inst, term_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(
                funcs[fn_idx].blocks@[b_idx].nodes@,
                funcs[fn_idx].blocks@[b_idx].steps@,
                funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                e,
            ),
        spec_m3_releases_step_ok(
            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
            funcs[fn_idx].blocks@[b_idx].steps@, rdata_base, rdata, k_ovs,
            StepBlockCtx {
                num_entry_vars: funcs[fn_idx].blocks@[b_idx].num_entry_vars,
                fresh_vars: funcs[fn_idx].blocks@[b_idx].fresh_vars,
                region_invs: funcs[fn_idx].region_invs,
            },
            k_core, rel_core, k_prs, rel_prs, k_cur_var, rel_cur_var, rps, witnesses,
        ),
        spec_m3_block_hints_inv(
            funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], spec_eff_m3_block_opt_of(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx),
            code, code_base, rps, rdata_base, rdata,
            k_core, k_ovs, k_prs, k_untouched, funcs[fn_idx].blocks@[b_idx].inst_hints@.len() as nat, single_trace,
        ),
        forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env,
                spec_instantiate_rel(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                    rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                ),
            )]
            env.vars.len() == (funcs[fn_idx].blocks@[b_idx].num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, env)
                && spec_block_fresh_invs_ok(funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], env)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
            ==> spec_step_inst_ct(
                term_inst, term_len,
                spec_with_pub_ranges(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env,
                    spec_instantiate_rel(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                        rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                    ),
                ),
            ).is_some(),
        forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_post: SpecConcreteState, s2_post: SpecConcreteState|
            #![trigger
                rel_matches(spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(term_inst, term_len, ext, s1_pre),
                rel_matches(spec_step_inst_ct(term_inst, term_len, spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env))).unwrap(), param_env1, s1_post),
                rel_matches(spec_step_inst_ct(term_inst, term_len, spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env))).unwrap(), param_env2, s2_post)
            ]
            env.vars.len() == (funcs[fn_idx].blocks@[b_idx].num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, env)
                && spec_block_fresh_invs_ok(funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], env)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
                && ({
                    let rel_base = spec_instantiate_rel(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                        rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                    );
                    let rel_pre = spec_with_pub_ranges(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, rel_base,
                    );
                    let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
                    rel_matches(rel_pre, param_env1, s1_pre)
                        && rel_matches(rel_pre, param_env2, s2_pre)
                        && spec_region_invs_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, env, s1_pre)
                        && spec_region_invs_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, env, s2_pre)
                        && eval_inst_ext_spec(term_inst, term_len, ext, s1_pre)
                            == Some((s1_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                        && eval_inst_ext_spec(term_inst, term_len, ext, s2_pre)
                            == Some((s2_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                        && rel_matches(rel_step, param_env1, s1_post)
                        && rel_matches(rel_step, param_env2, s2_post)
                        && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                })
            ==> exists|next_b: int, next_env: PubEnv|
                0 <= next_b < funcs[fn_idx].blocks@.len()
                && spec_m3_func_opt_block_lt(spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b)
                && next_env.vars.len() >= (funcs[fn_idx].blocks@[next_b].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, next_env, env)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, next_env)
                && spec_all_constraints_hold(
                    funcs[fn_idx].blocks@[next_b].nodes@,
                    funcs[fn_idx].blocks@[next_b].assumptions@.subrange(0, funcs[fn_idx].blocks@[next_b].num_entry_assumptions as int),
                    next_env,
                )
                && spec_regions_env_valid(funcs[fn_idx].blocks@[next_b].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, next_env)
                && spec_mask_subset(spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b), k_untouched)
                && spec_untouched_mem_holds(
                    funcs[fn_idx].blocks@[next_b].nodes@,
                    funcs[fn_idx].regions@,
                    spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b),
                    next_env,
                    s1_pre,
                    s1_post,
                )
                && spec_untouched_mem_holds(
                    funcs[fn_idx].blocks@[next_b].nodes@,
                    funcs[fn_idx].regions@,
                    spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b),
                    next_env,
                    s2_pre,
                    s2_post,
                )
                && #[trigger] rel_matches(
                    spec_eff_m3_block_entry_rel(funcs[fn_idx], funcs[fn_idx].blocks@[next_b], spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b, next_env),
                    param_env1, s1_post,
                )
                && rel_matches(
                    spec_eff_m3_block_entry_rel(funcs[fn_idx], funcs[fn_idx].blocks@[next_b], spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b, next_env),
                    param_env2, s2_post,
                )
                && spec_region_invs_hold(funcs[fn_idx].blocks@[next_b].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, next_env, s1_post)
                && spec_region_invs_hold(funcs[fn_idx].blocks@[next_b].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, next_env, s2_post),
    ensures
        spec_m3_block_local_sound_core(funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let nh: nat = block.inst_hints@.len() as nat;
    let m: nat = (nh + 1) as nat;
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==>
                    exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < func.blocks@.len()
                        && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                        && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                        && spec_all_constraints_hold(
                            func.blocks@[next_b].nodes@,
                            func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                        && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), spec_eff_m3_untouched(m3_func_opt, b_idx))
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@,
                            func.regions@,
                            spec_eff_m3_untouched(m3_func_opt, next_b),
                            next_env,
                            s1,
                            s1_m,
                        )
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@,
                            func.regions@,
                            spec_eff_m3_untouched(m3_func_opt, next_b),
                            next_env,
                            s2,
                            s2_m,
                        )
                        && #[trigger] rel_matches(
                            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                            param_env1, s1_m,
                        )
                        && rel_matches(
                            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                            param_env2, s2_m,
                        )
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                        && spec_expected_irq_matches(func, s1_m)
                        && spec_expected_irq_matches(func, s2_m)
                        && spec_isr_frame_inv_holds(func, next_env, s1_m)
                        && spec_isr_frame_inv_holds(func, next_env, s2_m)
            })
        )
    by {
        lemma_m3_block_finish_pre_term(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            env, param_env1, param_env2, ext_tape, s1, s2, single_trace,
        );
        let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
        let ext = spec_ext_head(spec_ext_drop(ext_tape, nh));
        let s1_dma = spec_apply_dma(tr1_nh.final_state, ext.dma_writes);
        let s2_dma = spec_apply_dma(tr2_nh.final_state, ext.dma_writes);
        let rn1 = spec_collect_releases_at_rip(rps, s1_dma).unwrap();
        let rn2 = spec_collect_releases_at_rip(rps, s2_dma).unwrap();

        let env1_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env1, s1_dma, s1_dma,
        );
        let rel1_pre = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env1_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env1_rel),
        );
        let rel1_step = spec_step_inst_ct(term_inst, term_len, rel1_pre).unwrap();
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel1_pre, rel1_step, param_env1, s1_dma);
        let (s1_m, o1_m) = eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap();

        let env2_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env2, param_env2, s2_dma, s2_dma,
        );
        let rel2_pre = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env2_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env2_rel),
        );
        let rel2_step = spec_step_inst_ct(term_inst, term_len, rel2_pre).unwrap();
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel2_pre, rel2_step, param_env2, s2_dma);
        let (s2_m, o2_m) = eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap();

        if tr1_nh.released == tr2_nh.released && rn1 == rn2 {
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            );
            let rel_pre = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            assert(o1_m == o2_m && s1_m.rip == s2_m.rip);
        }

        lemma_m3_block_finish_step_clauses(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            term_inst, term_len, env, param_env1, param_env2, ext_tape, s1, s2,
            env1_rel, env2_rel, o1_m, o2_m, s1_m, s2_m, single_trace,
        );

        let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
        let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
        if tr1_m.released == tr2_m.released {
            assert(tr1_m.released.add(Seq::<ReleasedValue>::empty()) == tr2_m.released.add(Seq::<ReleasedValue>::empty()));
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            );
            let rel_pre = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            let (next_b, next_env) = choose|nb: int, ne: PubEnv|
                0 <= nb < func.blocks@.len()
                && spec_m3_func_opt_block_lt(m3_func_opt, nb)
                && ne.vars.len() >= (func.blocks@[nb].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, ne, env_rel)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, ne)
                && spec_all_constraints_hold(
                    func.blocks@[nb].nodes@,
                    func.blocks@[nb].assumptions@.subrange(0, func.blocks@[nb].num_entry_assumptions as int),
                    ne,
                )
                && spec_regions_env_valid(func.blocks@[nb].nodes@, func.regions@, rdata_base, rdata, ne)
                && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, nb), k_untouched)
                && spec_untouched_mem_holds(
                    func.blocks@[nb].nodes@,
                    func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, nb),
                    ne,
                    s1_dma,
                    s1_m,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[nb].nodes@,
                    func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, nb),
                    ne,
                    s2_dma,
                    s2_m,
                )
                && #[trigger] rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func_opt, nb, ne), param_env1, s1_m)
                && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func_opt, nb, ne), param_env2, s2_m)
                && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s1_m)
                && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s2_m);
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env));
            lemma_m3_isr_frame_inv_preserved_steps(
                func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
                env, next_env, param_env1, ext_tape, Seq::empty(), s1, m,
            );
            lemma_m3_isr_frame_inv_preserved_steps(
                func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
                env, next_env, param_env2, ext_tape, Seq::empty(), s2, m,
            );
            let req_mask = spec_eff_m3_untouched(m3_func_opt, next_b);
            let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
            let next_block = func.blocks@[next_b];
            lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
            lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, next_block.nodes@.len() as int);
            assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
            assert(next_block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
            lemma_mask_subset_trans(req_mask, k_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx));
            assert forall|a: u64|
                #[trigger] spec_addr_in_region_mask(next_block.nodes@, func.regions@, req_mask, next_env, a)
            implies s1_m.mem[a] == s1.mem[a] && s2_m.mem[a] == s2.mem[a] by {
                lemma_untouched_mask_prefix_env_eq(
                    entry_fn, func.num_func_vars as nat, next_block.nodes@, block.nodes@, func.regions@, req_mask, next_env, env, a,
                );
                lemma_untouched_mem_holds_subset(
                    block.nodes@, func.regions@, req_mask, k_untouched, env, s1, s1_dma,
                );
                lemma_untouched_mem_holds_subset(
                    block.nodes@, func.regions@, req_mask, k_untouched, env, s2, s2_dma,
                );
                assert(s1_dma.mem[a] == s1.mem[a] && s2_dma.mem[a] == s2.mem[a]);
            };
        }
    };
}

/// Completes `spec_m3_block_local_sound` for `Fallthrough` terminators.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_m3_block_finish_fallthrough_term(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    post_core: SymCoreState,
    post_ovs: Seq<TrackedMemByte>,
    post_prs: Seq<PubMemRange>,
    post_untouched: u64,
    edge: EdgeCert<'_>,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        !funcs[fn_idx].uses_simd,
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        funcs[fn_idx].blocks@[b_idx].num_vars < 65535,
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_untouched_mask_wf(post_untouched, funcs[fn_idx].regions@),
        spec_overrides_default_compat(funcs[fn_idx].regions@, post_ovs),
        spec_pub_ranges_wf(post_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Fallthrough { .. } => true,
            _ => false,
        },
        (edge.target_block as int) < funcs[fn_idx].blocks@.len(),
        spec_m3_func_opt_block_lt(spec_m3_opt_at(m3_funcs_opt, fn_idx), edge.target_block as int),
        spec_mask_subset(spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), edge.target_block as int), post_untouched),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(
                funcs[fn_idx].blocks@[b_idx].nodes@,
                funcs[fn_idx].blocks@[b_idx].steps@,
                funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                e,
            ),
        spec_m3_block_hints_inv(
            funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], spec_eff_m3_block_opt_of(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx),
            code, code_base, rps, rdata_base, rdata,
            post_core, post_ovs, post_prs, post_untouched, (funcs[fn_idx].blocks@[b_idx].inst_hints@.len() + 1) as nat, single_trace,
        ),
        forall|env_src: PubEnv|
            env_src.vars.len() >= (funcs[fn_idx].num_func_vars as nat)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env_src)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env_src)
                && spec_steps_hold_prefix(
                    funcs[fn_idx].blocks@[b_idx].nodes@,
                    funcs[fn_idx].blocks@[b_idx].steps@,
                    funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                    env_src,
                )
            ==> ({
                let dst = funcs[fn_idx].blocks@[edge.target_block as int];
                            let rel_src = #[trigger] spec_instantiate_rel(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                    post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_src,
                );
                let rel_w_src = spec_with_pub_ranges(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                    post_prs, env_src, rel_src,
                );
                let env_src_s = spec_sync_rw_pub_mem(env_src, rel_src.mem);
                let env_dst = spec_canonical_block_env(
                    funcs[fn_idx], dst, spec_subst_env(funcs[fn_idx].blocks@[b_idx].nodes@, edge.var_subst@, env_src_s),
                );
                env_dst.vars.len() == (dst.num_vars as nat)
                    && spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, env_dst, env_src)
                    && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env_dst)
                    && spec_all_constraints_hold(dst.nodes@, dst.assumptions@, env_dst)
                    && spec_regions_env_valid(dst.nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env_dst)
                    && rel_subsumes(
                        spec_eff_m3_block_entry_rel(funcs[fn_idx], dst, spec_m3_opt_at(m3_funcs_opt, fn_idx), edge.target_block as int, env_dst),
                        rel_w_src,
                    )
            }),
    ensures
        spec_m3_block_local_sound_core(funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let m: nat = (block.inst_hints@.len() + 1) as nat;
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let nb = edge.target_block as int;
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==>
                    exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < func.blocks@.len()
                        && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                        && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                        && spec_all_constraints_hold(
                            func.blocks@[next_b].nodes@,
                            func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                        && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), spec_eff_m3_untouched(m3_func_opt, b_idx))
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@,
                            func.regions@,
                            spec_eff_m3_untouched(m3_func_opt, next_b),
                            next_env,
                            s1,
                            s1_m,
                        )
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@,
                            func.regions@,
                            spec_eff_m3_untouched(m3_func_opt, next_b),
                            next_env,
                            s2,
                            s2_m,
                        )
                        && #[trigger] rel_matches(
                            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                            param_env1, s1_m,
                        )
                        && rel_matches(
                            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                            param_env2, s2_m,
                        )
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                        && spec_expected_irq_matches(func, s1_m)
                        && spec_expected_irq_matches(func, s2_m)
                        && spec_isr_frame_inv_holds(func, next_env, s1_m)
                        && spec_isr_frame_inv_holds(func, next_env, s2_m)
            })
        )
    by {
        let mb_opt = spec_eff_m3_block_opt_of(m3_func_opt, b_idx);
        assert(spec_eff_m3_block_opt_entry_rel(func, block, mb_opt, env)
            == spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, mb_opt, env), param_env1, s1));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, mb_opt, env), param_env2, s2));
        let _ = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m);
        let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
        let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
        let s1_m = tr1_m.final_state;
        let s2_m = tr2_m.final_state;
        if tr1_m.released == tr2_m.released {
            let env_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, post_core, post_ovs, post_prs, env, ec, param_env1, param_env2, s1_m, s2_m,
            );
            let rel_src = spec_instantiate_rel(
                block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_cur,
            );
            let rel_w_src = spec_with_pub_ranges(block.nodes@, func.regions@, post_prs, env_cur, rel_src);
            let env_cur_s = spec_sync_rw_pub_mem(env_cur, rel_src.mem);
            let dst = func.blocks@[nb];
            let next_env = spec_canonical_block_env(func, dst, spec_subst_env(block.nodes@, edge.var_subst@, env_cur_s));
            assert(spec_env_rdata_ok(rdata_base, rdata, env_cur));
            assert(spec_all_constraints_hold(block.nodes@, block.assumptions@, env_cur));
            assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_cur));
            assert(rel_subsumes(spec_eff_m3_block_entry_rel(func, dst, m3_func_opt, nb, next_env), rel_w_src));
            lemma_rel_subsumes_matches(spec_eff_m3_block_entry_rel(func, dst, m3_func_opt, nb, next_env), rel_w_src, param_env1, s1_m);
            lemma_rel_subsumes_matches(spec_eff_m3_block_entry_rel(func, dst, m3_func_opt, nb, next_env), rel_w_src, param_env2, s2_m);
            assert(spec_block_header_wf(func, dst));
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, block.nodes@, dst.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_cur, next_env, s1_m,
            );
            lemma_region_invs_prefix_env_invariant(
                entry_fn, func.num_func_vars as nat, block.nodes@, dst.nodes@,
                func.regions@, func.region_invs@, func.precond_steps@, rdata_base, rdata, env_cur, next_env, s2_m,
            );
            assert(spec_all_constraints_hold(
                dst.nodes@, dst.assumptions@.subrange(0, dst.num_entry_assumptions as int), next_env,
            )) by {
                assert forall|i: int| 0 <= i < (dst.num_entry_assumptions as int)
                    implies spec_eval_constraint(dst.nodes@, #[trigger] dst.assumptions@.subrange(0, dst.num_entry_assumptions as int)[i], next_env)
                by {
                    assert(dst.assumptions@.subrange(0, dst.num_entry_assumptions as int)[i] == dst.assumptions@[i]);
                };
            };
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env));
            lemma_m3_isr_frame_inv_preserved_steps(
                func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
                env, next_env, param_env1, ext_tape, Seq::empty(), s1, m,
            );
            lemma_m3_isr_frame_inv_preserved_steps(
                func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
                env, next_env, param_env2, ext_tape, Seq::empty(), s2, m,
            );
            let req_mask = spec_eff_m3_untouched(m3_func_opt, nb);
            lemma_mask_subset_trans(req_mask, post_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx));
            lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
            lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, dst.nodes@.len() as int);
            assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
            assert(dst.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
            assert forall|a: u64|
                #[trigger] spec_addr_in_region_mask(dst.nodes@, func.regions@, req_mask, next_env, a)
            implies s1_m.mem[a] == s1.mem[a] && s2_m.mem[a] == s2.mem[a] by {
                lemma_untouched_mask_prefix_env_eq(
                    entry_fn, func.num_func_vars as nat, dst.nodes@, block.nodes@, func.regions@, req_mask, next_env, env, a,
                );
                lemma_untouched_mem_holds_subset(
                    block.nodes@, func.regions@, req_mask, post_untouched, env, s1, s1_m,
                );
                lemma_untouched_mem_holds_subset(
                    block.nodes@, func.regions@, req_mask, post_untouched, env, s2, s2_m,
                );
            };
            assert(rel_matches(spec_eff_m3_block_entry_rel(func, dst, m3_func_opt, nb, next_env), param_env1, s1_m));
        }
    };
}

/// Completes `spec_m3_block_local_sound` for `Ret` terminators.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_m3_block_finish_ret_term(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    rel_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    k_untouched: u64,
    k_cur_var: u16,
    rel_cur_var: u16,
    witnesses: Seq<ReleaseWitness>,
    term_inst: X86Inst,
    term_len: u64,
    use_alt_exit: bool,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        !funcs[fn_idx].uses_simd,
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        spec_func_exit_ok(funcs[fn_idx], use_alt_exit),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        funcs[fn_idx].blocks@[b_idx].num_vars < 65535,
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_untouched_mask_wf(k_untouched, funcs[fn_idx].regions@),
        spec_mask_subset(k_untouched, spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx)),
        use_alt_exit ==> spec_mask_subset(spec_eff_m3_func_alt_exit_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx)), k_untouched),
        spec_abs_regs_wf(k_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(k_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_wf(k_ovs, funcs[fn_idx].regions@.len() as int, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_default_compat(funcs[fn_idx].regions@, k_ovs),
        spec_pub_ranges_wf(k_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_abs_regs_wf(rel_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(rel_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_pub_ranges_wf(rel_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Ret { .. } => true,
            _ => false,
        },
        spec_fetch_decode(code, code_base, rel_core.rip) == Some((term_inst, term_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(
                funcs[fn_idx].blocks@[b_idx].nodes@,
                funcs[fn_idx].blocks@[b_idx].steps@,
                funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                e,
            ),
        spec_m3_releases_step_ok(
            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
            funcs[fn_idx].blocks@[b_idx].steps@, rdata_base, rdata, k_ovs,
            StepBlockCtx {
                num_entry_vars: funcs[fn_idx].blocks@[b_idx].num_entry_vars,
                fresh_vars: funcs[fn_idx].blocks@[b_idx].fresh_vars,
                region_invs: funcs[fn_idx].region_invs,
            },
            k_core, rel_core, k_prs, rel_prs, k_cur_var, rel_cur_var, rps, witnesses,
        ),
        spec_m3_block_hints_inv(
            funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], spec_eff_m3_block_opt_of(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx),
            code, code_base, rps, rdata_base, rdata,
            k_core, k_ovs, k_prs, k_untouched, funcs[fn_idx].blocks@[b_idx].inst_hints@.len() as nat, single_trace,
        ),
        forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env,
                spec_instantiate_rel(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                    rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                ),
            )]
            env.vars.len() >= (funcs[fn_idx].num_func_vars as nat)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_steps_hold_prefix(
                    funcs[fn_idx].blocks@[b_idx].nodes@,
                    funcs[fn_idx].blocks@[b_idx].steps@,
                    funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                    env,
                )
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
            ==> ({
                let rel_base = spec_instantiate_rel(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                    rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                );
                let rel_pre = spec_with_pub_ranges(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, rel_base,
                );
                spec_step_inst_ct(term_inst, term_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(funcs[fn_idx].func_nodes@, funcs[fn_idx].ret_addr_node as nat, env)
                            && spec_step_obs_ct(term_inst, term_len, rel_pre).mem_write.is_none()
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (funcs[fn_idx].num_exit_vars as nat)
                                && spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, spec_func_exit_postconditions(funcs[fn_idx], use_alt_exit), exit_env)
                                && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx), use_alt_exit, exit_env), rel_step)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(term_inst, term_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(term_inst, term_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> spec_func_region_invs_hold(funcs[fn_idx], exit_env, s_post))
                    })
            }),
    ensures
        spec_m3_block_local_sound_core(funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let nh: nat = block.inst_hints@.len() as nat;
    let m: nat = (nh + 1) as nat;
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==>
                    s1_m.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                    && s2_m.rip == s1_m.rip
                    && (exists|use_alt: bool, exit_env: PubEnv|
                        spec_func_exit_ok(func, use_alt)
                        && exit_env.vars.len() >= (func.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(func, use_alt), exit_env)
                        && (use_alt ==> (
                            spec_mask_subset(spec_eff_m3_func_alt_exit_untouched(m3_func_opt), spec_eff_m3_untouched(m3_func_opt, b_idx))
                            && spec_untouched_mem_holds(
                                func.func_nodes@, func.regions@, spec_eff_m3_func_alt_exit_untouched(m3_func_opt), exit_env, s1, s1_m,
                            )
                            && spec_untouched_mem_holds(
                                func.func_nodes@, func.regions@, spec_eff_m3_func_alt_exit_untouched(m3_func_opt), exit_env, s2, s2_m,
                            )
                        ))
                        && #[trigger] rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env1, s1_m)
                        && rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env2, s2_m)
                        && spec_func_region_invs_hold(func, exit_env, s1_m)
                        && spec_func_region_invs_hold(func, exit_env, s2_m))
            })
        )
    by {
        lemma_m3_block_finish_pre_term(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            env, param_env1, param_env2, ext_tape, s1, s2, single_trace,
        );
        let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
        let ext = spec_ext_head(spec_ext_drop(ext_tape, nh));
        let s1_dma = spec_apply_dma(tr1_nh.final_state, ext.dma_writes);
        let s2_dma = spec_apply_dma(tr2_nh.final_state, ext.dma_writes);
        let rn1 = spec_collect_releases_at_rip(rps, s1_dma).unwrap();
        let rn2 = spec_collect_releases_at_rip(rps, s2_dma).unwrap();

        let env1_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env1, s1_dma, s1_dma,
        );
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env1_rel));
        let rel1_pre = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env1_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env1_rel),
        );
        let rel1_step = spec_step_inst_ct(term_inst, term_len, rel1_pre).unwrap();
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel1_pre, rel1_step, param_env1, s1_dma);
        let (s1_m, o1_m) = eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap();

        let env2_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env2, param_env2, s2_dma, s2_dma,
        );
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env2_rel));
        let rel2_pre = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env2_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env2_rel),
        );
        let rel2_step = spec_step_inst_ct(term_inst, term_len, rel2_pre).unwrap();
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel2_pre, rel2_step, param_env2, s2_dma);
        let (s2_m, o2_m) = eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap();

        if tr1_nh.released == tr2_nh.released && rn1 == rn2 {
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            );
            assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_rel));
            let rel_pre = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            assert(o1_m == o2_m && s1_m.rip == s2_m.rip);
        }

        lemma_m3_block_finish_step_clauses(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            term_inst, term_len, env, param_env1, param_env2, ext_tape, s1, s2,
            env1_rel, env2_rel, o1_m, o2_m, s1_m, s2_m, single_trace,
        );

        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some());
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some());
        let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
        let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
        if tr1_m.released == tr2_m.released {
            assert(tr1_m.released.add(Seq::<ReleasedValue>::empty()) == tr2_m.released.add(Seq::<ReleasedValue>::empty()));
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            ) && spec_expected_irq_matches(func, s1_dma)
                && spec_expected_irq_matches(func, s2_dma)
                && spec_isr_frame_inv_holds(func, er, s1_dma)
                && spec_isr_frame_inv_holds(func, er, s2_dma);
            assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_rel));
            let rel_pre = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            assert(rel_matches(rel_step, param_env1, s1_m));
            assert(rel_matches(rel_step, param_env2, s2_m));
            lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, env_rel);
            lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, env);
            lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, func.ret_addr_node as nat, env_rel, env);
            let exit_env = choose|exit_env: PubEnv|
                exit_env.vars.len() >= (func.num_exit_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env_rel)
                && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(func, use_alt_exit), exit_env)
                && #[trigger] rel_subsumes(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt_exit, exit_env), rel_step)
                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, e_in: ExtStepInput|
                    #![trigger eval_inst_ext_spec(term_inst, term_len, e_in, s_pre), rel_matches(rel_step, param_env, s_post)]
                    spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_rel, s_pre)
                        && rel_matches(rel_pre, param_env, s_pre)
                        && eval_inst_ext_spec(term_inst, term_len, e_in, s_pre)
                            == Some((s_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                        && rel_matches(rel_step, param_env, s_post)
                    ==> spec_func_region_invs_hold(func, exit_env, s_post));
            let rel_exit = spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt_exit, exit_env);
            lemma_rel_subsumes_matches(rel_exit, rel_step, param_env1, s1_m);
            lemma_rel_subsumes_matches(rel_exit, rel_step, param_env2, s2_m);
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env));
            assert(rel_matches(rel_exit, param_env1, s1_m));
            if use_alt_exit {
                let obs_ret = spec_step_obs_ct(term_inst, term_len, rel_pre);
                assert(obs_ret.mem_write.is_none());
                crate::isa::semantics::lemma_eval_inst_mem_write_frame(term_inst, term_len, ext, s1_dma);
                crate::isa::semantics::lemma_eval_inst_mem_write_frame(term_inst, term_len, ext, s2_dma);
                assert(s1_m.mem == s1_dma.mem && s2_m.mem == s2_dma.mem);
                let alt_u = spec_eff_m3_func_alt_exit_untouched(m3_func_opt);
                lemma_mask_subset_trans(alt_u, k_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx));
                lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
                assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
                assert forall|a: u64|
                    #[trigger] spec_addr_in_region_mask(func.func_nodes@, func.regions@, alt_u, exit_env, a)
                implies s1_m.mem[a] == s1.mem[a] && s2_m.mem[a] == s2.mem[a] by {
                    lemma_untouched_mask_prefix_env_eq(
                        entry_fn, func.num_func_vars as nat, func.func_nodes@, block.nodes@, func.regions@, alt_u, exit_env, env, a,
                    );
                    lemma_untouched_mem_holds_subset(
                        block.nodes@, func.regions@, alt_u, k_untouched, env, s1, s1_dma,
                    );
                    lemma_untouched_mem_holds_subset(
                        block.nodes@, func.regions@, alt_u, k_untouched, env, s2, s2_dma,
                    );
                };
            }
        }
    };
}

/// Completes `spec_m3_block_local_sound` for `Iretq` terminators.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_m3_block_finish_iretq_term(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    rel_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    k_untouched: u64,
    k_cur_var: u16,
    rel_cur_var: u16,
    witnesses: Seq<ReleaseWitness>,
    term_inst: X86Inst,
    term_len: u64,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        !funcs[fn_idx].uses_simd,
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        spec_func_exit_ok(funcs[fn_idx], false),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        funcs[fn_idx].blocks@[b_idx].num_vars < 65535,
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_untouched_mask_wf(k_untouched, funcs[fn_idx].regions@),
        spec_mask_subset(k_untouched, spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx)),
        spec_abs_regs_wf(k_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(k_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_wf(k_ovs, funcs[fn_idx].regions@.len() as int, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_default_compat(funcs[fn_idx].regions@, k_ovs),
        spec_pub_ranges_wf(k_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_abs_regs_wf(rel_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(rel_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_pub_ranges_wf(rel_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Iretq(_) => true,
            _ => false,
        },
        spec_fetch_decode(code, code_base, rel_core.rip) == Some((term_inst, term_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(
                funcs[fn_idx].blocks@[b_idx].nodes@,
                funcs[fn_idx].blocks@[b_idx].steps@,
                funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                e,
            ),
        spec_m3_releases_step_ok(
            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
            funcs[fn_idx].blocks@[b_idx].steps@, rdata_base, rdata, k_ovs,
            StepBlockCtx {
                num_entry_vars: funcs[fn_idx].blocks@[b_idx].num_entry_vars,
                fresh_vars: funcs[fn_idx].blocks@[b_idx].fresh_vars,
                region_invs: funcs[fn_idx].region_invs,
            },
            k_core, rel_core, k_prs, rel_prs, k_cur_var, rel_cur_var, rps, witnesses,
        ),
        spec_m3_block_hints_inv(
            funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], spec_eff_m3_block_opt_of(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx),
            code, code_base, rps, rdata_base, rdata,
            k_core, k_ovs, k_prs, k_untouched, funcs[fn_idx].blocks@[b_idx].inst_hints@.len() as nat, single_trace,
        ),
        forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env,
                spec_instantiate_rel(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                    rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                ),
            )]
            env.vars.len() >= (funcs[fn_idx].num_func_vars as nat)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_steps_hold_prefix(
                    funcs[fn_idx].blocks@[b_idx].nodes@,
                    funcs[fn_idx].blocks@[b_idx].steps@,
                    funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                    env,
                )
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
            ==> ({
                let rel_base = spec_instantiate_rel(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                    rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                );
                let rel_pre = spec_with_pub_ranges(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, rel_base,
                );
                spec_step_inst_ct(term_inst, term_len, rel_pre).is_some()
                    && ({
                        let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
                        rel_step.rip == spec_eval_node(funcs[fn_idx].func_nodes@, funcs[fn_idx].ret_addr_node as nat, env)
                            && exists|exit_env: PubEnv|
                                exit_env.vars.len() >= (funcs[fn_idx].num_exit_vars as nat)
                                && #[trigger] spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, exit_env, env)
                                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].postconditions@, exit_env)
                                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, ext: ExtStepInput|
                                    #![trigger eval_inst_ext_spec(term_inst, term_len, ext, s_pre), rel_matches(rel_step, param_env, s_post)]
                                    spec_region_invs_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, env, s_pre)
                                        && spec_isr_frame_inv_holds(funcs[fn_idx], env, s_pre)
                                        && rel_matches(rel_pre, param_env, s_pre)
                                        && eval_inst_ext_spec(term_inst, term_len, ext, s_pre)
                                            == Some((s_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                                        && rel_matches(rel_step, param_env, s_post)
                                    ==> rel_matches(spec_eff_m3_func_exit_rel_k(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx), false, exit_env), param_env, s_post)
                                        && spec_func_region_invs_hold(funcs[fn_idx], exit_env, s_post))
                    })
            }),
    ensures
        spec_m3_block_local_sound_core(funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
    let nh: nat = block.inst_hints@.len() as nat;
    let m: nat = (nh + 1) as nat;
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==>
                    s1_m.rip == spec_eval_node(func.func_nodes@, func.ret_addr_node as nat, env)
                    && s2_m.rip == s1_m.rip
                    && (exists|use_alt: bool, exit_env: PubEnv|
                        spec_func_exit_ok(func, use_alt)
                        && exit_env.vars.len() >= (func.num_exit_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, spec_func_exit_postconditions(func, use_alt), exit_env)
                        && (use_alt ==> (
                            spec_mask_subset(spec_eff_m3_func_alt_exit_untouched(m3_func_opt), spec_eff_m3_untouched(m3_func_opt, b_idx))
                            && spec_untouched_mem_holds(
                                func.func_nodes@, func.regions@, spec_eff_m3_func_alt_exit_untouched(m3_func_opt), exit_env, s1, s1_m,
                            )
                            && spec_untouched_mem_holds(
                                func.func_nodes@, func.regions@, spec_eff_m3_func_alt_exit_untouched(m3_func_opt), exit_env, s2, s2_m,
                            )
                        ))
                        && #[trigger] rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env1, s1_m)
                        && rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, use_alt, exit_env), param_env2, s2_m)
                        && spec_func_region_invs_hold(func, exit_env, s1_m)
                        && spec_func_region_invs_hold(func, exit_env, s2_m))
            })
        )
    by {
        lemma_m3_block_finish_pre_term(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            env, param_env1, param_env2, ext_tape, s1, s2, single_trace,
        );
        let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
        let ext = spec_ext_head(spec_ext_drop(ext_tape, nh));
        let s1_dma = spec_apply_dma(tr1_nh.final_state, ext.dma_writes);
        let s2_dma = spec_apply_dma(tr2_nh.final_state, ext.dma_writes);
        let rn1 = spec_collect_releases_at_rip(rps, s1_dma).unwrap();
        let rn2 = spec_collect_releases_at_rip(rps, s2_dma).unwrap();

        let env1_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env1, s1_dma, s1_dma,
        );
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env1_rel));
        let rel1_pre = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env1_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env1_rel),
        );
        let rel1_step = spec_step_inst_ct(term_inst, term_len, rel1_pre).unwrap();
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel1_pre, rel1_step, param_env1, s1_dma);
        let (s1_m, o1_m) = eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap();

        let env2_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env2, param_env2, s2_dma, s2_dma,
        );
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env2_rel));
        let rel2_pre = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env2_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env2_rel),
        );
        let rel2_step = spec_step_inst_ct(term_inst, term_len, rel2_pre).unwrap();
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel2_pre, rel2_step, param_env2, s2_dma);
        let (s2_m, o2_m) = eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap();

        if tr1_nh.released == tr2_nh.released && rn1 == rn2 {
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            );
            assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_rel));
            let rel_pre = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            assert(o1_m == o2_m && s1_m.rip == s2_m.rip);
        }

        lemma_m3_block_finish_step_clauses(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            term_inst, term_len, env, param_env1, param_env2, ext_tape, s1, s2,
            env1_rel, env2_rel, o1_m, o2_m, s1_m, s2_m, single_trace,
        );

        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).is_some());
        assert(spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).is_some());
        let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
        let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
        if tr1_m.released == tr2_m.released {
            assert(tr1_m.released.add(Seq::<ReleasedValue>::empty()) == tr2_m.released.add(Seq::<ReleasedValue>::empty()));
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            ) && spec_expected_irq_matches(func, s1_dma)
                && spec_expected_irq_matches(func, s2_dma)
                && spec_isr_frame_inv_holds(func, er, s1_dma)
                && spec_isr_frame_inv_holds(func, er, s2_dma);
            assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_rel));
            let rel_pre = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            assert(rel_matches(rel_step, param_env1, s1_m));
            assert(rel_matches(rel_step, param_env2, s2_m));
            lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, env_rel);
            lemma_eval_node_prefix(entry_fn, func.func_nodes@, func.ret_addr_node as nat, env);
            lemma_eval_node_env_prefix(entry_fn, func.num_func_vars as nat, func.ret_addr_node as nat, env_rel, env);
            let exit_env = choose|exit_env: PubEnv|
                exit_env.vars.len() >= (func.num_exit_vars as nat)
                && #[trigger] spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env_rel)
                && spec_all_constraints_hold(func.func_nodes@, func.postconditions@, exit_env)
                && (forall|s_pre: SpecConcreteState, s_post: SpecConcreteState, param_env: Seq<u8>, e_in: ExtStepInput|
                    #![trigger eval_inst_ext_spec(term_inst, term_len, e_in, s_pre), rel_matches(rel_step, param_env, s_post)]
                    spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_rel, s_pre)
                        && spec_isr_frame_inv_holds(func, env_rel, s_pre)
                        && rel_matches(rel_pre, param_env, s_pre)
                        && eval_inst_ext_spec(term_inst, term_len, e_in, s_pre)
                            == Some((s_post, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                        && rel_matches(rel_step, param_env, s_post)
                    ==> rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, false, exit_env), param_env, s_post)
                        && spec_func_region_invs_hold(func, exit_env, s_post));
            assert(eval_inst_ext_spec(term_inst, term_len, ext, s1_dma) == Some((s1_m, spec_step_obs_ct(term_inst, term_len, rel_pre))));
            assert(eval_inst_ext_spec(term_inst, term_len, ext, s2_dma) == Some((s2_m, spec_step_obs_ct(term_inst, term_len, rel_pre))));
            assert(spec_env_agrees_func_prefix(func.num_func_vars as nat, exit_env, env));
            assert(rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, false, exit_env), param_env1, s1_m));
            assert(rel_matches(spec_eff_m3_func_exit_rel_k(func, m3_func_opt, false, exit_env), param_env2, s2_m));
        }
    };
}

/// Completes `spec_m3_block_local_sound` for `Call` terminators.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_m3_block_finish_call_term(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    cc: CallCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    rel_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    k_untouched: u64,
    k_cur_var: u16,
    rel_cur_var: u16,
    witnesses: Seq<ReleaseWitness>,
    term_inst: X86Inst,
    term_len: u64,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        !funcs[fn_idx].uses_simd,
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        funcs[fn_idx].blocks@[b_idx].num_vars < 65535,
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_untouched_mask_wf(k_untouched, funcs[fn_idx].regions@),
        spec_mask_subset(k_untouched, spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx)),
        spec_abs_regs_wf(k_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(k_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_wf(k_ovs, funcs[fn_idx].regions@.len() as int, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_default_compat(funcs[fn_idx].regions@, k_ovs),
        spec_pub_ranges_wf(k_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_abs_regs_wf(rel_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(rel_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_pub_ranges_wf(rel_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        funcs[fn_idx].blocks@[b_idx].term == BlockTermCert::Call(cc),
        funcs[fn_idx].isr_frame_region.is_none(),
        fn_idx < (cc.callee_idx as int),
        (cc.callee_idx as int) < funcs.len(),
        spec_fetch_decode(code, code_base, rel_core.rip) == Some((term_inst, term_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(
                funcs[fn_idx].blocks@[b_idx].nodes@,
                funcs[fn_idx].blocks@[b_idx].steps@,
                funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                e,
            ),
        spec_m3_releases_step_ok(
            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
            funcs[fn_idx].blocks@[b_idx].steps@, rdata_base, rdata, k_ovs,
            StepBlockCtx {
                num_entry_vars: funcs[fn_idx].blocks@[b_idx].num_entry_vars,
                fresh_vars: funcs[fn_idx].blocks@[b_idx].fresh_vars,
                region_invs: funcs[fn_idx].region_invs,
            },
            k_core, rel_core, k_prs, rel_prs, k_cur_var, rel_cur_var, rps, witnesses,
        ),
        spec_m3_block_hints_inv(
            funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], spec_eff_m3_block_opt_of(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx),
            code, code_base, rps, rdata_base, rdata,
            k_core, k_ovs, k_prs, k_untouched, funcs[fn_idx].blocks@[b_idx].inst_hints@.len() as nat, single_trace,
        ),
        forall|env: PubEnv|
            #![trigger spec_with_pub_ranges(
                funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env,
                spec_instantiate_rel(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                    rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                ),
            )]
            env.vars.len() == (funcs[fn_idx].blocks@[b_idx].num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, env)
                && spec_block_fresh_invs_ok(funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], env)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
            ==> spec_step_inst_ct(
                term_inst, term_len,
                spec_with_pub_ranges(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env,
                    spec_instantiate_rel(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                        rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                    ),
                ),
            ).is_some(),
        forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState|
            #![trigger
                rel_matches(spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(term_inst, term_len, ext, s1_pre),
                rel_matches(spec_step_inst_ct(term_inst, term_len, spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env))).unwrap(), param_env1, s1_m),
                rel_matches(spec_step_inst_ct(term_inst, term_len, spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env))).unwrap(), param_env2, s2_m)
            ]
            env.vars.len() == (funcs[fn_idx].blocks@[b_idx].num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, env)
                && spec_block_fresh_invs_ok(funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], env)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
                && ({
                    let rel_base = spec_instantiate_rel(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                        rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                    );
                    let rel_pre = spec_with_pub_ranges(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, rel_base,
                    );
                    let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
                    rel_matches(rel_pre, param_env1, s1_pre)
                        && rel_matches(rel_pre, param_env2, s2_pre)
                        && spec_region_invs_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, env, s1_pre)
                        && spec_region_invs_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, env, s2_pre)
                        && spec_expected_irq_matches(funcs[fn_idx], s1_pre)
                        && spec_expected_irq_matches(funcs[fn_idx], s2_pre)
                        && eval_inst_ext_spec(term_inst, term_len, ext, s1_pre)
                            == Some((s1_m, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                        && eval_inst_ext_spec(term_inst, term_len, ext, s2_pre)
                            == Some((s2_m, spec_step_obs_ct(term_inst, term_len, rel_pre)))
                        && rel_matches(rel_step, param_env1, s1_m)
                        && rel_matches(rel_step, param_env2, s2_m)
                        && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                })
            ==> exists|pre_call_untouched: u64, env_cal: PubEnv|
                spec_mask_subset(pre_call_untouched, k_untouched)
                && spec_untouched_mem_holds(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, pre_call_untouched, env, s1_pre, s1_m,
                )
                && spec_untouched_mem_holds(
                    funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, pre_call_untouched, env, s2_pre, s2_m,
                )
                && #[trigger] spec_m3_call_witness_valid(
                    funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx),
                    funcs[cc.callee_idx as int], spec_m3_opt_at(m3_funcs_opt, cc.callee_idx as int),
                    rdata_base, rdata, env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_cal,
                ),
    ensures
        spec_m3_block_local_sound_core(funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let nh: nat = block.inst_hints@.len() as nat;
    let m: nat = (nh + 1) as nat;
    let cidx = cc.callee_idx as int;
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==>
                    func.isr_frame_region.is_none()
                    && fn_idx < cidx
                    && cidx < funcs.len()
                                        && exists|pre_call_untouched: u64, env_cal: PubEnv|
                        spec_mask_subset(pre_call_untouched, k_untouched)
                        && spec_untouched_mem_holds(
                            block.nodes@, func.regions@, pre_call_untouched, env, s1, s1_m,
                        )
                        && spec_untouched_mem_holds(
                            block.nodes@, func.regions@, pre_call_untouched, env, s2, s2_m,
                        )
                        && #[trigger] spec_m3_call_witness_valid(
                            func, m3_func_opt, funcs[cidx], spec_m3_opt_at(m3_funcs_opt, cidx), rdata_base, rdata,
                            env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_cal,
                        )
            })
        )
    by {
        lemma_m3_block_finish_pre_term(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            env, param_env1, param_env2, ext_tape, s1, s2, single_trace,
        );
        let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
        let ext = spec_ext_head(spec_ext_drop(ext_tape, nh));
        let s1_dma = spec_apply_dma(tr1_nh.final_state, ext.dma_writes);
        let s2_dma = spec_apply_dma(tr2_nh.final_state, ext.dma_writes);
        let rn1 = spec_collect_releases_at_rip(rps, s1_dma).unwrap();
        let rn2 = spec_collect_releases_at_rip(rps, s2_dma).unwrap();

        let env1_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env1, s1_dma, s1_dma,
        );
        let rel1_pre = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env1_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env1_rel),
        );
        let rel1_step = spec_step_inst_ct(term_inst, term_len, rel1_pre).unwrap();
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel1_pre, rel1_step, param_env1, s1_dma);
        let (s1_m, o1_m) = eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap();

        let env2_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env2, param_env2, s2_dma, s2_dma,
        );
        let rel2_pre = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env2_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env2_rel),
        );
        let rel2_step = spec_step_inst_ct(term_inst, term_len, rel2_pre).unwrap();
        lemma_step_ext_single_refinement(term_inst, term_len, ext, rel2_pre, rel2_step, param_env2, s2_dma);
        let (s2_m, o2_m) = eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap();

        if tr1_nh.released == tr2_nh.released && rn1 == rn2 {
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            );
            let rel_pre = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            assert(o1_m == o2_m && s1_m.rip == s2_m.rip);
        }

        lemma_m3_block_finish_step_clauses(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            term_inst, term_len, env, param_env1, param_env2, ext_tape, s1, s2,
            env1_rel, env2_rel, o1_m, o2_m, s1_m, s2_m, single_trace,
        );

        let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
        let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
        if tr1_m.released == tr2_m.released {
            assert(tr1_m.released.add(Seq::<ReleasedValue>::empty()) == tr2_m.released.add(Seq::<ReleasedValue>::empty()));
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            );
            let rel_pre = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_step = spec_step_inst_ct(term_inst, term_len, rel_pre).unwrap();
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            let (pre_call_untouched, env_cal) = choose|pre_call_untouched: u64, ec: PubEnv|
                spec_mask_subset(pre_call_untouched, k_untouched)
                && spec_untouched_mem_holds(
                    block.nodes@, func.regions@, pre_call_untouched, env_rel, s1_dma, s1_m,
                )
                && spec_untouched_mem_holds(
                    block.nodes@, func.regions@, pre_call_untouched, env_rel, s2_dma, s2_m,
                )
                && #[trigger] spec_m3_call_witness_valid(
                    func, m3_func_opt, funcs[cidx], spec_m3_opt_at(m3_funcs_opt, cidx), rdata_base, rdata,
                    env_rel, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, ec,
                );
            lemma_mask_subset_trans(pre_call_untouched, k_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx));
            let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
            lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
            assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
            assert forall|a: u64|
                #[trigger] spec_addr_in_region_mask(block.nodes@, func.regions@, pre_call_untouched, env, a)
            implies s1_m.mem[a] == s1.mem[a] && s2_m.mem[a] == s2.mem[a] by {
                lemma_untouched_mask_prefix_env_eq(
                    entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, pre_call_untouched, env, env_rel, a,
                );
                lemma_untouched_mem_holds_subset(
                    block.nodes@, func.regions@, pre_call_untouched, k_untouched, env, s1, s1_dma,
                );
                lemma_untouched_mem_holds_subset(
                    block.nodes@, func.regions@, pre_call_untouched, k_untouched, env, s2, s2_dma,
                );
            };
            lemma_m3_call_witness_env_prefix(
                func, m3_func_opt, funcs[cidx], spec_m3_opt_at(m3_funcs_opt, cidx), rdata_base, rdata,
                env_rel, env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_cal,
            );
        }
    };
}

/// Completes `spec_m3_block_local_sound` for `Hlt` terminators (`irq: None` and `irq: Some`).
#[verifier::spinoff_prover]
#[verifier::rlimit(110)]
proof fn lemma_m3_block_finish_hlt_term(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    rel_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    k_untouched: u64,
    k_cur_var: u16,
    rel_cur_var: u16,
    witnesses: Seq<ReleaseWitness>,
    term_inst: X86Inst,
    term_len: u64,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        !funcs[fn_idx].uses_simd,
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        spec_m3_func_opt_wf(funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx)),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        funcs[fn_idx].blocks@[b_idx].num_vars < 65535,
        spec_regions_wf(funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_untouched_mask_wf(k_untouched, funcs[fn_idx].regions@),
        spec_mask_subset(k_untouched, spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx)),
        spec_abs_regs_wf(k_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(k_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_wf(k_ovs, funcs[fn_idx].regions@.len() as int, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_overrides_default_compat(funcs[fn_idx].regions@, k_ovs),
        spec_pub_ranges_wf(k_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_abs_regs_wf(rel_core.regs@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_sym_flags_wf(rel_core.flags, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        spec_pub_ranges_wf(rel_prs, funcs[fn_idx].regions@, funcs[fn_idx].blocks@[b_idx].nodes@.len() as int),
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Hlt(_) => true,
            _ => false,
        },
        spec_fetch_decode(code, code_base, rel_core.rip) == Some((term_inst, term_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(
                funcs[fn_idx].blocks@[b_idx].nodes@,
                funcs[fn_idx].blocks@[b_idx].steps@,
                funcs[fn_idx].blocks@[b_idx].steps@.len() as int,
                e,
            ),
        spec_m3_releases_step_ok(
            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
            funcs[fn_idx].blocks@[b_idx].steps@, rdata_base, rdata, k_ovs,
            StepBlockCtx {
                num_entry_vars: funcs[fn_idx].blocks@[b_idx].num_entry_vars,
                fresh_vars: funcs[fn_idx].blocks@[b_idx].fresh_vars,
                region_invs: funcs[fn_idx].region_invs,
            },
            k_core, rel_core, k_prs, rel_prs, k_cur_var, rel_cur_var, rps, witnesses,
        ),
        spec_m3_block_hints_inv(
            funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], spec_eff_m3_block_opt_of(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx),
            code, code_base, rps, rdata_base, rdata,
            k_core, k_ovs, k_prs, k_untouched, funcs[fn_idx].blocks@[b_idx].inst_hints@.len() as nat, single_trace,
        ),
        forall|env: PubEnv, ext: ExtStepInput|
            #![trigger spec_step_inst_ext_ct(
                term_inst, term_len, ext,
                spec_with_irq_rip(
                    spec_with_pub_ranges(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env,
                        spec_instantiate_rel(
                            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                            rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                        ),
                    ),
                    funcs[fn_idx].expected_irq_rip,
                ),
            )]
            env.vars.len() == (funcs[fn_idx].blocks@[b_idx].num_vars as nat)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, env)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
            ==> spec_step_inst_ext_ct(
                term_inst, term_len, ext,
                spec_with_irq_rip(
                    spec_with_pub_ranges(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env,
                        spec_instantiate_rel(
                            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                            rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                        ),
                    ),
                    funcs[fn_idx].expected_irq_rip,
                ),
            ).is_some(),
        forall|entry_env: PubEnv, env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput,
                s1_pre: SpecConcreteState, s2_pre: SpecConcreteState,
                s1_m: SpecConcreteState, s2_m: SpecConcreteState|
            #![trigger
                spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, env, entry_env),
                rel_matches(spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env)), param_env1, s1_pre),
                rel_matches(spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env)), param_env2, s2_pre),
                eval_inst_ext_spec(term_inst, term_len, ext, s1_pre),
                rel_matches(spec_step_inst_ext_ct(term_inst, term_len, ext, spec_with_irq_rip(spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env)), funcs[fn_idx].expected_irq_rip)).unwrap(), param_env1, s1_m),
                rel_matches(spec_step_inst_ext_ct(term_inst, term_len, ext, spec_with_irq_rip(spec_with_pub_ranges(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, spec_instantiate_rel(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env)), funcs[fn_idx].expected_irq_rip)).unwrap(), param_env2, s2_m)
            ]
            env.vars.len() == (funcs[fn_idx].blocks@[b_idx].num_vars as nat)
                && spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, env, entry_env)
                && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
                && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, env)
                && spec_all_constraints_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].blocks@[b_idx].assumptions@, env)
                && spec_regions_env_valid(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, env)
                && ({
                    let rel_base = spec_instantiate_rel(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@,
                        rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env,
                    );
                    let rel_w = spec_with_pub_ranges(
                        funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, rel_prs, env, rel_base,
                    );
                    let rel_pre = spec_with_irq_rip(rel_w, funcs[fn_idx].expected_irq_rip);
                    let rel_step = spec_step_inst_ext_ct(term_inst, term_len, ext, rel_pre).unwrap();
                    rel_matches(rel_w, param_env1, s1_pre)
                        && rel_matches(rel_w, param_env2, s2_pre)
                        && spec_expected_irq_matches(funcs[fn_idx], s1_pre)
                        && spec_expected_irq_matches(funcs[fn_idx], s2_pre)
                        && spec_region_invs_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, env, s1_pre)
                        && spec_region_invs_hold(funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, env, s2_pre)
                        && eval_inst_ext_spec(term_inst, term_len, ext, s1_pre)
                            == Some((s1_m, spec_step_obs_ext_ct(term_inst, term_len, ext, rel_pre)))
                        && eval_inst_ext_spec(term_inst, term_len, ext, s2_pre)
                            == Some((s2_m, spec_step_obs_ext_ct(term_inst, term_len, ext, rel_pre)))
                        && rel_matches(rel_step, param_env1, s1_m)
                        && rel_matches(rel_step, param_env2, s2_m)
                        && (single_trace ==> s1_pre == s2_pre && param_env1 == param_env2)
                })
            ==> (
                (exists|next_b: int, next_env: PubEnv|
                    0 <= next_b < funcs[fn_idx].blocks@.len()
                    && spec_m3_func_opt_block_lt(spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b)
                    && next_env.vars.len() >= (funcs[fn_idx].blocks@[next_b].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(funcs[fn_idx].num_func_vars as nat, next_env, entry_env)
                    && spec_all_constraints_hold(funcs[fn_idx].func_nodes@, funcs[fn_idx].preconditions@, next_env)
                    && spec_all_constraints_hold(
                        funcs[fn_idx].blocks@[next_b].nodes@,
                        funcs[fn_idx].blocks@[next_b].assumptions@.subrange(0, funcs[fn_idx].blocks@[next_b].num_entry_assumptions as int),
                        next_env,
                    )
                    && spec_regions_env_valid(funcs[fn_idx].blocks@[next_b].nodes@, funcs[fn_idx].regions@, rdata_base, rdata, next_env)
                    && spec_mask_subset(spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b), k_untouched)
                    && spec_untouched_mem_holds(
                        funcs[fn_idx].blocks@[next_b].nodes@,
                        funcs[fn_idx].regions@,
                        spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b),
                        next_env,
                        s1_pre,
                        s1_m,
                    )
                    && spec_untouched_mem_holds(
                        funcs[fn_idx].blocks@[next_b].nodes@,
                        funcs[fn_idx].regions@,
                        spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b),
                        next_env,
                        s2_pre,
                        s2_m,
                    )
                    && #[trigger] rel_matches(
                        spec_eff_m3_block_entry_rel(funcs[fn_idx], funcs[fn_idx].blocks@[next_b], spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b, next_env),
                        param_env1, s1_m,
                    )
                    && rel_matches(
                        spec_eff_m3_block_entry_rel(funcs[fn_idx], funcs[fn_idx].blocks@[next_b], spec_m3_opt_at(m3_funcs_opt, fn_idx), next_b, next_env),
                        param_env2, s2_m,
                    )
                    && spec_region_invs_hold(funcs[fn_idx].blocks@[next_b].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, next_env, s1_m)
                    && spec_region_invs_hold(funcs[fn_idx].blocks@[next_b].nodes@, funcs[fn_idx].regions@, funcs[fn_idx].region_invs@, next_env, s2_m))
                ||
                (funcs[fn_idx].isr_frame_region.is_none()
                    && exists|isr_idx: int, pre_call_untouched: u64, env_isr: PubEnv|
                        fn_idx < isr_idx
                        && isr_idx < funcs.len()
                                                && spec_mask_subset(pre_call_untouched, k_untouched)
                        && spec_untouched_mem_holds(
                            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, pre_call_untouched, env, s1_pre, s1_m,
                        )
                        && spec_untouched_mem_holds(
                            funcs[fn_idx].blocks@[b_idx].nodes@, funcs[fn_idx].regions@, pre_call_untouched, env, s2_pre, s2_m,
                        )
                        && #[trigger] spec_m3_call_witness_valid(
                            funcs[fn_idx], spec_m3_opt_at(m3_funcs_opt, fn_idx),
                            funcs[isr_idx], spec_m3_opt_at(m3_funcs_opt, isr_idx), rdata_base, rdata,
                            entry_env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_isr,
                        ))
            ),
    ensures
        spec_m3_block_local_sound_core(funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let nh: nat = block.inst_hints@.len() as nat;
    let m: nat = (nh + 1) as nat;
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= m ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= m
                    && spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
                let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
                let s1_m = tr1_m.final_state;
                let s2_m = tr2_m.final_state;
                tr1_m.released == tr2_m.released ==> (
                    (exists|next_b: int, next_env: PubEnv|
                        0 <= next_b < func.blocks@.len()
                        && spec_m3_func_opt_block_lt(m3_func_opt, next_b)
                        && next_env.vars.len() >= (func.blocks@[next_b].num_entry_vars as nat)
                        && spec_env_agrees_func_prefix(func.num_func_vars as nat, next_env, env)
                        && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, next_env)
                        && spec_all_constraints_hold(
                            func.blocks@[next_b].nodes@,
                            func.blocks@[next_b].assumptions@.subrange(0, func.blocks@[next_b].num_entry_assumptions as int),
                            next_env,
                        )
                        && spec_regions_env_valid(func.blocks@[next_b].nodes@, func.regions@, rdata_base, rdata, next_env)
                        && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, next_b), spec_eff_m3_untouched(m3_func_opt, b_idx))
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@,
                            func.regions@,
                            spec_eff_m3_untouched(m3_func_opt, next_b),
                            next_env,
                            s1,
                            s1_m,
                        )
                        && spec_untouched_mem_holds(
                            func.blocks@[next_b].nodes@,
                            func.regions@,
                            spec_eff_m3_untouched(m3_func_opt, next_b),
                            next_env,
                            s2,
                            s2_m,
                        )
                        && #[trigger] rel_matches(
                            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                            param_env1, s1_m,
                        )
                        && rel_matches(
                            spec_eff_m3_block_entry_rel(func, func.blocks@[next_b], m3_func_opt, next_b, next_env),
                            param_env2, s2_m,
                        )
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s1_m)
                        && spec_region_invs_hold(func.blocks@[next_b].nodes@, func.regions@, func.region_invs@, next_env, s2_m)
                        && spec_expected_irq_matches(func, s1_m)
                        && spec_expected_irq_matches(func, s2_m)
                        && spec_isr_frame_inv_holds(func, next_env, s1_m)
                        && spec_isr_frame_inv_holds(func, next_env, s2_m))
                    ||
                    (func.isr_frame_region.is_none()
                        && exists|isr_idx: int, pre_call_untouched: u64, env_isr: PubEnv|
                            fn_idx < isr_idx
                            && isr_idx < funcs.len()
                                                        && spec_mask_subset(pre_call_untouched, k_untouched)
                            && spec_untouched_mem_holds(
                                block.nodes@, func.regions@, pre_call_untouched, env, s1, s1_m,
                            )
                            && spec_untouched_mem_holds(
                                block.nodes@, func.regions@, pre_call_untouched, env, s2, s2_m,
                            )
                            && #[trigger] spec_m3_call_witness_valid(
                                func, m3_func_opt, funcs[isr_idx], spec_m3_opt_at(m3_funcs_opt, isr_idx), rdata_base, rdata,
                                env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_isr,
                            ))
                )
            })
        )
    by {
        lemma_m3_block_finish_pre_term(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            env, param_env1, param_env2, ext_tape, s1, s2, single_trace,
        );
        let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let tr2_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, nh).unwrap();
        let ext = spec_ext_head(spec_ext_drop(ext_tape, nh));
        let s1_dma = spec_apply_dma(tr1_nh.final_state, ext.dma_writes);
        let s2_dma = spec_apply_dma(tr2_nh.final_state, ext.dma_writes);
        let rn1 = spec_collect_releases_at_rip(rps, s1_dma).unwrap();
        let rn2 = spec_collect_releases_at_rip(rps, s2_dma).unwrap();

        let env1_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env1, s1_dma, s1_dma,
        );
        let rel1_w = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env1_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env1_rel),
        );
        let rel1_pre = spec_with_irq_rip(rel1_w, func.expected_irq_rip);
        let rel1_step = spec_step_inst_ext_ct(term_inst, term_len, ext, rel1_pre).unwrap();
        assert(rel_matches(rel1_pre, param_env1, s1_dma));
        lemma_step_ext_ct_single_refinement(term_inst, term_len, ext, rel1_pre, rel1_step, param_env1, s1_dma);
        let (s1_m, o1_m) = eval_inst_ext_spec(term_inst, term_len, ext, s1_dma).unwrap();

        let env2_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env2, param_env2, s2_dma, s2_dma,
        );
        let rel2_w = spec_with_pub_ranges(
            block.nodes@, func.regions@, rel_prs, env2_rel,
            spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env2_rel),
        );
        let rel2_pre = spec_with_irq_rip(rel2_w, func.expected_irq_rip);
        let rel2_step = spec_step_inst_ext_ct(term_inst, term_len, ext, rel2_pre).unwrap();
        assert(rel_matches(rel2_pre, param_env2, s2_dma));
        lemma_step_ext_ct_single_refinement(term_inst, term_len, ext, rel2_pre, rel2_step, param_env2, s2_dma);
        let (s2_m, o2_m) = eval_inst_ext_spec(term_inst, term_len, ext, s2_dma).unwrap();

        if tr1_nh.released == tr2_nh.released && rn1 == rn2 {
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            );
            let rel_w = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_pre = spec_with_irq_rip(rel_w, func.expected_irq_rip);
            let rel_step = spec_step_inst_ext_ct(term_inst, term_len, ext, rel_pre).unwrap();
            assert(rel_matches(rel_pre, param_env1, s1_dma));
            assert(rel_matches(rel_pre, param_env2, s2_dma));
            lemma_step_ext_ct_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_ct_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            assert(o1_m == o2_m && s1_m.rip == s2_m.rip);
        }

        lemma_m3_block_finish_step_clauses(
            func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
            k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var, witnesses,
            term_inst, term_len, env, param_env1, param_env2, ext_tape, s1, s2,
            env1_rel, env2_rel, o1_m, o2_m, s1_m, s2_m, single_trace,
        );

        let tr1_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m).unwrap();
        let tr2_m = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s2, m).unwrap();
        if tr1_m.released == tr2_m.released {
            assert(tr1_m.released.add(Seq::<ReleasedValue>::empty()) == tr2_m.released.add(Seq::<ReleasedValue>::empty()));
            assert(tr1_nh.released.add(rn1).add(Seq::<ReleasedValue>::empty())
                == tr2_nh.released.add(rn2).add(Seq::<ReleasedValue>::empty()));
            let env_rel = choose|er: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                func, block, rdata_base, rdata, rel_core, k_ovs, rel_prs, env, er, param_env1, param_env2, s1_dma, s2_dma,
            );
            let rel_w = spec_with_pub_ranges(
                block.nodes@, func.regions@, rel_prs, env_rel,
                spec_instantiate_rel(block.nodes@, func.regions@, rel_core.regs@, rel_core.flags, rel_core.rip, k_ovs, env_rel),
            );
            let rel_pre = spec_with_irq_rip(rel_w, func.expected_irq_rip);
            let rel_step = spec_step_inst_ext_ct(term_inst, term_len, ext, rel_pre).unwrap();
            lemma_step_ext_ct_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env1, s1_dma);
            lemma_step_ext_ct_single_refinement(term_inst, term_len, ext, rel_pre, rel_step, param_env2, s2_dma);
            if exists|nb: int, ne: PubEnv|
                0 <= nb < func.blocks@.len()
                && spec_m3_func_opt_block_lt(m3_func_opt, nb)
                && ne.vars.len() >= (func.blocks@[nb].num_entry_vars as nat)
                && spec_env_agrees_func_prefix(func.num_func_vars as nat, ne, env)
                && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, ne)
                && spec_all_constraints_hold(
                    func.blocks@[nb].nodes@,
                    func.blocks@[nb].assumptions@.subrange(0, func.blocks@[nb].num_entry_assumptions as int),
                    ne,
                )
                && spec_regions_env_valid(func.blocks@[nb].nodes@, func.regions@, rdata_base, rdata, ne)
                && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, nb), k_untouched)
                && spec_untouched_mem_holds(
                    func.blocks@[nb].nodes@,
                    func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, nb),
                    ne,
                    s1_dma,
                    s1_m,
                )
                && spec_untouched_mem_holds(
                    func.blocks@[nb].nodes@,
                    func.regions@,
                    spec_eff_m3_untouched(m3_func_opt, nb),
                    ne,
                    s2_dma,
                    s2_m,
                )
                && #[trigger] rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func_opt, nb, ne), param_env1, s1_m)
                && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func_opt, nb, ne), param_env2, s2_m)
                && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s1_m)
                && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s2_m)
            {
                let (next_b, next_env) = choose|nb: int, ne: PubEnv|
                    0 <= nb < func.blocks@.len()
                    && spec_m3_func_opt_block_lt(m3_func_opt, nb)
                    && ne.vars.len() >= (func.blocks@[nb].num_entry_vars as nat)
                    && spec_env_agrees_func_prefix(func.num_func_vars as nat, ne, env)
                    && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, ne)
                    && spec_all_constraints_hold(
                        func.blocks@[nb].nodes@,
                        func.blocks@[nb].assumptions@.subrange(0, func.blocks@[nb].num_entry_assumptions as int),
                        ne,
                    )
                    && spec_regions_env_valid(func.blocks@[nb].nodes@, func.regions@, rdata_base, rdata, ne)
                    && spec_mask_subset(spec_eff_m3_untouched(m3_func_opt, nb), k_untouched)
                    && spec_untouched_mem_holds(
                        func.blocks@[nb].nodes@,
                        func.regions@,
                        spec_eff_m3_untouched(m3_func_opt, nb),
                        ne,
                        s1_dma,
                        s1_m,
                    )
                    && spec_untouched_mem_holds(
                        func.blocks@[nb].nodes@,
                        func.regions@,
                        spec_eff_m3_untouched(m3_func_opt, nb),
                        ne,
                        s2_dma,
                        s2_m,
                    )
                    && #[trigger] rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func_opt, nb, ne), param_env1, s1_m)
                    && rel_matches(spec_eff_m3_block_entry_rel(func, func.blocks@[nb], m3_func_opt, nb, ne), param_env2, s2_m)
                    && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s1_m)
                    && spec_region_invs_hold(func.blocks@[nb].nodes@, func.regions@, func.region_invs@, ne, s2_m);
                lemma_m3_isr_frame_inv_preserved_steps(
                    func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
                    env, next_env, param_env1, ext_tape, Seq::empty(), s1, m,
                );
                lemma_m3_isr_frame_inv_preserved_steps(
                    func, block, spec_eff_m3_block_opt_of(m3_func_opt, b_idx), code, code_base, rps, rdata_base, rdata,
                    env, next_env, param_env2, ext_tape, Seq::empty(), s2, m,
                );
                let req_mask = spec_eff_m3_untouched(m3_func_opt, next_b);
                let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
                let next_block = func.blocks@[next_b];
                lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
                lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, next_block.nodes@.len() as int);
                assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
                assert(next_block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
                lemma_mask_subset_trans(req_mask, k_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx));
                assert forall|a: u64|
                    #[trigger] spec_addr_in_region_mask(next_block.nodes@, func.regions@, req_mask, next_env, a)
                implies s1_m.mem[a] == s1.mem[a] && s2_m.mem[a] == s2.mem[a] by {
                    lemma_untouched_mask_prefix_env_eq(
                        entry_fn, func.num_func_vars as nat, next_block.nodes@, block.nodes@, func.regions@, req_mask, next_env, env, a,
                    );
                    lemma_untouched_mem_holds_subset(
                        block.nodes@, func.regions@, req_mask, k_untouched, env, s1, s1_dma,
                    );
                    lemma_untouched_mem_holds_subset(
                        block.nodes@, func.regions@, req_mask, k_untouched, env, s2, s2_dma,
                    );
                };
            } else {
                let (isr_idx, pre_call_untouched, env_isr) = choose|isr_idx: int, pre_call_untouched: u64, env_isr: PubEnv|
                    fn_idx < isr_idx
                    && isr_idx < funcs.len()
                                        && spec_mask_subset(pre_call_untouched, k_untouched)
                    && spec_untouched_mem_holds(
                        block.nodes@, func.regions@, pre_call_untouched, env_rel, s1_dma, s1_m,
                    )
                    && spec_untouched_mem_holds(
                        block.nodes@, func.regions@, pre_call_untouched, env_rel, s2_dma, s2_m,
                    )
                    && #[trigger] spec_m3_call_witness_valid(
                        func, m3_func_opt, funcs[isr_idx], spec_m3_opt_at(m3_funcs_opt, isr_idx), rdata_base, rdata,
                        env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_isr,
                    );
                assert(func.isr_frame_region.is_none());
                lemma_mask_subset_trans(pre_call_untouched, k_untouched, spec_eff_m3_untouched(m3_func_opt, b_idx));
                let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
                lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
                assert(block.nodes@.subrange(0, func.entry_func_node_len as int) =~= entry_fn);
                assert forall|a: u64|
                    #[trigger] spec_addr_in_region_mask(block.nodes@, func.regions@, pre_call_untouched, env, a)
                implies s1_m.mem[a] == s1.mem[a] && s2_m.mem[a] == s2.mem[a] by {
                    lemma_untouched_mask_prefix_env_eq(
                        entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, pre_call_untouched, env, env_rel, a,
                    );
                    lemma_untouched_mem_holds_subset(
                        block.nodes@, func.regions@, pre_call_untouched, k_untouched, env, s1, s1_dma,
                    );
                    lemma_untouched_mem_holds_subset(
                        block.nodes@, func.regions@, pre_call_untouched, k_untouched, env, s2, s2_dma,
                    );
                };
                assert(spec_m3_call_witness_valid(
                    func, m3_func_opt, funcs[isr_idx], spec_m3_opt_at(m3_funcs_opt, isr_idx), rdata_base, rdata,
                    env, param_env1, param_env2, pre_call_untouched, s1_m, s2_m, env_isr,
                ));
            }
        }
    };
}

/// Completes `spec_m3_block_local_sound` for unreachable `Ud2` terminators.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_m3_block_finish_ud2_term(
    funcs: Seq<FuncCert<'_>>,
    m3_funcs_opt: Option<Seq<M3FuncCert<'_>>>,
    fn_idx: int,
    b_idx: int,
    code: Seq<u8>,
    code_base: u64,
    rps: Seq<ReleasePointSpec>,
    rdata_base: u64,
    rdata: Seq<u8>,
    k_core: SymCoreState,
    k_ovs: Seq<TrackedMemByte>,
    k_prs: Seq<PubMemRange>,
    k_untouched: u64,
    single_trace: bool,
)
    requires
        0 <= fn_idx < funcs.len(),
        spec_m3_funcs_opt_len_eq(funcs, m3_funcs_opt),
        !funcs[fn_idx].uses_simd,
        spec_func_wf(funcs[fn_idx], rdata_base, rdata),
        0 <= b_idx < funcs[fn_idx].blocks@.len(),
        spec_m3_func_opt_block_lt(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx),
        spec_untouched_mask_wf(k_untouched, funcs[fn_idx].regions@),
        spec_mask_subset(k_untouched, spec_eff_m3_untouched(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx)),
        match funcs[fn_idx].blocks@[b_idx].term {
            BlockTermCert::Ud2Unreachable(_) => true,
            _ => false,
        },
        spec_m3_block_hints_inv(
            funcs[fn_idx], funcs[fn_idx].blocks@[b_idx], spec_eff_m3_block_opt_of(spec_m3_opt_at(m3_funcs_opt, fn_idx), b_idx),
            code, code_base, rps, rdata_base, rdata,
            k_core, k_ovs, k_prs, k_untouched, funcs[fn_idx].blocks@[b_idx].inst_hints@.len() as nat, single_trace,
        ),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && #[trigger] spec_all_constraints_hold(
                funcs[fn_idx].blocks@[b_idx].nodes@,
                funcs[fn_idx].blocks@[b_idx].assumptions@,
                e,
            ) ==> false,
    ensures
        spec_m3_block_local_sound_core(funcs, m3_funcs_opt, fn_idx, b_idx, code, code_base, rdata_base, rdata, rps, single_trace),
{
    let func = funcs[fn_idx];
    let m3_func_opt = spec_m3_opt_at(m3_funcs_opt, fn_idx);
    let block = func.blocks@[b_idx];
    let nh: nat = block.inst_hints@.len() as nat;
    let m: nat = (nh + 1) as nat;
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, m)
        ]
        #![trigger
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1),
            rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env1, s1)
            && rel_matches(spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && spec_expected_irq_matches(func, s1)
            && spec_expected_irq_matches(func, s2)
            && spec_isr_frame_inv_holds(func, env, s1)
            && spec_isr_frame_inv_holds(func, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies false
    by {
        let mb_opt = spec_eff_m3_block_opt_of(m3_func_opt, b_idx);
        assert(spec_eff_m3_block_opt_entry_rel(func, block, mb_opt, env)
            == spec_eff_m3_block_entry_rel(func, block, m3_func_opt, b_idx, env));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, mb_opt, env), param_env1, s1));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, mb_opt, env), param_env2, s2));
        let _ = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh);
        let tr1_nh = spec_exec_concrete_steps(code, code_base, rps, ext_tape, s1, nh).unwrap();
        let env_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, k_core, k_ovs, k_prs,
            env, ec, param_env1, param_env1, tr1_nh.final_state, tr1_nh.final_state,
        );
        assert(spec_all_constraints_hold(block.nodes@, block.assumptions@, env_cur));
    };
}

// ============================================================================
// 4. Whole-Block & Whole-Bundle M3 Checkers (`check_m3_block_cert`, `check_m3_bundle`)
// ============================================================================

/// Lifts `spec_m3_releases_step_ok` from `rel_prs` to `op_prs` whenever every `Secret` byte
/// covered by `op_prs` was already covered by `rel_prs` under valid environments.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m3_releases_step_ok_lift_prs(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    steps: Seq<VerifiedStep>,
    rdata_base: u64,
    rdata: Seq<u8>,
    ovs: Seq<TrackedMemByte>,
    bctx: StepBlockCtx<'_>,
    pre_core: SymCoreState,
    rel_core: SymCoreState,
    k_prs: Seq<PubMemRange>,
    rel_prs: Seq<PubMemRange>,
    op_prs: Seq<PubMemRange>,
    k_cur_var: u16,
    rel_cur_var: u16,
    rps: Seq<ReleasePointSpec>,
    witnesses: Seq<ReleaseWitness>,
)
    requires
        spec_regions_wf(regions, nodes.len() as int),
        spec_overrides_wf(ovs, regions.len() as int, nodes.len() as int),
        spec_abs_regs_wf(rel_core.regs@, nodes.len() as int),
        spec_sym_flags_wf(rel_core.flags, nodes.len() as int),
        spec_pub_ranges_wf(rel_prs, regions, nodes.len() as int),
        spec_pub_ranges_wf(op_prs, regions, nodes.len() as int),
        spec_m3_releases_step_ok(
            nodes, regions, steps, rdata_base, rdata, ovs, bctx,
            pre_core, rel_core, k_prs, rel_prs, k_cur_var, rel_cur_var, rps, witnesses,
        ),
        forall|env: PubEnv, a: u64|
            spec_regions_env_valid(nodes, regions, rdata_base, rdata, env)
                && spec_steps_hold_prefix(nodes, steps, steps.len() as int, env)
                && spec_scan_region_byte(nodes, regions, ovs, env, a, 0) == SecByte::Secret
                && #[trigger] spec_addr_in_pub_ranges(nodes, regions, op_prs, env, a)
            ==> spec_addr_in_pub_ranges(nodes, regions, rel_prs, env, a),
    ensures
        spec_m3_releases_step_ok(
            nodes, regions, steps, rdata_base, rdata, ovs, bctx,
            pre_core, rel_core, k_prs, op_prs, k_cur_var, rel_cur_var, rps, witnesses,
        ),
{
    assert forall|env_v: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(
                spec_with_pub_ranges(
                    nodes, regions, k_prs, env_v,
                    spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v),
                ),
                param_env1, s1,
            ),
            rel_matches(
                spec_with_pub_ranges(
                    nodes, regions, k_prs, env_v,
                    spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v),
                ),
                param_env2, s2,
            )
        ]
        (spec_steps_hold_prefix(nodes, steps, steps.len() as int, env_v)
            && spec_regions_env_valid(nodes, regions, rdata_base, rdata, env_v)
            && env_v.vars.len() >= (rel_cur_var as nat)
            && s1.rip == pre_core.rip
            && s2.rip == pre_core.rip
            && (forall|t: int| 0 <= t < ((rel_cur_var as int) - (k_cur_var as int)) ==>
                #[trigger] env_v.vars[(k_cur_var as int) + t]
                    == spec_release_reg_vals(rps, witnesses, s1)[t])
            && rel_matches(
                spec_with_pub_ranges(
                    nodes, regions, k_prs, env_v,
                    spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v),
                ),
                param_env1, s1,
            )
            && rel_matches(
                spec_with_pub_ranges(
                    nodes, regions, k_prs, env_v,
                    spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v),
                ),
                param_env2, s2,
            ))
        implies ({
            let rel_pre_v = spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v);
            let env_out = spec_bind_releases_rw_pub_mem(nodes, regions, k_prs, op_prs, env_v, rel_pre_v.mem, s1);
            let rel_out = spec_instantiate_rel(nodes, regions, rel_core.regs@, rel_core.flags, rel_core.rip, ovs, env_out);
            let rel_w_out = spec_with_pub_ranges(nodes, regions, op_prs, env_out, rel_out);
            spec_collect_releases_at_rip(rps, s1).is_some()
                && rel_matches(rel_w_out, param_env1, s1)
                && (spec_collect_releases_at_rip(rps, s1) == spec_collect_releases_at_rip(rps, s2)
                    ==> rel_matches(rel_w_out, param_env2, s2))
        })
    by {
        let rel_pre_v = spec_instantiate_rel(nodes, regions, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_v);
        let env_out_rel = spec_bind_releases_rw_pub_mem(nodes, regions, k_prs, rel_prs, env_v, rel_pre_v.mem, s1);
        let rel_out_rel = spec_instantiate_rel(nodes, regions, rel_core.regs@, rel_core.flags, rel_core.rip, ovs, env_out_rel);
        let rel_w_rel = spec_with_pub_ranges(nodes, regions, rel_prs, env_out_rel, rel_out_rel);
        let env_out_op = spec_bind_releases_rw_pub_mem(nodes, regions, k_prs, op_prs, env_v, rel_pre_v.mem, s1);
        let rel_out_op = spec_instantiate_rel(nodes, regions, rel_core.regs@, rel_core.flags, rel_core.rip, ovs, env_out_op);
        let rel_w_op = spec_with_pub_ranges(nodes, regions, op_prs, env_out_op, rel_out_op);

        lemma_m3_post_core_same_sym(
            nodes, regions, regions, rel_core.regs@, rel_core.flags, rel_core.rip,
            ovs, ovs, Seq::<PubMemRange>::empty(), env_out_rel, env_out_op,
        );
        assert forall|r: int| 0 <= r < regions.len() implies
            spec_region_base(nodes, #[trigger] regions[r], env_out_op) == spec_region_base(nodes, regions[r], env_out_rel)
                && spec_region_len(nodes, regions[r], env_out_op) == spec_region_len(nodes, regions[r], env_out_rel)
        by {
            assert(spec_region_wf(regions[r], nodes.len() as int));
            lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env_out_op, env_out_rel);
            lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env_out_op, env_out_rel);
        };
        assert forall|a: u64| #[trigger] rel_out_op.mem_readable[a] == rel_out_rel.mem_readable[a]
            && rel_out_op.mem_writable[a] == rel_out_rel.mem_writable[a]
            && rel_out_op.mem_sink[a] == rel_out_rel.mem_sink[a]
            && rel_out_op.mem_dma[a] == rel_out_rel.mem_dma[a]
        by {
            lemma_all_u64_contains(a);
        };
        assert(rel_w_op.regs =~= rel_w_rel.regs);
        assert(rel_w_op.regs.len() == 128);
        assert(rel_w_op.flags == rel_w_rel.flags);
        assert(rel_w_op.if_flag == rel_w_rel.if_flag);
        assert(rel_w_op.rip == rel_w_rel.rip);
        assert(rel_w_op.irq_handler_rip == rel_w_rel.irq_handler_rip);
        assert(rel_flags_subsumes(rel_w_op.flags, rel_w_rel.flags));
        assert(rel_w_op.mem_readable =~= rel_w_rel.mem_readable);
        assert(rel_w_op.mem_writable =~= rel_w_rel.mem_writable);
        assert(rel_w_op.mem_sink =~= rel_w_rel.mem_sink);
        assert(rel_w_op.mem_dma =~= rel_w_rel.mem_dma);

        reveal(spec_addr_in_pub_ranges);
        assert forall|a: u64| #[trigger] rel_w_rel.mem_readable[a]
            implies sec_byte_subsumes(rel_w_op.mem[a], rel_w_rel.mem[a])
        by {
            lemma_all_u64_contains(a);
            assert(rel_pre_v.mem[a] == spec_scan_region_byte(nodes, regions, ovs, env_v, a, 0));
            lemma_addr_in_pub_ranges_same_sym(nodes, regions, op_prs, env_out_op, env_v, a);
            lemma_addr_in_pub_ranges_same_sym(nodes, regions, rel_prs, env_out_rel, env_v, a);
            if rel_pre_v.mem[a] == SecByte::Secret {
                lemma_scan_region_byte_rw_pointwise(nodes, regions, ovs, env_v, env_out_op, a, 0);
                lemma_scan_region_byte_rw_pointwise(nodes, regions, ovs, env_v, env_out_rel, a, 0);
                assert(rel_out_op.mem[a] == SecByte::Secret);
                assert(rel_out_rel.mem[a] == SecByte::Secret);
                if op_prs.len() > 0 && spec_addr_in_pub_ranges(nodes, regions, op_prs, env_out_op, a) {
                    assert(spec_addr_in_pub_ranges(nodes, regions, op_prs, env_v, a));
                    assert(spec_addr_in_pub_ranges(nodes, regions, rel_prs, env_v, a));
                    assert(rel_prs.len() > 0);
                    assert(env_out_op.rw_pub_mem[a] == env_out_rel.rw_pub_mem[a]);
                    assert(rel_w_op.mem[a] == rel_w_rel.mem[a]);
                } else {
                    assert(rel_w_op.mem[a] == SecByte::Secret);
                }
            } else {
                lemma_scan_region_byte_rw_pointwise(nodes, regions, ovs, env_v, env_out_op, a, 0);
                lemma_scan_region_byte_rw_pointwise(nodes, regions, ovs, env_v, env_out_rel, a, 0);
                assert(rel_out_op.mem[a] == rel_pre_v.mem[a]);
                assert(rel_out_rel.mem[a] == rel_pre_v.mem[a]);
                assert(rel_out_op.mem[a] != SecByte::Secret);
                assert(rel_w_op.mem[a] == rel_w_rel.mem[a]);
            }
        };
        assert(rel_subsumes(rel_w_op, rel_w_rel));
        lemma_rel_subsumes_matches(rel_w_op, rel_w_rel, param_env1, s1);
        if spec_collect_releases_at_rip(rps, s1) == spec_collect_releases_at_rip(rps, s2) {
            lemma_rel_subsumes_matches(rel_w_op, rel_w_rel, param_env2, s2);
        }
    };
}


/// Lifts `spec_m3_block_hints_inv` across one plain (`!allow_releases`) non-external step
/// from `step_sym_inst` (no `MAX_M3_REGIONS` cap, `prs = Seq::empty()`, `cur_untouched = 0`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_m3_hints_inv_step_plain_base(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    post_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    post_ovs: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    post_cur_var: u16,
    bound_load: Option<FreshLoadBind>,
    inst: X86Inst,
    inst_len: u64,
    idx: nat,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_block_header_wf(func, block),
        (code_base as int) + (code.len() as int) <= (u64::MAX as int) + 1,
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_region_invs_basic_wf(func.region_invs@, func.regions@, block.nodes@),
        spec_abs_regs_wf(pre_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(pre_core.flags, block.nodes@.len() as int),
        spec_abs_regs_wf(post_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(post_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        spec_overrides_wf(post_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, post_ovs),
        spec_fetch_decode(code, code_base, pre_core.rip) == Some((inst, inst_len)),
        !spec_is_ext_nonterm_inst(inst),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_load_bind_step_ok(
            block.nodes@, func.regions@, rdata_base, rdata, block.steps@, pre_ovs,
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_cur_var, post_cur_var, None, bound_load,
        ),
        (match bound_load {
            None => true,
            Some(flb) => (flb.addr_node as int) < block.nodes@.len()
                && spec_node_var_bound(block.nodes@, flb.addr_node as nat) <= pre_cur_var,
        }),
        (post_cur_var > pre_cur_var) ==> spec_state_var_bounds_ok(block.nodes@, func.regions@, pre_core, pre_ovs, pre_cur_var),
        forall|env_ld: PubEnv|
            #![trigger spec_instantiate_rel(
                block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_ld,
            )]
            spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_ld)
                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env_ld)
                && spec_fresh_load_env_ok(block.nodes@, func.regions@, pre_ovs, bound_load, env_ld)
            ==> ({
                let rel_pre = spec_instantiate_rel(
                    block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_ld,
                );
                spec_rel_step_post_ok(
                    block.nodes@, func.regions@, func.region_invs@, post_core, post_ovs,
                    inst, inst_len, env_ld, rel_pre,
                    spec_step_inst_ct(inst, inst_len, rel_pre),
                )
            }),
        spec_m3_block_hints_inv(
            func, block, None, code, code_base, Seq::empty(), rdata_base, rdata,
            pre_core, pre_ovs, Seq::empty(), 0u64, idx, single_trace,
        ),
    ensures
        spec_m3_block_hints_inv(
            func, block, None, code, code_base, Seq::empty(), rdata_base, rdata,
            post_core, post_ovs, Seq::empty(), 0u64, idx + 1, single_trace,
        ),
{
    let empty_rps = Seq::<ReleasePointSpec>::empty();
    let empty_prs = Seq::<PubMemRange>::empty();
    let bctx = StepBlockCtx {
        num_entry_vars: block.num_entry_vars,
        fresh_vars: block.fresh_vars,
        region_invs: func.region_invs,
    };
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1),
            rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx + 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= idx + 1 ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= idx + 1
                    && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx + 1).unwrap();
                let tr2_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx + 1).unwrap();
                tr1_n.released == tr2_n.released
                    ==> (
                        spec_untouched_mem_holds(block.nodes@, func.regions@, 0u64, env, s1, tr1_n.final_state)
                        && spec_untouched_mem_holds(block.nodes@, func.regions@, 0u64, env, s2, tr2_n.final_state)
                        && (exists|env_cur: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                            func, block, rdata_base, rdata, post_core, post_ovs, empty_prs,
                            env, env_cur, param_env1, param_env2, tr1_n.final_state, tr2_n.final_state,
                        ))
                    )
            })
        )
    by {
        assert(spec_eff_m3_block_opt_entry_rel(func, block, None, env) == spec_block_entry_rel(func, block, env));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env1, s1));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env2, s2));
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx).is_some());
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx).is_some());
        let tr1_i = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx).unwrap();
        let tr2_i = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx).unwrap();
        let s1_i = tr1_i.final_state;
        let s2_i = tr2_i.final_state;
        let ext = spec_ext_head(spec_ext_drop(ext_tape, idx));
        let s1_dma = spec_apply_dma(s1_i, ext.dma_writes);
        let s2_dma = spec_apply_dma(s2_i, ext.dma_writes);
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s1, idx);
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s2, idx);
        assert(tr1_i.released == tr2_i.released);
        let env_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, pre_ovs, empty_prs,
            env, ec, param_env1, param_env2, s1_i, s2_i,
        );
        lemma_m3_block_mid_apply_dma(
            func, block, rdata_base, rdata, pre_core, pre_ovs, empty_prs,
            env, env_cur, param_env1, param_env2, s1_i, s2_i, ext.dma_writes,
        );
        let rel_cur = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_cur);
        let env_dma = PubEnv {
            rw_pub_mem: spec_apply_dma_mem(rel_cur.mem_dma, env_cur.rw_pub_mem, ext.dma_writes),
            ..env_cur
        };
        let env_ld = match bound_load {
            None => env_dma,
            Some(flb) => {
                lemma_bind_fresh_load_preserves_block_env(
                    func, block, rdata_base, rdata, block.steps@, pre_core, pre_ovs,
                    pre_cur_var, post_cur_var, flb, env_dma, param_env1, s1_dma,
                );
                lemma_bind_fresh_load_preserves_block_env(
                    func, block, rdata_base, rdata, block.steps@, pre_core, pre_ovs,
                    pre_cur_var, post_cur_var, flb, env_dma, param_env2, s2_dma,
                );
                spec_bind_fresh_load_env(block.nodes@, func.regions@, pre_ovs, flb, env_dma)
            }
        };
        let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_ld);
        lemma_with_pub_ranges_empty(block.nodes@, func.regions@, env_dma, spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, env_dma));
        if let Some(flb) = bound_load {
            assert(rel_matches(rel_pre, param_env1, s1_dma));
            assert(rel_matches(rel_pre, param_env2, s2_dma));
            assert(spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_ld, s1_dma));
            assert(spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_ld, s2_dma));
        }
        assert(spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_ld));
        assert(spec_fresh_load_env_ok(block.nodes@, func.regions@, pre_ovs, bound_load, env_ld));
        assert(spec_rel_step_post_ok(
            block.nodes@, func.regions@, func.region_invs@, post_core, post_ovs,
            inst, inst_len, env_ld, rel_pre,
            spec_step_inst_ct(inst, inst_len, rel_pre),
        ));
        let rel_step = spec_step_inst_ct(inst, inst_len, rel_pre).unwrap();
        let env_post = spec_sync_rw_pub_mem(env_ld, rel_step.mem);
        let rel_post = spec_instantiate_rel(block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, post_ovs, env_post);
        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1_dma);
        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2_dma);
        lemma_step_ext_single_refinement(inst, inst_len, ext, rel_pre, rel_step, param_env1, s1_dma);
        lemma_step_ext_single_refinement(inst, inst_len, ext, rel_pre, rel_step, param_env2, s2_dma);
        assert(opt1.is_some() && opt2.is_some());
        assert(opt1.unwrap().1 == opt2.unwrap().1);
        lemma_rel_subsumes_matches(rel_post, rel_step, param_env1, opt1.unwrap().0);
        lemma_rel_subsumes_matches(rel_post, rel_step, param_env2, opt2.unwrap().0);
        assert(opt1.unwrap().0.rip == post_core.rip && opt2.unwrap().0.rip == post_core.rip);
        lemma_constraints_and_steps_same_sym(func.func_nodes@, func.preconditions@, Seq::empty(), env_post, env_ld);
        lemma_constraints_and_steps_same_sym(block.nodes@, block.assumptions@, block.steps@, env_post, env_ld);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, block.nodes@.len() as int);
        lemma_regions_prefix_env_invariant(entry_fn, func.num_func_vars as nat, block.nodes@, block.nodes@, func.regions@, rdata_base, rdata, env_post, env_ld);
        let drop_t = spec_ext_drop(ext_tape, idx);
        assert(spec_collect_releases_at_rip(empty_rps, s1_dma) == Some(Seq::<ReleasedValue>::empty()));
        assert(spec_collect_releases_at_rip(empty_rps, s2_dma) == Some(Seq::<ReleasedValue>::empty()));
        reveal_with_fuel(spec_exec_concrete_steps, 2);
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, drop_t, s1_i, 1).is_some());
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, drop_t, s2_i, 1).is_some());
        lemma_exec_concrete_steps_concat(code, code_base, empty_rps, ext_tape, s1, idx, 1);
        lemma_exec_concrete_steps_concat(code, code_base, empty_rps, ext_tape, s2, idx, 1);
        let tr1_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx + 1).unwrap();
        let tr2_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx + 1).unwrap();
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s1, idx + 1);
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s2, idx + 1);
        lemma_with_pub_ranges_empty(block.nodes@, func.regions@, env_post, rel_post);
        lemma_untouched_mem_holds_zero(block.nodes@, func.regions@, env, s1, tr1_n.final_state);
        lemma_untouched_mem_holds_zero(block.nodes@, func.regions@, env, s2, tr2_n.final_state);
        assert(spec_block_fresh_invs_ok(func, block, env_post)) by {
            assert(env_post.vars == env_ld.vars && env_post.pub_mem == env_ld.pub_mem);
            assert forall|j: int| 0 <= j < block.fresh_vars@.len() implies ({
                let fv = (block.num_entry_vars as int) + j;
                match #[trigger] block.fresh_vars@[j] {
                    FreshVarDecl::Unconstrained => true,
                    FreshVarDecl::RegionInv { inv_idx, .. } =>
                        spec_inv_value_ok(block.nodes@, func.regions@, func.region_invs@[inv_idx as int], env_post, env_post.vars[fv]),
                }
            }) by {
                if let FreshVarDecl::RegionInv { inv_idx, .. } = block.fresh_vars@[j] {
                    if let RegionValInvKind::PtrInRegion { target_region, .. } = func.region_invs@[inv_idx as int].kind {
                        let treg = func.regions@[target_region as int];
                        lemma_eval_node_same_sym(block.nodes@, treg.base_node as nat, env_post, env_ld);
                        lemma_eval_node_same_sym(block.nodes@, treg.len_node as nat, env_post, env_ld);
                    }
                }
            };
        };
        assert(opt1.unwrap().0 == tr1_n.final_state && opt2.unwrap().0 == tr2_n.final_state);
        assert(rel_matches(rel_step, param_env1, tr1_n.final_state));
        assert(rel_matches(rel_step, param_env2, tr2_n.final_state));
        assert(spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_post, tr1_n.final_state));
        assert(spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env_post, tr2_n.final_state));
        assert(spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, post_core, post_ovs, empty_prs,
            env, env_post, param_env1, param_env2, tr1_n.final_state, tr2_n.final_state,
        ));
    };
}

/// Lifts `spec_m3_block_hints_inv` across one plain (`!allow_releases`) external non-term step
/// (`PortIn`, `Cpuid`, `Rdtsc`, `Rdrand`, `Rdseed`) from `step_sym_ext_inst`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_m3_hints_inv_step_ext_plain(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    post_core: SymCoreState,
    ovs: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    post_cur_var: u16,
    inst: X86Inst,
    inst_len: u64,
    idx: nat,
    single_trace: bool,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        (code_base as int) + (code.len() as int) <= (u64::MAX as int) + 1,
        (rdata_base as int) + (rdata.len() as int) <= (u64::MAX as int) + 1,
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_region_invs_basic_wf(func.region_invs@, func.regions@, block.nodes@),
        spec_abs_regs_wf(pre_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(pre_core.flags, block.nodes@.len() as int),
        spec_abs_regs_wf(post_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(post_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, ovs),
        spec_is_ext_nonterm_inst(inst),
        spec_fetch_decode(code, code_base, pre_core.rip) == Some((inst, inst_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_ext_vars_decl_ok(
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_cur_var,
            post_cur_var,
        ),
        (post_cur_var > pre_cur_var) ==> spec_state_var_bounds_ok(block.nodes@, func.regions@, pre_core, ovs, pre_cur_var),
        ({
            let k_bound = ((post_cur_var as int) - (pre_cur_var as int)) as nat;
            (forall|ext: ExtStepInput| #[trigger] spec_ext_step_vals(inst, k_bound, ext).len() == k_bound)
                && (forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput, s1: SpecConcreteState, s2: SpecConcreteState|
                    #![trigger
                        eval_inst_ext_spec(inst, inst_len, ext, s1),
                        eval_inst_ext_spec(inst, inst_len, ext, s2),
                        rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env), param_env1, s1),
                        rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env), param_env2, s2)
                    ]
                    spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                        && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
                        && spec_ext_env_ok(pre_cur_var, k_bound, inst, ext, env)
                        && rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env), param_env1, s1)
                        && rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env), param_env2, s2)
                    ==> ({
                        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                        let rel_post = spec_instantiate_rel(block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env);
                        opt1.is_some()
                            && opt2.is_some()
                            && opt1.unwrap().1 == opt2.unwrap().1
                            && opt1.unwrap().0.mem == s1.mem
                            && opt2.unwrap().0.mem == s2.mem
                            && opt1.unwrap().0.rip == post_core.rip
                            && opt2.unwrap().0.rip == post_core.rip
                            && rel_matches(rel_post, param_env1, opt1.unwrap().0)
                            && rel_matches(rel_post, param_env2, opt2.unwrap().0)
                    }))
        }),
        spec_m3_block_hints_inv(
            func, block, None, code, code_base, Seq::empty(), rdata_base, rdata,
            pre_core, ovs, Seq::empty(), 0u64, idx, single_trace,
        ),
    ensures
        spec_m3_block_hints_inv(
            func, block, None, code, code_base, Seq::empty(), rdata_base, rdata,
            post_core, ovs, Seq::empty(), 0u64, idx + 1, single_trace,
        ),
{
    let empty_rps = Seq::<ReleasePointSpec>::empty();
    let empty_prs = Seq::<PubMemRange>::empty();
    let k_bound = ((post_cur_var as int) - (pre_cur_var as int)) as nat;
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1),
            rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx + 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && (single_trace ==> s1 == s2 && param_env1 == param_env2)
        implies (
            (forall|t: nat| t <= idx + 1 ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= idx + 1
                    && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx + 1).unwrap();
                let tr2_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx + 1).unwrap();
                tr1_n.released == tr2_n.released
                    ==> (
                        spec_untouched_mem_holds(block.nodes@, func.regions@, 0u64, env, s1, tr1_n.final_state)
                        && spec_untouched_mem_holds(block.nodes@, func.regions@, 0u64, env, s2, tr2_n.final_state)
                        && (exists|env_cur: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                            func, block, rdata_base, rdata, post_core, ovs, empty_prs,
                            env, env_cur, param_env1, param_env2, tr1_n.final_state, tr2_n.final_state,
                        ))
                    )
            })
        )
    by {
        assert(spec_eff_m3_block_opt_entry_rel(func, block, None, env) == spec_block_entry_rel(func, block, env));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env1, s1));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env2, s2));
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx).is_some());
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx).is_some());
        let tr1_i = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx).unwrap();
        let tr2_i = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx).unwrap();
        let s1_i = tr1_i.final_state;
        let s2_i = tr2_i.final_state;
        let ext = spec_ext_head(spec_ext_drop(ext_tape, idx));
        let s1_dma = spec_apply_dma(s1_i, ext.dma_writes);
        let s2_dma = spec_apply_dma(s2_i, ext.dma_writes);
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s1, idx);
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s2, idx);
        let env_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, ovs, empty_prs,
            env, ec, param_env1, param_env2, s1_i, s2_i,
        );
        lemma_m3_block_mid_apply_dma(
            func, block, rdata_base, rdata, pre_core, ovs, empty_prs,
            env, env_cur, param_env1, param_env2, s1_i, s2_i, ext.dma_writes,
        );
        let rel_cur = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_cur);
        let env_dma = PubEnv {
            rw_pub_mem: spec_apply_dma_mem(rel_cur.mem_dma, env_cur.rw_pub_mem, ext.dma_writes),
            ..env_cur
        };
        let vals = spec_ext_step_vals(inst, k_bound, ext);
        lemma_bind_unconstrained_vars_preserves_block_env(
            func, block, rdata_base, rdata, pre_core, ovs, pre_cur_var, post_cur_var, vals, env_dma,
        );
        let env_ext = spec_bind_ext_vars_env(env_dma, pre_cur_var, vals);
        let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_ext);
        let rel_post = spec_instantiate_rel(block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, ovs, env_ext);
        lemma_with_pub_ranges_empty(block.nodes@, func.regions@, env_dma, spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, ovs, env_dma));
        assert(spec_ext_env_ok(pre_cur_var, k_bound, inst, ext, env_ext)) by {
            assert forall|t: int| 0 <= t < vals.len() implies
                #[trigger] env_ext.vars[(pre_cur_var as int) + t] == vals[t]
            by {};
        };
        let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1_dma);
        let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2_dma);
        assert(opt1.is_some() && opt2.is_some());
        let drop_t = spec_ext_drop(ext_tape, idx);
        assert(spec_collect_releases_at_rip(empty_rps, s1_dma) == Some(Seq::<ReleasedValue>::empty()));
        assert(spec_collect_releases_at_rip(empty_rps, s2_dma) == Some(Seq::<ReleasedValue>::empty()));
        reveal_with_fuel(spec_exec_concrete_steps, 2);
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, drop_t, s1_i, 1).is_some());
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, drop_t, s2_i, 1).is_some());
        lemma_exec_concrete_steps_concat(code, code_base, empty_rps, ext_tape, s1, idx, 1);
        lemma_exec_concrete_steps_concat(code, code_base, empty_rps, ext_tape, s2, idx, 1);
        let tr1_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx + 1).unwrap();
        let tr2_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx + 1).unwrap();
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s1, idx + 1);
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s2, idx + 1);
        lemma_region_invs_hold_eq_mem(block.nodes@, func.regions@, func.region_invs@, env_ext, tr1_n.final_state, s1_dma);
        lemma_region_invs_hold_eq_mem(block.nodes@, func.regions@, func.region_invs@, env_ext, tr2_n.final_state, s2_dma);
        lemma_with_pub_ranges_empty(block.nodes@, func.regions@, env_ext, rel_post);
        lemma_untouched_mem_holds_zero(block.nodes@, func.regions@, env, s1, tr1_n.final_state);
        lemma_untouched_mem_holds_zero(block.nodes@, func.regions@, env, s2, tr2_n.final_state);
        assert(spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, post_core, ovs, empty_prs,
            env, env_ext, param_env1, param_env2, tr1_n.final_state, tr2_n.final_state,
        ));
    };
}

/// Lifts `spec_m3_block_hints_inv(..., single_trace=true)` across one `SingleTracePromote`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_m3_hints_inv_st_promote(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    prom_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    prom_cur_var: u16,
    prom: SingleTracePromote,
    idx: nat,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(pre_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(pre_core.flags, block.nodes@.len() as int),
        spec_abs_regs_wf(prom_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(prom_core.flags, block.nodes@.len() as int),
        prom_core.rip == pre_core.rip,
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        (prom_cur_var as int) == (pre_cur_var as int) + 1,
        spec_ext_vars_decl_ok(
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_cur_var,
            prom_cur_var,
        ),
        spec_state_var_bounds_ok(block.nodes@, func.regions@, pre_core, pre_ovs, pre_cur_var),
        match prom {
            SingleTracePromote::Flag { which, var_node } =>
                (var_node as usize) < block.nodes@.len()
                && block.nodes@[var_node as int] == SymNode::Var(pre_cur_var)
                && prom_core.regs@ == pre_core.regs@
                && prom_core.flags == spec_apply_st_promote_core(pre_core, prom).flags,
            SingleTracePromote::Reg { reg, width, var_node } =>
                reg < 16
                && (var_node as usize) < block.nodes@.len()
                && block.nodes@[var_node as int] == SymNode::Var(pre_cur_var)
                && prom_core.flags == pre_core.flags
                && (forall|i: int| 0 <= i < 128 ==> #[trigger] prom_core.regs@[i] == (
                    if (reg as int) * 8 <= i && i < (reg as int) * 8 + width.spec_bytes() {
                        AbsByte::PubExpr { node: var_node, byte_idx: (i - (reg as int) * 8) as u8 }
                    } else {
                        pre_core.regs@[i]
                    }
                )),
        },
        spec_m3_block_hints_inv(
            func, block, None, code, code_base, Seq::empty(), rdata_base, rdata,
            pre_core, pre_ovs, Seq::empty(), 0u64, idx, true,
        ),
    ensures
        spec_m3_block_hints_inv(
            func, block, None, code, code_base, Seq::empty(), rdata_base, rdata,
            prom_core, pre_ovs, Seq::empty(), 0u64, idx, true,
        ),
{
    let empty_rps = Seq::<ReleasePointSpec>::empty();
    let empty_prs = Seq::<PubMemRange>::empty();
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1),
            rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && s1 == s2 && param_env1 == param_env2
        implies (
            (forall|t: nat| t <= idx ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= idx
                    && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_i = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx).unwrap();
                let tr2_i = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx).unwrap();
                tr1_i.released == tr2_i.released
                    ==> (
                        spec_untouched_mem_holds(block.nodes@, func.regions@, 0u64, env, s1, tr1_i.final_state)
                        && spec_untouched_mem_holds(block.nodes@, func.regions@, 0u64, env, s2, tr2_i.final_state)
                        && (exists|env_cur: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                            func, block, rdata_base, rdata, prom_core, pre_ovs, empty_prs,
                            env, env_cur, param_env1, param_env2, tr1_i.final_state, tr2_i.final_state,
                        ))
                    )
            })
        )
    by {
        assert(spec_eff_m3_block_opt_entry_rel(func, block, None, env) == spec_block_entry_rel(func, block, env));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env1, s1));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env2, s2));
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx).is_some());
        let s_i = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx).unwrap().final_state;
        let env_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, pre_ovs, empty_prs,
            env, ec, param_env1, param_env1, s_i, s_i,
        );
        lemma_apply_st_promote_mid_env(
            func, block, rdata_base, rdata, pre_core, prom_core, pre_ovs,
            pre_cur_var, prom_cur_var, prom, env, env_cur, param_env1, s_i,
        );
    };
}

/// Lifts `spec_m3_block_hints_inv(..., single_trace=true)` across `step_sym_hw_rng_single_trace`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(clippy::too_many_arguments)]
proof fn lemma_m3_hints_inv_hw_rng_st(
    func: FuncCert<'_>,
    block: BlockCert<'_>,
    code: Seq<u8>,
    code_base: u64,
    rdata_base: u64,
    rdata: Seq<u8>,
    pre_core: SymCoreState,
    post_core: SymCoreState,
    pre_ovs: Seq<TrackedMemByte>,
    pre_cur_var: u16,
    post_cur_var: u16,
    inst: X86Inst,
    inst_len: u64,
    has_cf: bool,
    has_val: bool,
    idx: nat,
)
    requires
        spec_func_wf(func, rdata_base, rdata),
        spec_block_header_wf(func, block),
        spec_regions_wf(func.regions@, block.nodes@.len() as int),
        spec_abs_regs_wf(pre_core.regs@, block.nodes@.len() as int),
        spec_sym_flags_wf(pre_core.flags, block.nodes@.len() as int),
        spec_overrides_wf(pre_ovs, func.regions@.len() as int, block.nodes@.len() as int),
        spec_overrides_default_compat(func.regions@, pre_ovs),
        matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. }),
        spec_fetch_decode(code, code_base, pre_core.rip) == Some((inst, inst_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata, e)
            && spec_all_constraints_hold(block.nodes@, block.assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e),
        spec_ext_vars_decl_ok(
            StepBlockCtx {
                num_entry_vars: block.num_entry_vars,
                fresh_vars: block.fresh_vars,
                region_invs: func.region_invs,
            },
            pre_cur_var,
            post_cur_var,
        ),
        (post_cur_var > pre_cur_var) ==> spec_state_var_bounds_ok(block.nodes@, func.regions@, pre_core, pre_ovs, pre_cur_var),
        ({
            let k_bound = ((post_cur_var as int) - (pre_cur_var as int)) as nat;
            (forall|ext_any: ExtStepInput, s_any: SpecConcreteState|
                #[trigger] spec_hw_rng_st_vals(inst, has_cf, has_val, ext_any, s_any).len() == k_bound)
            && (forall|e: PubEnv, pe: Seq<u8>, ext_any: ExtStepInput, s_any: SpecConcreteState|
                #![trigger
                    eval_inst_ext_spec(inst, inst_len, ext_any, s_any),
                    rel_matches(
                        spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, e),
                        pe,
                        s_any,
                    )
                ]
                (spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, e)
                    && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, e)
                    && spec_hw_rng_st_env_ok(pre_cur_var, inst, has_cf, has_val, ext_any, s_any, e)
                    && rel_matches(
                        spec_instantiate_rel(block.nodes@, func.regions@, pre_core.regs@, pre_core.flags, pre_core.rip, pre_ovs, e),
                        pe,
                        s_any,
                    ))
                ==> ({
                    let opt_c = eval_inst_ext_spec(inst, inst_len, ext_any, s_any);
                    let rel_post = spec_instantiate_rel(
                        block.nodes@, func.regions@, post_core.regs@, post_core.flags, post_core.rip, pre_ovs, e,
                    );
                    opt_c.is_some()
                        && opt_c.unwrap().0.mem == s_any.mem
                        && opt_c.unwrap().0.mem_readable == s_any.mem_readable
                        && opt_c.unwrap().0.mem_writable == s_any.mem_writable
                        && opt_c.unwrap().0.mem_sink == s_any.mem_sink
                        && opt_c.unwrap().0.mem_dma == s_any.mem_dma
                        && opt_c.unwrap().1.mem_write.is_none()
                        && rel_matches(rel_post, pe, opt_c.unwrap().0)
                }))
        }),
        spec_m3_block_hints_inv(
            func, block, None, code, code_base, Seq::empty(), rdata_base, rdata,
            pre_core, pre_ovs, Seq::empty(), 0u64, idx, true,
        ),
    ensures
        spec_m3_block_hints_inv(
            func, block, None, code, code_base, Seq::empty(), rdata_base, rdata,
            post_core, pre_ovs, Seq::empty(), 0u64, idx + 1, true,
        ),
{
    let empty_rps = Seq::<ReleasePointSpec>::empty();
    let empty_prs = Seq::<PubMemRange>::empty();
    assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext_tape: Seq<ExtStepInput>, s1: SpecConcreteState, s2: SpecConcreteState|
        #![trigger
            rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1),
            rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2),
            spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx + 1)
        ]
        env.vars.len() >= (block.num_entry_vars as nat)
            && spec_pub_mem_matches_rdata(rdata_base, rdata, env.pub_mem)
            && spec_all_constraints_hold(func.func_nodes@, func.preconditions@, env)
            && spec_all_constraints_hold(
                block.nodes@,
                block.assumptions@.subrange(0, block.num_entry_assumptions as int),
                env,
            )
            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata, env)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env1, s1)
            && rel_matches(spec_block_entry_rel(func, block, env), param_env2, s2)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s1)
            && spec_region_invs_hold(block.nodes@, func.regions@, func.region_invs@, env, s2)
            && s1 == s2 && param_env1 == param_env2
        implies (
            (forall|t: nat| t <= idx + 1 ==> (
                #[trigger] spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).is_some()
                && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).is_some()
            ))
            && (forall|t: nat, suf1: Seq<ReleasedValue>, suf2: Seq<ReleasedValue>|
                #![trigger
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1),
                    spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ]
                t <= idx + 1
                    && spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap().released.add(suf1)
                        == spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap().released.add(suf2)
                ==> ({
                    let tr1 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, t).unwrap();
                    let tr2 = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, t).unwrap();
                    tr1.released == tr2.released
                        && suf1 == suf2
                        && tr1.obs == tr2.obs
                        && tr1.final_state.rip == tr2.final_state.rip
                }))
            && ({
                let tr1_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx + 1).unwrap();
                let tr2_n = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s2, idx + 1).unwrap();
                tr1_n.released == tr2_n.released
                    ==> (
                        spec_untouched_mem_holds(block.nodes@, func.regions@, 0u64, env, s1, tr1_n.final_state)
                        && spec_untouched_mem_holds(block.nodes@, func.regions@, 0u64, env, s2, tr2_n.final_state)
                        && (exists|env_cur: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
                            func, block, rdata_base, rdata, post_core, pre_ovs, empty_prs,
                            env, env_cur, param_env1, param_env2, tr1_n.final_state, tr2_n.final_state,
                        ))
                    )
            })
        )
    by {
        assert(spec_eff_m3_block_opt_entry_rel(func, block, None, env) == spec_block_entry_rel(func, block, env));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env1, s1));
        assert(rel_matches(spec_eff_m3_block_opt_entry_rel(func, block, None, env), param_env2, s2));
        assert(spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx).is_some());
        let s_i = spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx).unwrap().final_state;
        let env_cur = choose|ec: PubEnv| #[trigger] spec_m3_block_mid_env_valid(
            func, block, rdata_base, rdata, pre_core, pre_ovs, empty_prs,
            env, ec, param_env1, param_env1, s_i, s_i,
        );
        lemma_extend_block_hw_rng_st(
            func, block, code, code_base, rdata_base, rdata,
            pre_core, post_core, pre_ovs, pre_cur_var, post_cur_var,
            inst, inst_len, has_cf, has_val, env, env_cur, param_env1, ext_tape, s1, idx,
        );
        lemma_exec_steps_empty_rps_no_releases(code, code_base, ext_tape, s1, idx + 1);
        lemma_untouched_mem_holds_zero(block.nodes@, func.regions@, env, s1, spec_exec_concrete_steps(code, code_base, empty_rps, ext_tape, s1, idx + 1).unwrap().final_state);
    };
}

/// Unified terminator dispatch proving `spec_symbolic_block_local_sound` across M1, M2, and M3.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
#[allow(clippy::too_many_arguments)]
fn check_block_term_dispatch(
    funcs: &[FuncCert<'_>],
    m3_funcs: Option<&[M3FuncCert<'_>]>,
    fn_idx: usize,
    b_idx: usize,
    rps: &[ReleasePointSpec],
    code: &[u8],
    code_base: u64,
    rdata_base: u64,
    rdata: &[u8],
    var_bounds: &[u16; MAX_BLOCK_NODES],
    bctx: StepBlockCtx<'_>,
    mut core: SymCoreState,
    mut overrides: [TrackedMemByte; MAX_OVERRIDES],
    mut ov_len: usize,
    mut pub_ranges: [PubMemRange; MAX_PUB_RANGES],
    mut pr_len: usize,
    mut cur_var: u16,
    term_inst: X86Inst,
    term_len: u64,
    term_w: &[ReleaseWitness],
    k_untouched: u64,
    policy: SymbolicPolicy,
    Ghost(k_core): Ghost<SymCoreState>,
    Ghost(k_ovs): Ghost<Seq<TrackedMemByte>>,
    Ghost(k_prs): Ghost<Seq<PubMemRange>>,
    Ghost(k_cur_var): Ghost<u16>,
) -> (ok: bool)
    requires
        policy.spec_valid(),
        policy.allow_releases <==> m3_funcs.is_some(),
        !policy.allow_releases ==> rps@.len() == 0,
        !policy.allow_releases ==> term_w@.len() == 0,
        !policy.allow_releases ==> k_prs.len() == 0 && pr_len == 0 && k_untouched == 0u64,
        !policy.allow_releases ==> core == k_core && cur_var == k_cur_var,
        fn_idx < funcs@.len(),
        spec_m3_funcs_opt_len_eq(funcs@, spec_m3_funcs_opt_of_ref(m3_funcs)),
        forall|fi: int| 0 <= fi < funcs@.len() ==>
            spec_func_wf(#[trigger] funcs@[fi], rdata_base, rdata@)
            && spec_m3_func_opt_wf(funcs@[fi], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fi)),
        b_idx < funcs@[fn_idx as int].blocks@.len(),
        !funcs@[fn_idx as int].uses_simd,
        spec_m3_func_opt_block_lt(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int),
        match spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) {
            Some(mb) => spec_eff_m3_func_wf_block_part(funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[b_idx as int], mb, true),
            None => !policy.allow_releases,
        },
        funcs@[fn_idx as int].blocks@[b_idx as int].num_vars < 65535,
        (code_base as int) + (code@.len() as int) <= (u64::MAX as int) + 1,
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
        bctx.num_entry_vars == funcs@[fn_idx as int].blocks@[b_idx as int].num_entry_vars,
        bctx.fresh_vars == funcs@[fn_idx as int].blocks@[b_idx as int].fresh_vars,
        bctx.region_invs == funcs@[fn_idx as int].region_invs,
        forall|i: int| 0 <= i < funcs@[fn_idx as int].blocks@[b_idx as int].nodes@.len() ==>
            #[trigger] var_bounds@[i] == spec_node_var_bound(funcs@[fn_idx as int].blocks@[b_idx as int].nodes@, i as nat),
        spec_regions_wf(funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].blocks@[b_idx as int].nodes@.len() as int),
        spec_untouched_mask_wf(k_untouched, funcs@[fn_idx as int].regions@),
        spec_mask_subset(
            k_untouched,
            spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int),
        ),
        spec_region_invs_basic_wf(funcs@[fn_idx as int].region_invs@, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].blocks@[b_idx as int].nodes@),
        spec_abs_regs_wf(k_core.regs@, funcs@[fn_idx as int].blocks@[b_idx as int].nodes@.len() as int),
        spec_sym_flags_wf(k_core.flags, funcs@[fn_idx as int].blocks@[b_idx as int].nodes@.len() as int),
        spec_overrides_wf(k_ovs, funcs@[fn_idx as int].regions@.len() as int, funcs@[fn_idx as int].blocks@[b_idx as int].nodes@.len() as int),
        spec_overrides_default_compat(funcs@[fn_idx as int].regions@, k_ovs),
        k_prs.len() <= MAX_PUB_RANGES,
        spec_pub_ranges_wf(k_prs, funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].blocks@[b_idx as int].nodes@.len() as int),
        ov_len <= overrides@.len(),
        overrides@.subrange(0, ov_len as int) == k_ovs,
        pr_len <= MAX_PUB_RANGES,
        pub_ranges@.len() == MAX_PUB_RANGES,
        spec_abs_regs_wf(core.regs@, funcs@[fn_idx as int].blocks@[b_idx as int].nodes@.len() as int),
        spec_sym_flags_wf(core.flags, funcs@[fn_idx as int].blocks@[b_idx as int].nodes@.len() as int),
        spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), funcs@[fn_idx as int].regions@, funcs@[fn_idx as int].blocks@[b_idx as int].nodes@.len() as int),
        spec_fetch_decode(code@, code_base, core.rip) == Some((term_inst, term_len)),
        forall|e: PubEnv|
            spec_env_rdata_ok(rdata_base, rdata@, e)
            && spec_all_constraints_hold(funcs@[fn_idx as int].blocks@[b_idx as int].nodes@, funcs@[fn_idx as int].blocks@[b_idx as int].assumptions@, e)
            ==> #[trigger] spec_steps_hold_prefix(
                funcs@[fn_idx as int].blocks@[b_idx as int].nodes@,
                funcs@[fn_idx as int].blocks@[b_idx as int].steps@,
                funcs@[fn_idx as int].blocks@[b_idx as int].steps@.len() as int,
                e,
            ),
        spec_m3_releases_step_ok(
            funcs@[fn_idx as int].blocks@[b_idx as int].nodes@,
            funcs@[fn_idx as int].regions@,
            funcs@[fn_idx as int].blocks@[b_idx as int].steps@,
            rdata_base, rdata@, k_ovs, bctx,
            k_core, core, k_prs, pub_ranges@.subrange(0, pr_len as int), k_cur_var, cur_var, rps@, term_w@,
        ),
        spec_m3_block_hints_inv(
            funcs@[fn_idx as int],
            funcs@[fn_idx as int].blocks@[b_idx as int],
            spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int),
            code@, code_base, rps@, rdata_base, rdata@,
            k_core, k_ovs, k_prs, k_untouched,
            funcs@[fn_idx as int].blocks@[b_idx as int].inst_hints@.len() as nat,
            policy.single_trace,
        ),
        policy.check_cfi_and_stack ==> spec_m2_block_safety_funcs(
            funcs@, fn_idx as int, b_idx as int, code@, code_base, rdata_base, rdata@,
        ),
        policy.diverging_root ==> spec_m2_m3_block_if_ok(
            funcs@[fn_idx as int], funcs@[fn_idx as int].blocks@[b_idx as int], b_idx as int, code@, code_base,
        ),
    ensures
        ok ==> spec_symbolic_block_local_sound(
            funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
            code@, code_base, rdata_base, rdata@, rps@, policy,
        ),
{
    let func = &funcs[fn_idx];
    if func.uses_simd {
        return false;
    }
    let m3_func = m3_func_opt_at(m3_funcs, fn_idx);
    let block = &func.blocks[b_idx];
    let m3_block = &m3_block_or_empty(m3_func, b_idx);
    let rel_cur_var = cur_var;
    let ghost rel_core = core;
    if !m3_block.term_pub_range_ops.is_empty() {
        if matches!(block.term, BlockTermCert::Ud2Unreachable(_)) {
            return false;
        }
        let ghost pre_op_prs = pub_ranges@.subrange(0, pr_len as int);
        if !apply_pub_range_ops_exec(
            block.nodes, block.num_vars, func.regions, rdata_base, rdata, block.steps,
            &overrides, ov_len, &mut pub_ranges, &mut pr_len, m3_block.term_pub_range_ops,
        ) {
            return false;
        }
        proof {
            let op_prs_wf = pub_ranges@.subrange(0, pr_len as int);
            assert forall|k: int| 0 <= k < pr_len implies (
                ((#[trigger] pub_ranges@[k]).off_node as int) < block.nodes@.len()
                && (pub_ranges@[k].len_node as int) < block.nodes@.len()
            ) by {
                assert(spec_pub_range_wf(op_prs_wf[k], func.regions@, block.nodes@.len() as int));
            };
        }
        if !check_pub_ranges_var_bounds_exec(
            &pub_ranges, pr_len, var_bounds, rel_cur_var, Ghost(block.nodes@),
        ) {
            return false;
        }
        proof {
            let op_prs = pub_ranges@.subrange(0, pr_len as int);
            lemma_m3_releases_step_ok_lift_prs(
                block.nodes@, func.regions@, block.steps@, rdata_base, rdata@, k_ovs, bctx,
                k_core, rel_core, k_prs, pre_op_prs, op_prs, k_cur_var, rel_cur_var, rps@, term_w@,
            );
        }
    }
    let ghost rel_prs = pub_ranges@.subrange(0, pr_len as int);
    match block.term {
        BlockTermCert::Jmp { ref edge } => {
            if m3_block.term_pub_range_write.is_some()
                || m3_block.term_rep_strided_copy.is_some()
            {
                return false;
            }
            if !crate::symbolic::term::check_m3_term_jmp(
                func, m3_func, rdata_base, rdata,
                block.nodes, block.num_vars, block.steps,
                &core, &overrides, ov_len, &pub_ranges, pr_len, k_untouched,
                term_inst, term_len, m3_block.term_pub_range_load,
                edge, m3_block.edge_ranges,
            ) {
                return false;
            }
            proof {
                lemma_m3_block_finish_edge_term(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
                    code@, code_base, rps@, rdata_base, rdata@,
                    k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var,
                    term_w@, term_inst, term_len, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Jcc { cond_node, flag_eq_step, ref taken_edge, ref not_taken_edge } => {
            if m3_block.term_pub_range_write.is_some()
                || m3_block.term_rep_strided_copy.is_some()
            {
                return false;
            }
            if crate::symbolic::term::check_m3_term_jcc(
                func, m3_func, rdata_base, rdata,
                block.nodes, block.num_vars, block.steps,
                &core, &overrides, ov_len, &pub_ranges, pr_len, k_untouched,
                term_inst, term_len, m3_block.term_pub_range_load,
                cond_node, flag_eq_step, taken_edge, not_taken_edge,
                m3_block.edge_ranges, m3_block.edge2_ranges, policy.single_trace,
            ) {
                proof {
                    lemma_m3_block_finish_edge_term(
                        funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
                        code@, code_base, rps@, rdata_base, rdata@,
                        k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var,
                        term_w@, term_inst, term_len, policy.single_trace,
                    );
                }
                true
            } else if policy.single_trace
                && m3_funcs.is_none()
                && cond_node.is_none()
                && flag_eq_step.is_none()
                && crate::symbolic::term::check_term_jcc_single_trace(
                    func, rdata_base, rdata, block.nodes, block.num_vars, block.steps,
                    &core, &overrides, ov_len, term_inst, term_len, taken_edge, not_taken_edge,
                )
            {
                proof {
                    assert(rps@ =~= Seq::<ReleasePointSpec>::empty());
                    assert(k_prs =~= Seq::<PubMemRange>::empty());
                    assert(pub_ranges@.subrange(0, pr_len as int) =~= Seq::<PubMemRange>::empty());
                    assert(term_w@ =~= Seq::<ReleaseWitness>::empty());
                    assert(spec_m3_funcs_opt_of_ref(m3_funcs) == None::<Seq<M3FuncCert<'_>>>);
                    assert(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int) == None::<M3FuncCert<'_>>);
                    assert(spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == None::<M3BlockCert<'_>>);
                    lemma_m3_block_finish_jcc_single_trace(
                        funcs@, fn_idx as int, b_idx as int, code@, code_base, rdata_base, rdata@,
                        k_core, k_ovs, k_cur_var, term_inst, term_len,
                    );
                }
                true
            } else {
                false
            }
        }
        BlockTermCert::Rep(ref rc) => {
            if !crate::symbolic::term_rep::check_m3_term_rep(
                func, m3_func, block, rdata_base, rdata,
                var_bounds, &mut cur_var, &mut core, &mut overrides, &mut ov_len,
                &mut pub_ranges, &mut pr_len, k_untouched, term_inst, term_len,
                m3_block.term_pub_range_load, m3_block.term_pub_range_write,
                m3_block.term_rep_strided_copy,
                rc, m3_block.edge_ranges, m3_block.edge2_ranges,
            ) {
                return false;
            }
            proof {
                lemma_m3_block_finish_edge_term(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
                    code@, code_base, rps@, rdata_base, rdata@,
                    k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var,
                    term_w@, term_inst, term_len, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Fallthrough { ref last_hint, ref edge } => {
            if m3_block.term_rep_strided_copy.is_some() {
                return false;
            }
            let mut bound_load: Option<FreshLoadBind> = None;
            let mut used_pub_r_idx: Option<u8> = None;
            if !crate::symbolic::term::check_m3_term_fallthrough(
                func, m3_func, rdata_base, rdata,
                block.nodes, block.num_vars, block.steps,
                &mut core, &mut overrides, &mut ov_len, &mut pub_ranges, &mut pr_len,
                bctx, &mut cur_var, var_bounds, &mut bound_load, &mut used_pub_r_idx, k_untouched,
                term_inst, term_len, last_hint, m3_block.term_pub_range_load, m3_block.term_pub_range_write,
                edge, m3_block.edge_ranges,
            ) {
                return false;
            }
            if let Some(flb) = bound_load {
                if (flb.addr_node as usize) >= block.nodes.len()
                    || var_bounds[flb.addr_node as usize] > rel_cur_var
                {
                    return false;
                }
            }
            let wr = crate::symbolic::release::m3_written_region_exec(term_inst, last_hint);
            let post_untouched = match wr {
                Some(r) => clear_region_bit_exec(k_untouched, r as usize),
                None => k_untouched,
            };
            proof {
                if let Some(r) = wr {
                    lemma_untouched_mask_wf_clear(k_untouched, func.regions@, r as int);
                }
                let post_ovs = overrides@.subrange(0, ov_len as int);
                let post_prs = pub_ranges@.subrange(0, pr_len as int);
                lemma_m3_hints_inv_step(
                    *func, *block, spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int), code@, code_base, rps@, rdata_base, rdata@,
                    k_core, rel_core, core, k_ovs, post_ovs, k_prs, rel_prs, post_prs, k_untouched,
                    k_cur_var, rel_cur_var, cur_var, bound_load, used_pub_r_idx, wr,
                    term_inst, term_len, term_w@, block.inst_hints@.len() as nat, policy.single_trace,
                );
                lemma_m3_block_finish_fallthrough_term(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
                    code@, code_base, rps@, rdata_base, rdata@,
                    core, post_ovs, post_prs, post_untouched, *edge, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Ret {
            use_alt_exit,
            rsp_hint,
            ret_mem,
            ret_val_eq_step,
            new_rsp_raw_node,
            new_rsp_node,
            new_rsp_eq_step,
            exit_extra_var_subst,
            exit_extra_node_map,
            exit_postcond_proofs,
            exit_reg_eq_steps,
            exit_flag_eq_steps,
            exit_ov_eq_steps,
        } => {
            if m3_block.term_pub_range_write.is_some()
                || m3_block.term_rep_strided_copy.is_some()
            {
                return false;
            }
            if !crate::symbolic::term::check_m3_term_ret(
                func, m3_func, rdata_base, rdata,
                block.nodes, block.num_vars, block.steps,
                &core, &overrides, ov_len, &pub_ranges, pr_len, k_untouched,
                term_inst, term_len, m3_block.term_pub_range_load,
                use_alt_exit, rsp_hint, &ret_mem, ret_val_eq_step,
                new_rsp_raw_node, new_rsp_node, new_rsp_eq_step,
                exit_extra_var_subst, exit_extra_node_map, exit_postcond_proofs,
                exit_reg_eq_steps, exit_flag_eq_steps, exit_ov_eq_steps, m3_block.exit_ranges,
            ) {
                return false;
            }
            proof {
                lemma_m3_block_finish_ret_term(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
                    code@, code_base, rps@, rdata_base, rdata@,
                    k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var,
                    term_w@, term_inst, term_len, use_alt_exit, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Iretq(ref ic) => {
            if m3_block.term_pub_range_write.is_some()
                || m3_block.term_rep_strided_copy.is_some()
            {
                return false;
            }
            if !crate::symbolic::term::check_m3_term_iretq(
                func, m3_func, rdata_base, rdata,
                block.nodes, block.num_vars, block.steps,
                &core, &overrides, ov_len, &pub_ranges, pr_len,
                term_inst, term_len, m3_block.term_pub_range_load,
                ic, m3_block.exit_ranges,
            ) {
                return false;
            }
            proof {
                assert(spec_func_exit_ok(*func, false));
                lemma_m3_block_finish_iretq_term(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
                    code@, code_base, rps@, rdata_base, rdata@,
                    k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var,
                    term_w@, term_inst, term_len, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Call(ref cc) => {
            if policy.allow_releases && m3_block.call_cert.is_none() {
                return false;
            }
            if m3_block.term_pub_range_load.is_some()
                || m3_block.term_pub_range_write.is_some()
                || m3_block.term_rep_strided_copy.is_some()
            {
                return false;
            }
            if !crate::symbolic::call::check_m3_term_call(
                funcs, m3_funcs, fn_idx, block, rdata_base, rdata,
                var_bounds, &mut cur_var, &mut core, &mut overrides, &mut ov_len,
                &pub_ranges, pr_len, k_untouched, term_inst, term_len, cc, m3_block.call_cert.as_ref(), policy.single_trace,
            ) {
                return false;
            }
            proof {
                lemma_m3_block_finish_call_term(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int, *cc,
                    code@, code_base, rps@, rdata_base, rdata@,
                    k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var,
                    term_w@, term_inst, term_len, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Hlt(ref hc) => {
            if m3_block.term_pub_range_write.is_some()
                || m3_block.term_rep_strided_copy.is_some()
            {
                return false;
            }
            if !crate::symbolic::term::check_m3_term_hlt(
                funcs, m3_funcs, fn_idx, block, rdata_base, rdata,
                &mut core, &mut overrides, &mut ov_len, &pub_ranges, pr_len, k_untouched,
                term_inst, term_len, m3_block.term_pub_range_load,
                hc, m3_block.edge_ranges, m3_block.edge2_ranges, policy.single_trace,
            ) {
                return false;
            }
            proof {
                lemma_m3_block_finish_hlt_term(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
                    code@, code_base, rps@, rdata_base, rdata@,
                    k_core, rel_core, k_ovs, k_prs, rel_prs, k_untouched, k_cur_var, rel_cur_var,
                    term_w@, term_inst, term_len, policy.single_trace,
                );
            }
            true
        }
        BlockTermCert::Ud2Unreachable(ref uc) => {
            if m3_block.term_pub_range_write.is_some()
                || m3_block.term_rep_strided_copy.is_some()
            {
                return false;
            }
            if !crate::symbolic::term::check_m3_term_ud2(
                block, term_inst, m3_block.term_pub_range_load, uc,
                Ghost(rdata_base), Ghost(rdata@),
            ) {
                return false;
            }
            proof {
                lemma_m3_block_finish_ud2_term(
                    funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
                    code@, code_base, rps@, rdata_base, rdata@,
                    k_core, k_ovs, k_prs, k_untouched, policy.single_trace,
                );
            }
            true
        }
    }
}

/// Unified single-pass basic-block verifier for Milestones M1, M2, and M3.
#[verifier::spinoff_prover]
#[verifier::rlimit(180)]
#[allow(clippy::too_many_arguments)]

proof fn lemma_lookup_override_same_sym(
    nodes: Seq<SymNode>,
    ovs: Seq<TrackedMemByte>,
    r_idx: u8,
    off: int,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
    ensures
        match spec_lookup_override_opt(ovs, r_idx, off) {
            Some(ab) => spec_instantiate_byte(nodes, ab, env1) == spec_instantiate_byte(nodes, ab, env2),
            None => true,
        },
{
    if let Some(ab) = spec_lookup_override_opt(ovs, r_idx, off) {
        if let AbsByte::PubExpr { node, .. } = ab {
            lemma_eval_node_same_sym(nodes, node as nat, env1, env2);
        }
    }
}

proof fn lemma_scan_region_byte_same_rw_pub(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    ovs: Seq<TrackedMemByte>,
    env1: PubEnv,
    env2: PubEnv,
    a: u64,
    idx: nat,
)
    requires
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
        env1.rw_pub_mem[a] == env2.rw_pub_mem[a],
    ensures
        spec_scan_region_byte(nodes, regions, ovs, env1, a, idx)
            == spec_scan_region_byte(nodes, regions, ovs, env2, a, idx),
    decreases regions.len() - idx,
{
    if idx < regions.len() {
        let reg = regions[idx as int];
        lemma_eval_node_same_sym(nodes, reg.base_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, reg.len_node as nat, env1, env2);
        let base = spec_region_base(nodes, reg, env1);
        let len = spec_region_len(nodes, reg, env1);
        if spec_region_contains(base, len, a) {
            let off = (a as int) - (base as int);
            if let RegionKind::StackRetAddr { ret_node } = reg.kind {
                lemma_eval_node_same_sym(nodes, ret_node as nat, env1, env2);
            }
            lemma_lookup_override_same_sym(nodes, ovs, idx as u8, off, env1, env2);
        } else {
            lemma_scan_region_byte_same_rw_pub(nodes, regions, ovs, env1, env2, a, idx + 1);
        }
    }
}

proof fn lemma_instantiate_rel_same_rw_pub(
    nodes: Seq<SymNode>,
    regions: Seq<MemRegionSpec>,
    regs: Seq<AbsByte>,
    flags: SymFlags,
    rip: u64,
    ovs: Seq<TrackedMemByte>,
    env1: PubEnv,
    env2: PubEnv,
)
    requires
        regs.len() == 128,
        env1.vars == env2.vars,
        env1.pub_mem == env2.pub_mem,
        forall|a: u64| #[trigger] env1.rw_pub_mem[a] == env2.rw_pub_mem[a],
    ensures
        spec_instantiate_rel(nodes, regions, regs, flags, rip, ovs, env1)
            == spec_instantiate_rel(nodes, regions, regs, flags, rip, ovs, env2),
{
    let r1 = spec_instantiate_rel(nodes, regions, regs, flags, rip, ovs, env1);
    let r2 = spec_instantiate_rel(nodes, regions, regs, flags, rip, ovs, env2);
    assert(r1.regs =~= r2.regs) by {
        assert forall|i: int| 0 <= i < 128 implies #[trigger] r1.regs[i] == r2.regs[i] by {
            match regs[i] {
                AbsByte::PubExpr { node, .. } => lemma_eval_node_same_sym(nodes, node as nat, env1, env2),
                _ => {}
            }
            assert(spec_instantiate_byte(nodes, regs[i], env1) == spec_instantiate_byte(nodes, regs[i], env2));
        };
    };
    assert forall|f: AbsFlag| #[trigger] spec_instantiate_flag(nodes, f, env1) == spec_instantiate_flag(nodes, f, env2) by {
        match f {
            AbsFlag::Sym(node) => lemma_eval_node_same_sym(nodes, node as nat, env1, env2),
            _ => {}
        }
    };
    assert(r1.flags == r2.flags);
    assert(r1.if_flag == r2.if_flag);
    assert forall|r: int| 0 <= r < regions.len() implies (
        spec_region_base(nodes, #[trigger] regions[r], env1) == spec_region_base(nodes, regions[r], env2)
        && spec_region_len(nodes, regions[r], env1) == spec_region_len(nodes, regions[r], env2)
    ) by {
        lemma_eval_node_same_sym(nodes, regions[r].base_node as nat, env1, env2);
        lemma_eval_node_same_sym(nodes, regions[r].len_node as nat, env1, env2);
    };
    assert(r1.mem_readable =~= r2.mem_readable) by {
        assert forall|a: u64| r1.mem_readable[a] == r2.mem_readable[a] by { lemma_all_u64_contains(a); };
    };
    assert(r1.mem_writable =~= r2.mem_writable) by {
        assert forall|a: u64| r1.mem_writable[a] == r2.mem_writable[a] by { lemma_all_u64_contains(a); };
    };
    assert(r1.mem_sink =~= r2.mem_sink) by {
        assert forall|a: u64| r1.mem_sink[a] == r2.mem_sink[a] by { lemma_all_u64_contains(a); };
    };
    assert(r1.mem_dma =~= r2.mem_dma) by {
        assert forall|a: u64| r1.mem_dma[a] == r2.mem_dma[a] by { lemma_all_u64_contains(a); };
    };
    assert(r1.mem =~= r2.mem) by {
        assert forall|a: u64| r1.mem[a] == r2.mem[a] by {
            lemma_all_u64_contains(a);
            lemma_scan_region_byte_same_rw_pub(nodes, regions, ovs, env1, env2, a, 0);
        };
    };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(240)]
pub fn check_symbolic_block_cert(
    funcs: &[FuncCert<'_>],
    m3_funcs: Option<&[M3FuncCert<'_>]>,
    fn_idx: usize,
    b_idx: usize,
    rps: &[ReleasePointSpec],
    code: &[u8],
    code_base: u64,
    rdata_base: u64,
    rdata: &[u8],
    policy: SymbolicPolicy,
) -> (ok: bool)
    requires
        policy.spec_valid(),
        policy.allow_releases <==> m3_funcs.is_some(),
        !policy.allow_releases ==> rps@.len() == 0,
        fn_idx < funcs@.len(),
        spec_m3_funcs_opt_len_eq(funcs@, spec_m3_funcs_opt_of_ref(m3_funcs)),
        forall|fi: int| 0 <= fi < funcs@.len() ==>
            spec_func_wf(#[trigger] funcs@[fi], rdata_base, rdata@)
            && spec_m3_func_opt_wf(funcs@[fi], spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fi)),
        b_idx < funcs@[fn_idx as int].blocks@.len(),
        (code_base as int) + (code@.len() as int) <= (u64::MAX as int) + 1,
        (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
    ensures
        ok ==> spec_symbolic_block_local_sound(
            funcs@, spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int, b_idx as int,
            code@, code_base, rdata_base, rdata@, rps@, policy,
        ),
{
    let func = &funcs[fn_idx];
    if func.uses_simd {
        return false;
    }
    let m3_func = m3_func_opt_at(m3_funcs, fn_idx);
    let block = &func.blocks[b_idx];
    let m3_block = &m3_block_or_empty(m3_func, b_idx);
    proof {
        assert(spec_func_wf(*func, rdata_base, rdata@));
        assert(spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)));
        assert(spec_block_header_wf(*func, *block));
        assert(spec_eff_m3_func_wf_block_part(*func, *block, *m3_block, policy.allow_releases));
    }
    if block.num_vars == 65535
        || block.entry_overrides.len() > MAX_OVERRIDES
        || m3_block.entry_pub_ranges.len() > MAX_PUB_RANGES
    {
        return false;
    }
    if policy.check_cfi_and_stack && func.regions.len() == 0 {
        return false;
    }
    if !check_proof_steps_rdata(block.nodes, block.num_vars, block.assumptions, block.steps, rdata_base, rdata) {
        return false;
    }
    let mut var_bounds = [0u16; MAX_BLOCK_NODES];
    if !compute_node_var_bounds_exec(block.nodes, block.num_vars, &mut var_bounds) {
        return false;
    }
    let mut cur_var: u16 = block.num_entry_vars;
    let mut cur_untouched: u64 = m3_block.entry_untouched_regions;
    let mut core = block.entry_core;

    let mut overrides = [TrackedMemByte { region_idx: 0, off: 0, val: AbsByte::Secret }; MAX_OVERRIDES];
    let mut ov_len: usize = block.entry_overrides.len();
    let mut oi: usize = 0;
    while oi < ov_len
        invariant
            0 <= oi <= ov_len,
            ov_len == block.entry_overrides@.len(),
            ov_len <= MAX_OVERRIDES,
            overrides@.len() == MAX_OVERRIDES,
            forall|k: int| 0 <= k < oi ==> #[trigger] overrides@[k] == block.entry_overrides@[k],
        decreases ov_len - oi,
    {
        overrides[oi] = block.entry_overrides[oi];
        oi += 1;
    }

    let mut pub_ranges = [PubMemRange { region_idx: 0, off_node: 0, len_node: 0 }; MAX_PUB_RANGES];
    let mut pr_len: usize = m3_block.entry_pub_ranges.len();
    let mut pi: usize = 0;
    while pi < pr_len
        invariant
            0 <= pi <= pr_len,
            pr_len == m3_block.entry_pub_ranges@.len(),
            pr_len <= MAX_PUB_RANGES,
            pub_ranges@.len() == MAX_PUB_RANGES,
            forall|k: int| 0 <= k < pi ==> #[trigger] pub_ranges@[k] == m3_block.entry_pub_ranges@[k],
        decreases pr_len - pi,
    {
        pub_ranges[pi] = m3_block.entry_pub_ranges[pi];
        pi += 1;
    }

    let ghost ent_len = block.entry_node_len as int;
    let ghost full_len = block.nodes@.len() as int;
    proof {
        assert(overrides@.subrange(0, ov_len as int) =~= block.entry_overrides@);
        assert(pub_ranges@.subrange(0, pr_len as int) =~= m3_block.entry_pub_ranges@);
        let entry_fn = func.func_nodes@.subrange(0, func.entry_func_node_len as int);
        lemma_regions_wf_monotone(func.regions@, func.entry_func_node_len as int, full_len);
        lemma_region_invs_wf_implies_basic(
            func.region_invs@, func.regions@, entry_fn, func.precond_steps@, block.nodes@,
        );
        assert forall|i: int| 0 <= i < 128 implies #[trigger] spec_abs_byte_wf(core.regs@[i], full_len) by {
            assert(spec_abs_byte_wf(block.entry_core.regs@[i], ent_len));
        };
        assert(spec_abs_flag_wf(block.entry_core.flags.cf, ent_len));
        assert(spec_abs_flag_wf(block.entry_core.flags.pf, ent_len));
        assert(spec_abs_flag_wf(block.entry_core.flags.af, ent_len));
        assert(spec_abs_flag_wf(block.entry_core.flags.zf, ent_len));
        assert(spec_abs_flag_wf(block.entry_core.flags.sf, ent_len));
        assert(spec_abs_flag_wf(block.entry_core.flags.of, ent_len));
        assert(spec_abs_flag_wf(block.entry_core.flags.df, ent_len));
        assert(spec_abs_flag_wf(block.entry_core.flags.if_flag, ent_len));
        lemma_overrides_wf_monotone(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, ent_len, full_len);
        lemma_pub_ranges_wf_monotone(pub_ranges@.subrange(0, pr_len as int), func.regions@, ent_len, full_len);
        if policy.allow_releases {
            assert(spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == Some(*m3_block));
        } else {
            assert(spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == None::<M3BlockCert<'_>>);
        }
        lemma_m3_block_hints_inv_zero(
            *func, *block, spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int),
            code@, code_base, rps@, rdata_base, rdata@, policy.single_trace,
        );
    }

    if policy.check_cfi_and_stack {
        if policy.allow_releases {
            return false;
        }
        proof {
            assert(spec_region_wf(func.regions@[0], full_len));
        }
        if !check_sym_rsp_in_stack_region(
            block.nodes, block.num_vars, block.steps,
            func.regions[0].base_node, func.regions[0].len_node, &core.regs,
        ) {
            return false;
        }
        proof {
            assert(!policy.allow_releases);
            assert(spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == None::<M3BlockCert<'_>>);
            assert(rps@ == Seq::<ReleasePointSpec>::empty());
            assert(pub_ranges@.subrange(0, pr_len as int) == Seq::<PubMemRange>::empty());
            assert(cur_untouched == 0u64);
            lemma_m2_zero_prefix_safe(*func, *block, code@, code_base, rdata_base, rdata@, policy.single_trace);
        }
    }

    let bctx = StepBlockCtx {
        num_entry_vars: block.num_entry_vars,
        fresh_vars: block.fresh_vars,
        region_invs: func.region_invs,
    };

    let num_hints = block.inst_hints.len();
    if policy.diverging_root {
        if b_idx == 0 && !abs_flag_eq_exec(core.flags.if_flag, AbsFlag::Const(false)) {
            return false;
        }
        if !abs_flag_eq_exec(core.flags.if_flag, AbsFlag::Const(false))
            && !abs_flag_eq_exec(core.flags.if_flag, AbsFlag::Const(true))
        {
            return false;
        }
        if abs_flag_eq_exec(core.flags.if_flag, AbsFlag::Const(true)) {
            let Some((e_inst, _)) = check_decode_at(code, code_base, core.rip) else {
                return false;
            };
            if num_hints > 0 {
                if !matches!(e_inst, X86Inst::Cli) {
                    return false;
                }
            } else if !matches!(block.term, BlockTermCert::Hlt(_)) || !matches!(e_inst, X86Inst::Hlt) {
                return false;
            }
        }
    }
    let mut saw_sti: bool = false;
    let mut idx: usize = 0;
    while idx < num_hints
        invariant
            0 <= idx <= num_hints,
            num_hints == block.inst_hints@.len(),
            policy.spec_valid(),
            policy.allow_releases <==> m3_funcs.is_some(),
            policy.check_cfi_and_stack ==> !policy.allow_releases,
            !policy.allow_releases ==> rps@.len() == 0,
            !policy.allow_releases ==> pr_len == 0 && cur_untouched == 0u64,
            policy.allow_releases ==> m3_block.inst_certs@.len() == num_hints,
            fn_idx < funcs@.len(),
            spec_m3_funcs_opt_len_eq(funcs@, spec_m3_funcs_opt_of_ref(m3_funcs)),
            func == &funcs@[fn_idx as int],
            !func.uses_simd,
            spec_m3_func_opt_of_ref(m3_func) == spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int),
            block == &func.blocks@[b_idx as int],
            m3_block.entry_pub_ranges@ == spec_eff_m3_entry_prs(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int)
                && m3_block.entry_untouched_regions == spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int),
            bctx.num_entry_vars == block.num_entry_vars,
            bctx.fresh_vars == block.fresh_vars,
            bctx.region_invs == func.region_invs,
            spec_func_wf(*func, rdata_base, rdata@),
            spec_block_header_wf(*func, *block),
            spec_m3_func_opt_wf(*func, spec_m3_func_opt_of_ref(m3_func)),
            spec_eff_m3_func_wf_block_part(*func, *block, *m3_block, policy.allow_releases),
            policy.allow_releases ==> spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == Some(*m3_block),
            spec_untouched_mask_wf(cur_untouched, func.regions@),
            spec_mask_subset(cur_untouched, spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int)),
            block.num_vars < 65535,
            (cur_var as int) <= (block.num_vars as int),
            forall|m: int| 0 <= m < block.nodes@.len() ==> #[trigger] var_bounds@[m] == spec_node_var_bound(block.nodes@, m as nat),
            (code_base as int) + (code@.len() as int) <= (u64::MAX as int) + 1,
            (rdata_base as int) + (rdata@.len() as int) <= (u64::MAX as int) + 1,
            spec_regions_wf(func.regions@, block.nodes@.len() as int),
            spec_region_invs_basic_wf(func.region_invs@, func.regions@, block.nodes@),
            spec_abs_regs_wf(core.regs@, block.nodes@.len() as int),
            spec_sym_flags_wf(core.flags, block.nodes@.len() as int),
            ov_len <= overrides@.len(),
            spec_overrides_wf(overrides@.subrange(0, ov_len as int), func.regions@.len() as int, block.nodes@.len() as int),
            spec_overrides_default_compat(func.regions@, overrides@.subrange(0, ov_len as int)),
            pr_len <= MAX_PUB_RANGES,
            pub_ranges@.len() == MAX_PUB_RANGES,
            spec_pub_ranges_wf(pub_ranges@.subrange(0, pr_len as int), func.regions@, block.nodes@.len() as int),
            forall|env: PubEnv|
                spec_env_rdata_ok(rdata_base, rdata@, env)
                && spec_all_constraints_hold(block.nodes@, block.assumptions@, env)
                ==> #[trigger] spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env),
            spec_m3_block_hints_inv(
                *func, *block, spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int), code@, code_base, rps@, rdata_base, rdata@,
                core, overrides@.subrange(0, ov_len as int), pub_ranges@.subrange(0, pr_len as int), cur_untouched, idx as nat, policy.single_trace,
            ),
            policy.diverging_root ==> (
                (b_idx == 0 ==> block.entry_core.flags.if_flag == AbsFlag::Const(false))
                && (block.entry_core.flags.if_flag == AbsFlag::Const(false)
                    || block.entry_core.flags.if_flag == AbsFlag::Const(true))
                && (block.entry_core.flags.if_flag == AbsFlag::Const(true) ==> (
                    (num_hints > 0 && match spec_fetch_decode(code@, code_base, block.entry_core.rip) {
                        Some((X86Inst::Cli, _)) => true,
                        _ => false,
                    })
                    || (num_hints == 0 && matches!(block.term, BlockTermCert::Hlt(_))
                        && match spec_fetch_decode(code@, code_base, block.entry_core.rip) {
                            Some((X86Inst::Hlt, _)) => true,
                            _ => false,
                        })
                ))
                && spec_block_inst_rip(code@, code_base, block.entry_core.rip, idx as nat) == Some(core.rip)
                && (idx == 0 ==> core.flags.if_flag == block.entry_core.flags.if_flag)
                && (idx > 0 ==> match core.flags.if_flag {
                    AbsFlag::Const(false) => true,
                    AbsFlag::Const(true) => idx == num_hints && saw_sti,
                    _ => false,
                })
                && (saw_sti ==> idx == num_hints && core.flags.if_flag == AbsFlag::Const(true))
                && (forall|k: nat| k < (idx as nat) ==>
                    match #[trigger] spec_block_inst_rip(code@, code_base, block.entry_core.rip, k) {
                        Some(r) => match spec_fetch_decode(code@, code_base, r) {
                            Some((X86Inst::Sti, _)) => k + 1 == (num_hints as nat) && saw_sti,
                            Some(_) => true,
                            None => false,
                        },
                        None => false,
                    })
            ),
            policy.check_cfi_and_stack ==> (
                func.regions@.len() >= 1
                && (func.regions@[0].base_node as int) < block.nodes@.len()
                && (func.regions@[0].len_node as int) < block.nodes@.len()
                && spec_block_inst_rip(code@, code_base, block.entry_core.rip, idx as nat) == Some(core.rip)
                && (forall|k: nat| k < (idx as nat) ==>
                    match #[trigger] spec_block_inst_rip(code@, code_base, block.entry_core.rip, k) {
                        Some(r) => spec_fetch_decode(code@, code_base, r).is_some(),
                        None => false,
                    })
                && spec_m2_block_prefix_safe(*func, *block, code@, code_base, rdata_base, rdata@, idx as nat)
            ),
        decreases num_hints - idx,
    {
        let pre_cur_var = cur_var;
        let ghost pre_core = core;
        let ghost pre_ovs = overrides@.subrange(0, ov_len as int);
        let ghost pre_prs = pub_ranges@.subrange(0, pr_len as int);
        let ghost pre_untouched = cur_untouched;

        if policy.allow_releases {
            let witnesses = m3_block.inst_certs[idx].releases;
            if !check_releases_at_rip_exec(
                block.nodes, block.num_vars, func.regions, block.steps, rdata_base, rdata,
                &mut core, &overrides, ov_len, &mut pub_ranges, &mut pr_len,
                bctx, &mut cur_var, &var_bounds, rps, witnesses,
            ) {
                return false;
            }
            let rel_cur_var = cur_var;
            let ghost rel_core = core;
            let ghost rel_prs = pub_ranges@.subrange(0, pr_len as int);
            let Some((inst, inst_len)) = check_decode_at(code, code_base, core.rip) else {
                return false;
            };
            if policy.diverging_root && !check_step_if_pre_ok(idx, core.flags.if_flag, inst) {
                return false;
            }
            let mut bound_load: Option<FreshLoadBind> = None;
            let mut used_pub_r_idx: Option<u8> = None;
            if !step_m3_inst_exec(
                block.nodes, block.num_vars, func.regions, block.steps, rdata_base, rdata,
                &mut core, &mut overrides, &mut ov_len, &mut pub_ranges, &mut pr_len,
                bctx, &mut cur_var, &var_bounds, &mut bound_load, &mut used_pub_r_idx,
                inst, inst_len, &block.inst_hints[idx], &m3_block.inst_certs[idx],
            ) {
                return false;
            }
            if policy.diverging_root {
                if !check_step_if_post_ok(idx, num_hints, core.flags.if_flag, inst) {
                    return false;
                }
                if matches!(inst, X86Inst::Sti) {
                    if idx + 1 != num_hints || !abs_flag_eq_exec(core.flags.if_flag, AbsFlag::Const(true)) {
                        return false;
                    }
                    saw_sti = true;
                }
            }
            if let Some(flb) = bound_load {
                if (flb.addr_node as usize) >= block.nodes.len()
                    || var_bounds[flb.addr_node as usize] > rel_cur_var
                {
                    return false;
                }
            }
            if is_ext_nonterm_inst(inst) {
                let ext_delta = cur_var - rel_cur_var;
                let ext_ok = match inst {
                    X86Inst::PortIn { .. } | X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. } =>
                        ext_delta == 0 || ext_delta == 1,
                    X86Inst::Cpuid => ext_delta == 0 || ext_delta == 4,
                    X86Inst::Rdtsc => ext_delta == 0 || ext_delta == 2,
                    _ => false,
                };
                if !ext_ok {
                    return false;
                }
            }
            let wr = crate::symbolic::release::m3_written_region_exec(inst, &block.inst_hints[idx]);
            if let Some(r) = wr {
                cur_untouched = clear_region_bit_exec(cur_untouched, r as usize);
            }
            proof {
                if let Some(r) = wr {
                    lemma_untouched_mask_wf_clear(pre_untouched, func.regions@, r as int);
                    lemma_mask_subset_clear(pre_untouched, r as int);
                    lemma_mask_subset_trans(cur_untouched, pre_untouched, spec_eff_m3_untouched(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int));
                }
                let post_ovs = overrides@.subrange(0, ov_len as int);
                let post_prs = pub_ranges@.subrange(0, pr_len as int);
                if spec_is_ext_nonterm_inst(inst) {
                    reveal(spec_ext_step_vals);
                    let k_b = ((cur_var as int) - (rel_cur_var as int)) as nat;
                    assert forall|ext: ExtStepInput|
                        #[trigger] spec_ext_step_vals(inst, k_b, ext).len() == k_b
                    by {};
                }
                lemma_m3_hints_inv_step(
                    *func, *block, spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int), code@, code_base, rps@, rdata_base, rdata@,
                    pre_core, rel_core, core, pre_ovs, post_ovs, pre_prs, rel_prs, post_prs, pre_untouched,
                    pre_cur_var, rel_cur_var, cur_var, bound_load, used_pub_r_idx, wr,
                    inst, inst_len, witnesses@, idx as nat, policy.single_trace,
                );
            }
        } else {
            if let Some(prom) = block.inst_hints[idx].st_promote {
                if !policy.single_trace {
                    return false;
                }
                if !check_state_var_bounds_exec(
                    block.nodes, func.regions, &core, &overrides, ov_len, &var_bounds, cur_var,
                ) {
                    return false;
                }
                let prom_pre_var = cur_var;
                let ghost prom_pre_core = core;
                if !apply_st_promote_exec(block.nodes, bctx, &mut core, &mut cur_var, prom) {
                    return false;
                }
                proof {
                    assert(spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == None::<M3BlockCert<'_>>);
                    assert(rps@ == Seq::<ReleasePointSpec>::empty());
                    assert(pre_prs == Seq::<PubMemRange>::empty());
                    assert(cur_untouched == 0u64);
                    lemma_m3_hints_inv_st_promote(
                        *func, *block, code@, code_base, rdata_base, rdata@,
                        prom_pre_core, core, pre_ovs, prom_pre_var, cur_var, prom, idx as nat,
                    );
                }
            }
            let step_pre_var = cur_var;
            let ghost step_pre_core = core;
            let Some((inst, inst_len)) = check_decode_at(code, code_base, core.rip) else {
                return false;
            };
            if policy.diverging_root && !check_step_if_pre_ok(idx, core.flags.if_flag, inst) {
                return false;
            }
            if is_ext_nonterm_inst(inst) {
                if !check_state_var_bounds_exec(
                    block.nodes, func.regions, &core, &overrides, ov_len, &var_bounds, step_pre_var,
                ) {
                    return false;
                }
                let is_hw_rng_st = policy.single_trace
                    && matches!(inst, X86Inst::Rdrand { .. } | X86Inst::Rdseed { .. })
                    && block.inst_hints[idx].res_hi_node.is_some();
                if is_hw_rng_st {
                    if !step_sym_hw_rng_single_trace(
                        block.nodes, block.num_vars, func.regions, block.steps, rdata_base, rdata,
                        &mut core, &overrides, ov_len, bctx, &mut cur_var, inst, inst_len, &block.inst_hints[idx],
                    ) {
                        return false;
                    }
                    proof {
                        assert(spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == None::<M3BlockCert<'_>>);
                        assert(rps@ == Seq::<ReleasePointSpec>::empty());
                        assert(pre_prs == Seq::<PubMemRange>::empty());
                        assert(cur_untouched == 0u64);
                        lemma_m3_hints_inv_hw_rng_st(
                            *func, *block, code@, code_base, rdata_base, rdata@,
                            step_pre_core, core, pre_ovs, step_pre_var, cur_var,
                            inst, inst_len, block.inst_hints@[idx as int].res_node.is_some(),
                            block.inst_hints@[idx as int].res_hi_node.is_some(), idx as nat,
                        );
                    }
                } else {
                    if !step_sym_ext_inst(
                        block.nodes, block.num_vars, func.regions, block.steps, rdata_base, rdata,
                        &mut core, &overrides, ov_len, bctx, &mut cur_var, inst, inst_len, &block.inst_hints[idx],
                    ) {
                        return false;
                    }
                    proof {
                        assert(spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == None::<M3BlockCert<'_>>);
                        assert(rps@ == Seq::<ReleasePointSpec>::empty());
                        assert(pre_prs == Seq::<PubMemRange>::empty());
                        assert(cur_untouched == 0u64);
                        reveal(spec_ext_step_vals);
                        let k_b = ((cur_var as int) - (step_pre_var as int)) as nat;
                        assert forall|ext: ExtStepInput|
                            #[trigger] spec_ext_step_vals(inst, k_b, ext).len() == k_b
                        by {};
                        assert forall|env: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, ext: ExtStepInput, s1: SpecConcreteState, s2: SpecConcreteState|
                            #![trigger
                                eval_inst_ext_spec(inst, inst_len, ext, s1),
                                eval_inst_ext_spec(inst, inst_len, ext, s2),
                                rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, step_pre_core.regs@, step_pre_core.flags, step_pre_core.rip, pre_ovs, env), param_env1, s1),
                                rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, step_pre_core.regs@, step_pre_core.flags, step_pre_core.rip, pre_ovs, env), param_env2, s2)
                            ]
                            spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env)
                                && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env)
                                && spec_ext_env_ok(step_pre_var, k_b, inst, ext, env)
                                && rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, step_pre_core.regs@, step_pre_core.flags, step_pre_core.rip, pre_ovs, env), param_env1, s1)
                                && rel_matches(spec_instantiate_rel(block.nodes@, func.regions@, step_pre_core.regs@, step_pre_core.flags, step_pre_core.rip, pre_ovs, env), param_env2, s2)
                            implies ({
                                let opt1 = eval_inst_ext_spec(inst, inst_len, ext, s1);
                                let opt2 = eval_inst_ext_spec(inst, inst_len, ext, s2);
                                let rel_post = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env);
                                opt1.is_some()
                                    && opt2.is_some()
                                    && opt1.unwrap().1 == opt2.unwrap().1
                                    && opt1.unwrap().0.mem == s1.mem
                                    && opt2.unwrap().0.mem == s2.mem
                                    && opt1.unwrap().0.rip == core.rip
                                    && opt2.unwrap().0.rip == core.rip
                                    && rel_matches(rel_post, param_env1, opt1.unwrap().0)
                                    && rel_matches(rel_post, param_env2, opt2.unwrap().0)
                            })
                        by {
                            let rel_pre = spec_instantiate_rel(block.nodes@, func.regions@, step_pre_core.regs@, step_pre_core.flags, step_pre_core.rip, pre_ovs, env);
                            let rel_step = spec_step_inst_ext_ct(inst, inst_len, ext, rel_pre).unwrap();
                            let rel_post = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, pre_ovs, env);
                            lemma_step_ext_ct_single_refinement(inst, inst_len, ext, rel_pre, rel_step, param_env1, s1);
                            lemma_step_ext_ct_single_refinement(inst, inst_len, ext, rel_pre, rel_step, param_env2, s2);
                            reveal(spec_step_obs_ext_ct);
                            reveal(spec_step_obs_ct);
                            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s1);
                            lemma_eval_inst_mem_write_frame(inst, inst_len, ext, s2);
                            lemma_rel_subsumes_matches(rel_post, rel_step, param_env1, eval_inst_ext_spec(inst, inst_len, ext, s1).unwrap().0);
                            lemma_rel_subsumes_matches(rel_post, rel_step, param_env2, eval_inst_ext_spec(inst, inst_len, ext, s2).unwrap().0);
                        };
                        lemma_m3_hints_inv_step_ext_plain(
                            *func, *block, code@, code_base, rdata_base, rdata@,
                            step_pre_core, core, pre_ovs, step_pre_var, cur_var,
                            inst, inst_len, idx as nat, policy.single_trace,
                        );
                    }
                }
            } else {
                if !check_state_var_bounds_exec(
                    block.nodes, func.regions, &core, &overrides, ov_len, &var_bounds, step_pre_var,
                ) {
                    return false;
                }
                let mut bound_load: Option<FreshLoadBind> = None;
                if !step_sym_inst(
                    block.nodes, block.num_vars, func.regions, block.steps, rdata_base, rdata,
                    &mut core, &mut overrides, &mut ov_len, bctx, &mut cur_var, &mut bound_load,
                    inst, inst_len, &block.inst_hints[idx],
                ) {
                    return false;
                }
                if let Some(flb) = bound_load {
                    if (flb.addr_node as usize) >= block.nodes.len()
                        || var_bounds[flb.addr_node as usize] > step_pre_var
                    {
                        return false;
                    }
                }
                proof {
                    let post_ovs = overrides@.subrange(0, ov_len as int);
                    assert(spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == None::<M3BlockCert<'_>>);
                    assert(rps@ == Seq::<ReleasePointSpec>::empty());
                    assert(pre_prs == Seq::<PubMemRange>::empty());
                    assert(cur_untouched == 0u64);
                    assert forall|env_ld: PubEnv|
                        #![trigger spec_instantiate_rel(
                            block.nodes@, func.regions@, step_pre_core.regs@, step_pre_core.flags, step_pre_core.rip, pre_ovs, env_ld,
                        )]
                        spec_steps_hold_prefix(block.nodes@, block.steps@, block.steps@.len() as int, env_ld)
                            && spec_regions_env_valid(block.nodes@, func.regions@, rdata_base, rdata@, env_ld)
                            && spec_fresh_load_env_ok(block.nodes@, func.regions@, pre_ovs, bound_load, env_ld)
                        implies spec_rel_step_post_ok(
                            block.nodes@, func.regions@, func.region_invs@, core, post_ovs,
                            inst, inst_len, env_ld,
                            spec_instantiate_rel(
                                block.nodes@, func.regions@, step_pre_core.regs@, step_pre_core.flags, step_pre_core.rip, pre_ovs, env_ld,
                            ),
                            spec_step_inst_ct(
                                inst, inst_len,
                                spec_instantiate_rel(
                                    block.nodes@, func.regions@, step_pre_core.regs@, step_pre_core.flags, step_pre_core.rip, pre_ovs, env_ld,
                                ),
                            ),
                        )
                    by {
                        assert(spec_step_env_ok(
                            block.nodes@, func.regions@, block.steps@, rdata_base, rdata@,
                            pre_ovs, bound_load, env_ld,
                        ));
                    };
                    lemma_m3_hints_inv_step_plain_base(
                        *func, *block, code@, code_base, rdata_base, rdata@,
                        step_pre_core, core, pre_ovs, post_ovs, step_pre_var, cur_var, bound_load,
                        inst, inst_len, idx as nat, policy.single_trace,
                    );
                }
            }
            if policy.diverging_root {
                if !check_step_if_post_ok(idx, num_hints, core.flags.if_flag, inst) {
                    return false;
                }
                if matches!(inst, X86Inst::Sti) {
                    if idx + 1 != num_hints || !abs_flag_eq_exec(core.flags.if_flag, AbsFlag::Const(true)) {
                        return false;
                    }
                    saw_sti = true;
                }
            }
        }
        if policy.check_cfi_and_stack {
            if !check_sym_rsp_in_stack_region(
                block.nodes, block.num_vars, block.steps,
                func.regions[0].base_node, func.regions[0].len_node, &core.regs,
            ) {
                return false;
            }
            proof {
                let post_ovs = overrides@.subrange(0, ov_len as int);
                assert(!policy.allow_releases);
                assert(spec_eff_m3_block_opt_of(spec_m3_opt_at(spec_m3_funcs_opt_of_ref(m3_funcs), fn_idx as int), b_idx as int) == None::<M3BlockCert<'_>>);
                assert(rps@ == Seq::<ReleasePointSpec>::empty());
                assert(pub_ranges@.subrange(0, pr_len as int) == Seq::<PubMemRange>::empty());
                assert(cur_untouched == 0u64);
                lemma_m2_extend_prefix_safe(
                    *func, *block, code@, code_base, rdata_base, rdata@, core, post_ovs, idx as nat, policy.single_trace,
                );
            }
        }
        idx += 1;
    }

    let k_cur_var = cur_var;
    let ghost k_core = core;
    let ghost k_ovs = overrides@.subrange(0, ov_len as int);
    let ghost k_prs = pub_ranges@.subrange(0, pr_len as int);

    let term_w: &[ReleaseWitness] = if policy.allow_releases {
        match block.term {
            BlockTermCert::Call(_) => {
                let Some(ref m3_cc) = m3_block.call_cert else {
                    return false;
                };
                if m3_block.term_pub_range_load.is_some()
                    || m3_block.term_pub_range_write.is_some()
                    || m3_block.term_rep_strided_copy.is_some()
                {
                    return false;
                }
                if !m3_cc.pre_releases.is_empty() {
                    if !m3_block.term_releases.is_empty() {
                        return false;
                    }
                    m3_cc.pre_releases
                } else {
                    m3_block.term_releases
                }
            }
            _ => m3_block.term_releases,
        }
    } else {
        &[]
    };

    if policy.allow_releases {
        if !check_releases_at_rip_exec(
            block.nodes, block.num_vars, func.regions, block.steps, rdata_base, rdata,
            &mut core, &overrides, ov_len, &mut pub_ranges, &mut pr_len,
            bctx, &mut cur_var, &var_bounds, rps, term_w,
        ) {
            return false;
        }
    } else {
        proof {
            let k_prs_cur = pub_ranges@.subrange(0, pr_len as int);
            assert(term_w@.len() == 0);
            assert(rps@.len() == 0);
            assert forall|s: SpecConcreteState|
                #[trigger] spec_release_reg_vals(rps@, term_w@, s).len() == 0nat
            by {};
            assert forall|env_v: PubEnv, param_env1: Seq<u8>, param_env2: Seq<u8>, s1: SpecConcreteState, s2: SpecConcreteState|
                #![trigger
                    rel_matches(
                        spec_with_pub_ranges(
                            block.nodes@, func.regions@, k_prs_cur, env_v,
                            spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env_v),
                        ),
                        param_env1, s1,
                    ),
                    rel_matches(
                        spec_with_pub_ranges(
                            block.nodes@, func.regions@, k_prs_cur, env_v,
                            spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env_v),
                        ),
                        param_env2, s2,
                    )
                ]
                rel_matches(
                    spec_with_pub_ranges(
                        block.nodes@, func.regions@, k_prs_cur, env_v,
                        spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env_v),
                    ),
                    param_env1, s1,
                )
                && rel_matches(
                    spec_with_pub_ranges(
                        block.nodes@, func.regions@, k_prs_cur, env_v,
                        spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env_v),
                    ),
                    param_env2, s2,
                )
                implies ({
                    let rel_pre_v = spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env_v);
                    let env_out = spec_bind_releases_rw_pub_mem(block.nodes@, func.regions@, k_prs_cur, k_prs_cur, env_v, rel_pre_v.mem, s1);
                    let rel_out = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, k_ovs, env_out);
                    let rel_w_out = spec_with_pub_ranges(block.nodes@, func.regions@, k_prs_cur, env_out, rel_out);
                    spec_collect_releases_at_rip(rps@, s1).is_some()
                        && rel_matches(rel_w_out, param_env1, s1)
                        && (spec_collect_releases_at_rip(rps@, s1) == spec_collect_releases_at_rip(rps@, s2)
                            ==> rel_matches(rel_w_out, param_env2, s2))
                })
            by {
                let rel_pre_v = spec_instantiate_rel(block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env_v);
                let env_out = spec_bind_releases_rw_pub_mem(block.nodes@, func.regions@, k_prs_cur, k_prs_cur, env_v, rel_pre_v.mem, s1);
                let rel_out = spec_instantiate_rel(block.nodes@, func.regions@, core.regs@, core.flags, core.rip, k_ovs, env_out);
                let rel_w_out = spec_with_pub_ranges(block.nodes@, func.regions@, k_prs_cur, env_out, rel_out);
                let rel_w_v = spec_with_pub_ranges(block.nodes@, func.regions@, k_prs_cur, env_v, rel_pre_v);
                assert forall|a: u64| #[trigger] env_out.rw_pub_mem[a] == env_v.rw_pub_mem[a] by {
                    lemma_all_u64_contains(a);
                };
                assert(core == k_core);
                assert(env_out.vars == env_v.vars && env_out.pub_mem == env_v.pub_mem);
                lemma_instantiate_rel_same_rw_pub(
                    block.nodes@, func.regions@, k_core.regs@, k_core.flags, k_core.rip, k_ovs, env_out, env_v,
                );
                assert(rel_out == rel_pre_v);
                assert(rel_w_out.mem =~= rel_w_v.mem) by {
                    assert forall|a: u64| rel_w_out.mem[a] == rel_w_v.mem[a] by {
                        lemma_all_u64_contains(a);
                    };
                };
                assert(rel_w_out == rel_w_v);
            };
        }
    }

    let Some((term_inst, term_len)) = check_decode_at(code, code_base, core.rip) else {
        return false;
    };
    if policy.diverging_root {
        if !check_term_if_policy_ok(func, block, code, code_base, &core, term_inst, saw_sti) {
            return false;
        }
    }
    if policy.check_cfi_and_stack {
        if matches!(block.term, BlockTermCert::Hlt(_)) && !matches!(term_inst, X86Inst::Hlt) {
            return false;
        }
        proof {
            assert(spec_m2_block_safety_funcs(funcs@, fn_idx as int, b_idx as int, code@, code_base, rdata_base, rdata@));
        }
    }

    check_block_term_dispatch(
        funcs, m3_funcs, fn_idx, b_idx, rps, code, code_base, rdata_base, rdata,
        &var_bounds, bctx, core, overrides, ov_len, pub_ranges, pr_len, cur_var,
        term_inst, term_len, term_w, cur_untouched, policy,
        Ghost(k_core), Ghost(k_ovs), Ghost(k_prs), Ghost(k_cur_var),
    )
}

} // verus!
