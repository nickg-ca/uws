//! Symbolic CFG explorer, owned certificate arena, instruction hint builder,
//! edge/call/rep/exit certificate builders for `uws_x86_ct::cert`.

mod calls;
mod calls_analysis;
mod calls_cache;
mod cert_emit;
mod inst_hint;
mod join;
mod prejoin;
mod secrecy_calls;
mod secrecy_pub_ranges;
mod secrecy_releases;
mod secrecy_rep_strided;
mod state;
mod step;

pub use calls::contiguous_secrecy_pub_span_from_off;
pub use calls_analysis::classify_caller_ptr;
pub use calls_analysis::{
    PtrArgInfo, clamp_dyn_sub_region_limit, collect_callee_scalar_ub_cands,
    dyn_rw_pair_provably_separated, same_base_dyn_const_gap, should_pull_ptr_region_into_static,
    single_trace_sub_jcc_cand_reg, single_trace_zext_cand_reg, strided_dyn_const_sub_len,
};
pub use calls_cache::rebuild_shape_key_with_regions;
pub use cert_emit::{
    OwnedBlockReleaseCert, OwnedCallReleaseCert, OwnedFuncReleaseCert, OwnedInstReleaseCert,
    build_uws_irq_eoi_isr_release_cert, check_owned_bundle, check_owned_safety_bundle,
    check_owned_secrecy_bundle, check_partial_secrecy_bundle, decode_at_rip, diagnose_owned_bundle,
    diagnose_owned_secrecy_bundle, prove_all_func_regions_valid,
};
pub use inst_hint::build_inst_hint;
pub use inst_hint::byte_covered_by_region_inv;
pub use inst_hint::tighten_store_sub_range_for_invs;
pub use join::prove_abs_byte_embed_subsumes;
pub use join::{
    WidenJoinOutcome, WidenPlanOutcome, apply_widen_slot_plan, infer_slot_var_subst,
    plan_widen_slot_for_join, plan_widen_slot_for_join_with_prune, widen_slot_for_join,
    widen_slot_for_join_with_sig,
};
pub use join::{embed_nodes_into_dag, prove_abs_flag_embed_subsumes, prove_constraint_in_ctx};
pub use join::{infer_header_var_subst, widen_header_slot};
pub use secrecy_calls::compute_secrecy_untouched_masks;
pub use secrecy_pub_ranges::{
    build_secrecy_edge_range_maps, probe_declared_entry_pub_ok, try_synthesize_b4a_merge_region,
    try_synthesize_b4b_promote_ovs,
};
pub use state::{
    collect_loop_body_cmp_imm_guards, compute_entry_dead_regs_cfg,
    compute_entry_dead_regs_cfg_with_ret_mask, compute_entry_killed_reg_bytes_flags,
    compute_entry_killed_regs_flags, compute_entry_must_pub_bytes, prune_dead_assumptions,
    single_trace_cmov_ptr_secret_flag, slot_bounded_call_arg_mask, stack_cmp_discriminant_mismatch,
    sym_nodes_struct_eq,
};

use std::collections::{HashMap, HashSet};
use uws_ct_dag::dag::{ProofCtx, SymDag};
use uws_ct_dag::loops::HeaderVarKind;
use uws_x86_ct::symbolic::bundle::SteadyStateLayoutExec;
use uws_x86_ct::symbolic::cert::{
    AltCallRet, AltExitSpec, BlockCert, BlockTermCert, CallCert, CalleeMemTransfer,
    CalleeRegionBind, EdgeCert, HltCert, HltIrqCert, IretqCert, RepCert,
};
use uws_x86_ct::symbolic::domain::{
    AbsByte, Constraint, FreshVarDecl, MemRegionSpec, RegionValInv, SymFlags, SymNode,
    TrackedMemByte, VerifiedStep,
};
use uws_x86_ct::symbolic::step::{InstCertHint, MemAccessCert, PubOpHint, SymCoreState};

#[derive(Clone, Debug)]
pub struct OwnedEdgeCert {
    pub target_block: u16,
    pub var_subst: Vec<u16>,
    pub node_map: Vec<u16>,
    pub edge_hyps: Vec<Constraint>,
    pub edge_hyp_sources: Vec<Option<u16>>,
    pub edge_steps: Vec<VerifiedStep>,
    pub assumption_proofs: Vec<u16>,
    pub reg_eq_steps: [Option<u16>; 128],
    pub flag_eq_steps: [Option<u16>; 8],
    pub ov_eq_steps: Vec<Option<u16>>,
}

impl OwnedEdgeCert {
    pub fn as_ref(&self) -> EdgeCert<'_> {
        EdgeCert {
            target_block: self.target_block,
            var_subst: &self.var_subst,
            node_map: &self.node_map,
            edge_hyps: &self.edge_hyps,
            edge_hyp_sources: &self.edge_hyp_sources,
            edge_steps: &self.edge_steps,
            assumption_proofs: &self.assumption_proofs,
            reg_eq_steps: &self.reg_eq_steps,
            flag_eq_steps: self.flag_eq_steps,
            ov_eq_steps: &self.ov_eq_steps,
        }
    }
}

#[derive(Clone, Debug)]
pub struct OwnedRepCert {
    pub rcx_hint: PubOpHint,
    pub zero_node: u16,
    pub done_edge: Option<OwnedEdgeCert>,
    pub body_hyps: Vec<Constraint>,
    pub body_hyp_sources: Vec<Option<u16>>,
    pub body_steps: Vec<VerifiedStep>,
    pub rsi_hint: Option<PubOpHint>,
    pub rdi_hint: Option<PubOpHint>,
    pub src_mem: Option<MemAccessCert>,
    pub dst_mem: Option<MemAccessCert>,
    pub new_rsi_raw_node: u16,
    pub new_rsi_node: u16,
    pub new_rsi_eq_step: Option<u16>,
    pub new_rdi_raw_node: u16,
    pub new_rdi_node: u16,
    pub new_rdi_eq_step: Option<u16>,
    pub new_rcx_raw_node: u16,
    pub new_rcx_node: u16,
    pub new_rcx_eq_step: Option<u16>,
    pub loop_edge: Option<OwnedEdgeCert>,
}

impl OwnedRepCert {
    pub fn as_cert_ref(&self) -> RepCert<'_> {
        RepCert {
            rcx_hint: self.rcx_hint,
            zero_node: self.zero_node,
            done_edge: self.done_edge.as_ref().map(OwnedEdgeCert::as_ref),
            body_hyps: &self.body_hyps,
            body_hyp_sources: &self.body_hyp_sources,
            body_steps: &self.body_steps,
            rsi_hint: self.rsi_hint,
            rdi_hint: self.rdi_hint,
            src_mem: self.src_mem,
            dst_mem: self.dst_mem,
            new_rsi_raw_node: self.new_rsi_raw_node,
            new_rsi_node: self.new_rsi_node,
            new_rsi_eq_step: self.new_rsi_eq_step,
            new_rdi_raw_node: self.new_rdi_raw_node,
            new_rdi_node: self.new_rdi_node,
            new_rdi_eq_step: self.new_rdi_eq_step,
            new_rcx_raw_node: self.new_rcx_raw_node,
            new_rcx_node: self.new_rcx_node,
            new_rcx_eq_step: self.new_rcx_eq_step,
            loop_edge: self.loop_edge.as_ref().map(OwnedEdgeCert::as_ref),
        }
    }
}

#[derive(Clone, Debug)]
pub struct OwnedAltCallRet {
    pub exit_mem_transfers: Vec<CalleeMemTransfer>,
    pub callee_exit_var_nodes: Vec<u16>,
    pub callee_exit_node_map: Vec<u16>,
    pub ret_edge: OwnedEdgeCert,
}

impl OwnedAltCallRet {
    pub fn as_cert_ref(&self) -> AltCallRet<'_> {
        AltCallRet {
            exit_mem_transfers: &self.exit_mem_transfers,
            callee_exit_var_nodes: &self.callee_exit_var_nodes,
            callee_exit_node_map: &self.callee_exit_node_map,
            ret_edge: self.ret_edge.as_ref(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct OwnedAltExitSpec {
    pub postconditions: Vec<Constraint>,
    pub exit_core: SymCoreState,
    pub exit_overrides: Vec<TrackedMemByte>,
}

impl OwnedAltExitSpec {
    pub fn as_cert_ref(&self) -> AltExitSpec<'_> {
        AltExitSpec {
            postconditions: &self.postconditions,
            exit_core: self.exit_core,
            exit_overrides: &self.exit_overrides,
        }
    }
}

#[derive(Clone, Debug)]
pub struct OwnedCallCert {
    pub callee_idx: u16,
    pub rsp_hint: PubOpHint,
    pub new_rsp_raw_node: u16,
    pub new_rsp_node: u16,
    pub new_rsp_eq_step: Option<u16>,
    pub push_mem: MemAccessCert,
    pub ret_addr_const_node: u16,
    pub ret_addr_eq_step: Option<u16>,
    pub callee_var_subst: Vec<u16>,
    pub callee_node_map: Vec<u16>,
    pub callee_precond_proofs: Vec<u16>,
    pub entry_reg_eq_steps: [Option<u16>; 128],
    pub entry_flag_eq_steps: [Option<u16>; 8],
    pub entry_ov_eq_steps: Vec<Option<u16>>,
    pub region_binds: Vec<CalleeRegionBind>,
    pub exit_mem_transfers: Vec<CalleeMemTransfer>,
    pub callee_exit_var_nodes: Vec<u16>,
    pub callee_exit_node_map: Vec<u16>,
    pub ret_edge: OwnedEdgeCert,
    pub alt_ret: Option<OwnedAltCallRet>,
}

impl OwnedCallCert {
    pub fn as_cert_ref(&self) -> CallCert<'_> {
        CallCert {
            callee_idx: self.callee_idx,
            rsp_hint: self.rsp_hint,
            new_rsp_raw_node: self.new_rsp_raw_node,
            new_rsp_node: self.new_rsp_node,
            new_rsp_eq_step: self.new_rsp_eq_step,
            push_mem: self.push_mem,
            ret_addr_const_node: self.ret_addr_const_node,
            ret_addr_eq_step: self.ret_addr_eq_step,
            callee_var_subst: &self.callee_var_subst,
            callee_node_map: &self.callee_node_map,
            callee_precond_proofs: &self.callee_precond_proofs,
            entry_reg_eq_steps: &self.entry_reg_eq_steps,
            entry_flag_eq_steps: self.entry_flag_eq_steps,
            entry_ov_eq_steps: &self.entry_ov_eq_steps,
            region_binds: &self.region_binds,
            exit_mem_transfers: &self.exit_mem_transfers,
            callee_exit_var_nodes: &self.callee_exit_var_nodes,
            callee_exit_node_map: &self.callee_exit_node_map,
            ret_edge: self.ret_edge.as_ref(),
            alt_ret: self.alt_ret.as_ref().map(OwnedAltCallRet::as_cert_ref),
        }
    }
}

#[derive(Clone, Debug)]
pub struct OwnedRetCert {
    pub use_alt_exit: bool,
    pub rsp_hint: PubOpHint,
    pub ret_mem: MemAccessCert,
    pub ret_val_eq_step: Option<u16>,
    pub new_rsp_raw_node: u16,
    pub new_rsp_node: u16,
    pub new_rsp_eq_step: Option<u16>,
    pub exit_extra_var_subst: Vec<u16>,
    pub exit_extra_node_map: Vec<u16>,
    pub exit_postcond_proofs: Vec<u16>,
    pub exit_reg_eq_steps: [Option<u16>; 128],
    pub exit_flag_eq_steps: [Option<u16>; 8],
    pub exit_ov_eq_steps: Vec<Option<u16>>,
}

#[derive(Clone, Debug)]
pub struct OwnedIretqCert {
    pub rsp_hint: PubOpHint,
    pub cs_const_node: u16,
    pub ss_const_node: u16,
    pub frame_rip_mem: MemAccessCert,
    pub rip_val_eq_step: Option<u16>,
    pub frame_cs_mem: MemAccessCert,
    pub cs_val_eq_step: Option<u16>,
    pub frame_rflags_mem: MemAccessCert,
    pub frame_rsp_mem: MemAccessCert,
    pub new_rsp_hint: PubOpHint,
    pub frame_ss_mem: MemAccessCert,
    pub ss_val_eq_step: Option<u16>,
    pub exit_postcond_proofs: Vec<u16>,
    pub exit_reg_eq_steps: [Option<u16>; 128],
    pub exit_flag_eq_steps: [Option<u16>; 8],
    pub exit_ov_eq_steps: Vec<Option<u16>>,
}

impl OwnedIretqCert {
    pub fn as_cert_ref(&self) -> IretqCert<'_> {
        IretqCert {
            rsp_hint: self.rsp_hint,
            cs_const_node: self.cs_const_node,
            ss_const_node: self.ss_const_node,
            frame_rip_mem: self.frame_rip_mem,
            rip_val_eq_step: self.rip_val_eq_step,
            frame_cs_mem: self.frame_cs_mem,
            cs_val_eq_step: self.cs_val_eq_step,
            frame_rflags_mem: self.frame_rflags_mem,
            frame_rsp_mem: self.frame_rsp_mem,
            new_rsp_hint: self.new_rsp_hint,
            frame_ss_mem: self.frame_ss_mem,
            ss_val_eq_step: self.ss_val_eq_step,
            exit_postcond_proofs: &self.exit_postcond_proofs,
            exit_reg_eq_steps: &self.exit_reg_eq_steps,
            exit_flag_eq_steps: self.exit_flag_eq_steps,
            exit_ov_eq_steps: &self.exit_ov_eq_steps,
        }
    }
}

#[derive(Clone, Debug)]
pub struct OwnedHltIrqCert {
    pub isr_idx: u16,
    pub isr_scratch_bytes: u32,
    pub stack_region_idx: u8,
    pub sp_off: u32,
    pub rsp_hint: PubOpHint,
    pub sp_off_raw_node: u16,
    pub sp_off_eq_step: Option<u16>,
    pub sp_bound_const_node: u16,
    pub sp_bound_ule_step: Option<u16>,
    pub no_wrap_step: Option<u16>,
    pub resume_edge: OwnedEdgeCert,
}

impl OwnedHltIrqCert {
    pub fn as_cert_ref(&self) -> HltIrqCert<'_> {
        HltIrqCert {
            isr_idx: self.isr_idx,
            isr_scratch_bytes: self.isr_scratch_bytes,
            stack_region_idx: self.stack_region_idx,
            sp_off: self.sp_off,
            rsp_hint: self.rsp_hint,
            sp_off_raw_node: self.sp_off_raw_node,
            sp_off_eq_step: self.sp_off_eq_step,
            sp_bound_const_node: self.sp_bound_const_node,
            sp_bound_ule_step: self.sp_bound_ule_step,
            no_wrap_step: self.no_wrap_step,
            resume_edge: self.resume_edge.as_ref(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct OwnedHltCert {
    pub stay_edge: OwnedEdgeCert,
    pub irq: Option<OwnedHltIrqCert>,
}

impl OwnedHltCert {
    pub fn as_cert_ref(&self) -> HltCert<'_> {
        HltCert {
            stay_edge: self.stay_edge.as_ref(),
            irq: self.irq.as_ref().map(OwnedHltIrqCert::as_cert_ref),
        }
    }
}

#[derive(Clone, Debug)]
pub enum OwnedTermCert {
    Jmp(OwnedEdgeCert),
    Jcc {
        cond_node: Option<u16>,
        flag_eq_step: Option<u16>,
        taken_edge: Option<OwnedEdgeCert>,
        not_taken_edge: Option<OwnedEdgeCert>,
    },
    Ret(Box<OwnedRetCert>),
    Iretq(Box<OwnedIretqCert>),
    Hlt(Box<OwnedHltCert>),
    Rep(Box<OwnedRepCert>),
    Call(Box<OwnedCallCert>),
    Ud2Unreachable(uws_x86_ct::symbolic::cert::Ud2Cert),
    Fallthrough {
        last_hint: InstCertHint,
        edge: OwnedEdgeCert,
    },
}

impl OwnedTermCert {
    pub fn as_ref(&self) -> BlockTermCert<'_> {
        match self {
            OwnedTermCert::Jmp(edge) => BlockTermCert::Jmp {
                edge: edge.as_ref(),
            },
            OwnedTermCert::Jcc {
                cond_node,
                flag_eq_step,
                taken_edge,
                not_taken_edge,
            } => BlockTermCert::Jcc {
                cond_node: *cond_node,
                flag_eq_step: *flag_eq_step,
                taken_edge: taken_edge.as_ref().map(OwnedEdgeCert::as_ref),
                not_taken_edge: not_taken_edge.as_ref().map(OwnedEdgeCert::as_ref),
            },
            OwnedTermCert::Ret(rc) => BlockTermCert::Ret {
                use_alt_exit: rc.use_alt_exit,
                rsp_hint: rc.rsp_hint,
                ret_mem: rc.ret_mem,
                ret_val_eq_step: rc.ret_val_eq_step,
                new_rsp_raw_node: rc.new_rsp_raw_node,
                new_rsp_node: rc.new_rsp_node,
                new_rsp_eq_step: rc.new_rsp_eq_step,
                exit_extra_var_subst: &rc.exit_extra_var_subst,
                exit_extra_node_map: &rc.exit_extra_node_map,
                exit_postcond_proofs: &rc.exit_postcond_proofs,
                exit_reg_eq_steps: &rc.exit_reg_eq_steps,
                exit_flag_eq_steps: rc.exit_flag_eq_steps,
                exit_ov_eq_steps: &rc.exit_ov_eq_steps,
            },
            OwnedTermCert::Iretq(ic) => BlockTermCert::Iretq(ic.as_cert_ref()),
            OwnedTermCert::Hlt(hc) => BlockTermCert::Hlt(hc.as_cert_ref()),
            OwnedTermCert::Rep(rep) => BlockTermCert::Rep(rep.as_cert_ref()),
            OwnedTermCert::Call(call) => BlockTermCert::Call(call.as_cert_ref()),
            OwnedTermCert::Ud2Unreachable(uc) => BlockTermCert::Ud2Unreachable(*uc),
            OwnedTermCert::Fallthrough { last_hint, edge } => BlockTermCert::Fallthrough {
                last_hint: *last_hint,
                edge: edge.as_ref(),
            },
        }
    }
}

fn find_contradiction_cert(
    nodes: &[SymNode],
    steps: &[VerifiedStep],
) -> Option<uws_x86_ct::symbolic::cert::Ud2Cert> {
    for (i, st) in steps.iter().enumerate() {
        let fs = i as u16;
        match st.out {
            Constraint::Ne { a, b } => {
                if a == b {
                    return Some(uws_x86_ct::symbolic::cert::Ud2Cert {
                        false_step: fs,
                        alt_step: None,
                    });
                }
                for (j, st2) in steps.iter().enumerate() {
                    if let Constraint::Eq { a: a2, b: b2 } = st2.out {
                        if (a2 == a && b2 == b) || (a2 == b && b2 == a) {
                            return Some(uws_x86_ct::symbolic::cert::Ud2Cert {
                                false_step: fs,
                                alt_step: Some(j as u16),
                            });
                        }
                    }
                }
            }
            Constraint::Ult { a, b } => {
                if a == b {
                    return Some(uws_x86_ct::symbolic::cert::Ud2Cert {
                        false_step: fs,
                        alt_step: None,
                    });
                }
                if let (Some(&SymNode::Const(va)), Some(&SymNode::Const(vb))) =
                    (nodes.get(a as usize), nodes.get(b as usize))
                {
                    if va >= vb {
                        return Some(uws_x86_ct::symbolic::cert::Ud2Cert {
                            false_step: fs,
                            alt_step: None,
                        });
                    }
                }
                for (j, st2) in steps.iter().enumerate() {
                    if st2.out == (Constraint::Ule { a: b, b: a }) {
                        return Some(uws_x86_ct::symbolic::cert::Ud2Cert {
                            false_step: fs,
                            alt_step: Some(j as u16),
                        });
                    }
                }
            }
            Constraint::Ule { a, b } => {
                if let (Some(&SymNode::Const(va)), Some(&SymNode::Const(vb))) =
                    (nodes.get(a as usize), nodes.get(b as usize))
                {
                    if va > vb {
                        return Some(uws_x86_ct::symbolic::cert::Ud2Cert {
                            false_step: fs,
                            alt_step: None,
                        });
                    }
                }
            }
            Constraint::Eq { a, b } => {
                if let (Some(&SymNode::Const(va)), Some(&SymNode::Const(vb))) =
                    (nodes.get(a as usize), nodes.get(b as usize))
                {
                    if va != vb {
                        return Some(uws_x86_ct::symbolic::cert::Ud2Cert {
                            false_step: fs,
                            alt_step: None,
                        });
                    }
                }
            }
            Constraint::FlagEq { flag_node, val } => {
                for (j, st2) in steps.iter().enumerate() {
                    if st2.out
                        == (Constraint::FlagEq {
                            flag_node,
                            val: !val,
                        })
                    {
                        return Some(uws_x86_ct::symbolic::cert::Ud2Cert {
                            false_step: fs,
                            alt_step: Some(j as u16),
                        });
                    }
                }
            }
            _ => {}
        }
    }
    None
}

#[derive(Clone, Debug)]
pub struct OwnedBlockCert {
    pub num_vars: u16,
    pub num_entry_vars: u16,
    pub num_entry_assumptions: u16,
    pub fresh_vars: Vec<FreshVarDecl>,
    pub entry_node_len: u16,
    pub nodes: Vec<SymNode>,
    pub assumptions: Vec<Constraint>,
    pub entry_core: SymCoreState,
    pub entry_overrides: Vec<TrackedMemByte>,
    pub steps: Vec<VerifiedStep>,
    pub inst_hints: Vec<InstCertHint>,
    pub term: OwnedTermCert,
}

impl OwnedBlockCert {
    pub fn as_ref(&self) -> BlockCert<'_> {
        BlockCert {
            num_vars: self.num_vars,
            num_entry_vars: self.num_entry_vars,
            num_entry_assumptions: self.num_entry_assumptions,
            fresh_vars: &self.fresh_vars,
            entry_node_len: self.entry_node_len,
            nodes: &self.nodes,
            assumptions: &self.assumptions,
            entry_core: self.entry_core,
            entry_overrides: &self.entry_overrides,
            steps: &self.steps,
            inst_hints: &self.inst_hints,
            term: self.term.as_ref(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct OwnedFuncCert {
    pub name: String,
    pub entry_rip: u64,
    pub expected_irq_rip: Option<u64>,
    pub isr_frame_region: Option<u8>,
    pub num_func_vars: u16,
    pub num_exit_vars: u16,
    pub entry_func_node_len: u16,
    pub ret_addr_node: u16,
    pub func_nodes: Vec<SymNode>,
    pub preconditions: Vec<Constraint>,
    pub precond_steps: Vec<VerifiedStep>,
    pub postconditions: Vec<Constraint>,
    pub regions: Vec<MemRegionSpec>,
    pub region_invs: Vec<RegionValInv>,
    pub entry_core: SymCoreState,
    pub entry_overrides: Vec<TrackedMemByte>,
    pub exit_core: SymCoreState,
    pub exit_overrides: Vec<TrackedMemByte>,
    pub alt_exit: Option<OwnedAltExitSpec>,
    pub blocks: Vec<OwnedBlockCert>,
    pub uses_simd: bool,
    pub block_entry_ymms: Vec<uws_x86_ct::symbolic::simd::SymYmmState>,
    pub exit_ymm: Option<uws_x86_ct::symbolic::simd::SymYmmState>,
}

/// Certified function pairing its base M1/M2 certificate with its optional M3 release overlay.
#[derive(Clone, Debug)]
pub struct OwnedCertifiedFunc {
    pub base: OwnedFuncCert,
    pub release: Option<OwnedFuncReleaseCert>,
}

impl OwnedCertifiedFunc {
    pub fn new(base: OwnedFuncCert, release: Option<OwnedFuncReleaseCert>) -> Self {
        Self { base, release }
    }

    pub fn base_only(base: OwnedFuncCert) -> Self {
        Self {
            base,
            release: None,
        }
    }
}

/// Finalized block pairing its base M1/M2 certificate with its optional M3 release overlay.
#[derive(Clone, Debug)]
pub struct OwnedCertifiedBlock {
    pub base: std::rc::Rc<OwnedBlockCert>,
    pub release: Option<std::rc::Rc<OwnedBlockReleaseCert>>,
}

impl OwnedCertifiedBlock {
    pub fn new(base: OwnedBlockCert, release: Option<OwnedBlockReleaseCert>) -> Self {
        Self {
            base: std::rc::Rc::new(base),
            release: release.map(std::rc::Rc::new),
        }
    }
}

/// Owned steady-state entry layout (`H-BOOT-1`) borrowing into `SteadyStateLayoutExec`.
#[derive(Clone, Debug)]
pub struct OwnedSteadyStateLayout {
    pub stack_top: u64,
    pub run_network_rip: u64,
    pub isr_entry_rip: u64,
    pub sentinel_rip: u64,
    pub num_func_vars: u16,
    pub func_nodes: Vec<SymNode>,
    pub preconditions: Vec<Constraint>,
    pub regions: Vec<MemRegionSpec>,
    pub region_invs: Vec<RegionValInv>,
    pub entry_core: SymCoreState,
    pub entry_overrides: Vec<TrackedMemByte>,
}

impl OwnedSteadyStateLayout {
    pub fn as_exec(&self) -> SteadyStateLayoutExec<'_> {
        SteadyStateLayoutExec {
            stack_top: self.stack_top,
            run_network_rip: self.run_network_rip,
            isr_entry_rip: self.isr_entry_rip,
            sentinel_rip: self.sentinel_rip,
            num_func_vars: self.num_func_vars,
            func_nodes: &self.func_nodes,
            preconditions: &self.preconditions,
            regions: &self.regions,
            region_invs: &self.region_invs,
            entry_core: self.entry_core,
            entry_overrides: &self.entry_overrides,
        }
    }
}

#[derive(Clone, Debug)]
pub struct BlockSlot {
    pub num_vars: u16,
    pub outer_vars: u16,
    pub header_vars: Vec<HeaderVarKind>,
    pub entry_node_len: u16,
    pub entry_nodes: std::rc::Rc<Vec<SymNode>>,
    pub assumptions: Vec<Constraint>,
    pub entry_core: SymCoreState,
    pub entry_overrides: Vec<TrackedMemByte>,
    pub loop_scope: Option<u16>,
    pub parent_loop_scope: Option<u16>,
    pub rep_done_slot: Option<u16>,
    pub is_loop_header: bool,
    pub widen_count: u8,
    /// Every join-widening applied to this slot, in order, so in-flight edge certificates
    /// built before a widening (e.g. a `Jcc` taken edge held while its fallthrough explores)
    /// can be patched afterwards.
    pub widen_patches: Vec<DiamondPatch>,
    /// Memoized join-widening drop sets that previously caused this slot to fail or
    /// poison return registers at top level (`widen_depth == 0`), cleared whenever
    /// `widen_count` increments.
    pub failed_widens: Vec<FailedWidenSig>,
    pub explored: bool,
    pub entry_pub_ranges: Vec<uws_x86_ct::symbolic::cert::PubMemRange>,
    pub entry_ymm: Option<Box<uws_x86_ct::symbolic::simd::SymYmmState>>,
    pub final_block: Option<OwnedCertifiedBlock>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FailedWidenSig {
    pub drop_reg_lo: u64,
    pub drop_reg_hi: u64,
    pub drop_flag: u8,
    pub dropped_assumps: Vec<u16>,
    pub dropped_ovs: Vec<(u8, u32)>,
}

impl FailedWidenSig {
    pub fn is_subset_of(&self, other: &Self) -> bool {
        (self.drop_reg_lo & !other.drop_reg_lo) == 0
            && (self.drop_reg_hi & !other.drop_reg_hi) == 0
            && (self.drop_flag & !other.drop_flag) == 0
            && self
                .dropped_assumps
                .iter()
                .all(|a| other.dropped_assumps.binary_search(a).is_ok())
            && self
                .dropped_ovs
                .iter()
                .all(|o| other.dropped_ovs.binary_search(o).is_ok())
    }
}

#[derive(Clone, Debug)]
pub struct DiamondPatch {
    pub keep_assump: Vec<bool>,
    pub drop_reg: [bool; 128],
    pub drop_flag: [bool; 8],
    pub keep_ov: Vec<bool>,
    pub keep_pr: Vec<bool>,
}

fn apply_diamond_patch(ec: &mut OwnedEdgeCert, p: &DiamondPatch) {
    let mut na = Vec::new();
    for (k, &st) in ec.assumption_proofs.iter().enumerate() {
        if p.keep_assump.get(k).copied().unwrap_or(true) {
            na.push(st);
        }
    }
    ec.assumption_proofs = na;
    for i in 0..128 {
        if p.drop_reg[i] {
            ec.reg_eq_steps[i] = None;
        }
    }
    for fi in 0..8 {
        if p.drop_flag[fi] {
            ec.flag_eq_steps[fi] = None;
        }
    }
    let mut no = Vec::new();
    for (oi, &st) in ec.ov_eq_steps.iter().enumerate() {
        if p.keep_ov.get(oi).copied().unwrap_or(true) {
            no.push(st);
        }
    }
    ec.ov_eq_steps = no;
}

pub fn apply_diamond_patch_secrecy_edges(
    edge_maps: &mut Vec<uws_x86_ct::symbolic::cert::M3EdgeRangeMap>,
    p: &DiamondPatch,
) {
    if p.keep_pr.is_empty() {
        return;
    }
    let mut next = Vec::with_capacity(edge_maps.len());
    for (i, &m) in edge_maps.iter().enumerate() {
        if p.keep_pr.get(i).copied().unwrap_or(true) {
            next.push(m);
        }
    }
    *edge_maps = next;
}

#[derive(Clone, Debug)]
pub struct HeaderBackEdgeFailure {
    pub h_idx: u16,
    pub var_subst: Vec<u16>,
    pub back_dag: SymDag,
    pub back_ctx: ProofCtx,
    pub dest_core: SymCoreState,
    pub dest_ovs: Vec<TrackedMemByte>,
    pub dest_prs: Vec<uws_x86_ct::symbolic::cert::PubMemRange>,
    pub dest_ymm: Option<Box<uws_x86_ct::symbolic::simd::SymYmmState>>,
}

pub(in crate::explorer) fn sanitize_ymm_for_entry(
    ymm: &uws_x86_ct::symbolic::simd::SymYmmState,
    entry_func_node_len: u16,
) -> uws_x86_ct::symbolic::simd::SymYmmState {
    let mut out = *ymm;
    for b in &mut out.bytes {
        if let AbsByte::PubExpr { node, .. } = *b {
            if node >= entry_func_node_len {
                *b = AbsByte::Secret;
            }
        }
    }
    out
}

pub(in crate::explorer) fn widen_ymm_state(
    target: &mut uws_x86_ct::symbolic::simd::SymYmmState,
    actual: &uws_x86_ct::symbolic::simd::SymYmmState,
    entry_func_node_len: u16,
) -> bool {
    let mut changed = false;
    for i in 0..512usize {
        let t = target.bytes[i];
        let a = actual.bytes[i];
        let keep = match (t, a) {
            (AbsByte::Secret, _) => AbsByte::Secret,
            (AbsByte::Const(x), AbsByte::Const(y)) if x == y => t,
            (AbsByte::Param(x), AbsByte::Param(y)) if x == y => t,
            (AbsByte::CallerXmm(x), AbsByte::CallerXmm(y)) if x == y => t,
            (
                AbsByte::PubExpr {
                    node: n1,
                    byte_idx: b1,
                },
                AbsByte::PubExpr {
                    node: n2,
                    byte_idx: b2,
                },
            ) if n1 == n2 && b1 == b2 && n1 < entry_func_node_len => t,
            _ => AbsByte::Secret,
        };
        if keep != t {
            target.bytes[i] = keep;
            changed = true;
        }
    }
    changed
}

#[derive(Clone, Debug)]
struct RetSite {
    block_idx: usize,
    dag: SymDag,
    ctx: ProofCtx,
    post_ret_regs: [AbsByte; 128],
    post_ret_flags: SymFlags,
    post_ret_ovs: Vec<TrackedMemByte>,
    post_ret_pub_ranges: Vec<uws_x86_ct::symbolic::cert::PubMemRange>,
    rsp_hint: PubOpHint,
    ret_mem: MemAccessCert,
    ret_val_eq_step: Option<u16>,
    new_rsp_raw_node: u16,
    new_rsp_node: u16,
    new_rsp_eq_step: Option<u16>,
}

/// Configuration enabling Milestone M3 steady-state secrecy verification (`check_m3_bundle`).
#[derive(Clone, Debug)]
pub struct SecrecyExplorerConfig {
    pub rps: Vec<uws_x86_ct::isa::model::ReleasePointSpec>,
    /// Release-point indices grouped by exact `rip`, sorted in ascending `rp_idx` order.
    pub rps_by_rip: HashMap<u64, Vec<usize>>,
}

impl SecrecyExplorerConfig {
    #[allow(dead_code)]
    pub fn new(rps: Vec<uws_x86_ct::isa::model::ReleasePointSpec>) -> Self {
        let mut rps_by_rip: HashMap<u64, Vec<usize>> = HashMap::new();
        for (idx, rp) in rps.iter().enumerate() {
            rps_by_rip.entry(rp.rip).or_default().push(idx);
        }
        Self { rps, rps_by_rip }
    }

    pub(super) fn rp_regs_mask_at(&self, rip: u64) -> u16 {
        let Some(idxs) = self.rps_by_rip.get(&rip) else {
            return 0;
        };
        let mut mask = 0u16;
        let add_val_src = |src: uws_x86_ct::isa::model::ReleaseValSource, m: &mut u16| {
            if let uws_x86_ct::isa::model::ReleaseValSource::Reg { reg, .. } = src
                && (reg as usize) < 16
            {
                *m |= 1u16 << reg;
            }
        };
        for &idx in idxs {
            match self.rps[idx].what {
                uws_x86_ct::isa::model::ReleaseWhat::Reg { reg, .. } => {
                    if (reg as usize) < 16 {
                        mask |= 1u16 << reg;
                    }
                }
                uws_x86_ct::isa::model::ReleaseWhat::MemSlice {
                    ptr_src, len_src, ..
                } => {
                    add_val_src(ptr_src, &mut mask);
                    add_val_src(len_src, &mut mask);
                }
            }
        }
        mask
    }
}

/// Configuration enabling Milestone M2 steady-state exploration (`run_network` + ISR + 512 KiB stack).
#[derive(Clone, Debug)]
pub struct SafetyExplorerConfig {
    pub stack_top: u64,
    pub nic_base: u64,
    pub isr_entry_rip: u64,
    pub isr_postorder_idx: usize,
    pub isr_scratch_bytes: u32,
    pub single_trace_pub_rng: bool,
    pub verbose: bool,
    /// Map from function entry RIP -> set of static `.data`/`.bss` global base VMAs transitively referenced.
    pub func_static_refs: HashMap<u64, HashSet<u64>>,
}

/// Per-region callee signature refinement discovered after Pass 1 certification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegionRefinement {
    pub written: bool,
    pub tight_len: Option<u64>,
    /// If `Some(offs)` (sorted unique byte offsets), only propagate caller `Const`/`PubExpr`
    /// overrides at those offsets into `c_entry_ovs` for this region.
    pub needed_pub_offs: Option<Vec<u32>>,
}

/// Merge multiple same-length `target_refinements` candidates into a single compatible refinement:
/// - `written` is the OR across all candidates (never marks a written region read-only),
/// - `tight_len` is preserved only if every candidate agrees on the exact same value (otherwise `None`
///   so differing caller buffer sizes do not cause false OOB failures in `target_fast_hit`),
/// - `needed_pub_offs` is the sorted deduplicated union when all candidates are `Some`, else `None`.
pub fn merge_target_refinements(cands: &[Vec<RegionRefinement>]) -> Vec<RegionRefinement> {
    assert!(!cands.is_empty());
    if cands.len() == 1 {
        return cands[0].clone();
    }
    let n = cands[0].len();
    let mut out = Vec::with_capacity(n);
    for r in 0..n {
        let written = cands.iter().any(|c| c[r].written);
        let first_tl = cands[0][r].tight_len;
        let tight_len = if cands.iter().all(|c| c[r].tight_len == first_tl) {
            first_tl
        } else {
            None
        };
        let needed_pub_offs = if cands.iter().all(|c| c[r].needed_pub_offs.is_some()) {
            let mut u: Vec<u32> = Vec::new();
            for c in cands {
                if let Some(ref offs) = c[r].needed_pub_offs {
                    u.extend_from_slice(offs);
                }
            }
            u.sort_unstable();
            u.dedup();
            Some(u)
        } else {
            None
        };
        out.push(RegionRefinement {
            written,
            tight_len,
            needed_pub_offs,
        });
    }
    out
}

#[derive(Default, Clone, Debug)]
struct RipHotStats {
    visits: usize,
    fresh_slots: usize,
    pass1_hits: usize,
    pass2_ok: usize,
    pass2_rb_err: usize,
    pass2_rb_poison: usize,
    pass2_widen_false: usize,
    self_us: u128,
    first_rb_err: Option<String>,
}

/// Active skip-if diamond pre-join capture (`if cond { short_straight_line_body } join:`).
pub(super) struct PrejoinState {
    pub join_rip: u64,
    pub loop_scope: Option<u16>,
    pub skip_dag: SymDag,
    pub skip_assumptions: Vec<Constraint>,
    pub skip_core: SymCoreState,
    pub skip_ovs: Vec<TrackedMemByte>,
    pub captured_slot: Option<u16>,
    pub aborted: bool,
}

/// Shared interprocedural exploration arena for a single root entry point's `CertBundle`.
pub struct BundleBuilder<'a> {
    pub code_base: u64,
    pub code: &'a [u8],
    pub rdata_base: u64,
    pub rdata: &'a [u8],
    pub symbols: &'a [(u64, String)],
    /// Completed callee `OwnedCertifiedFunc`s in postorder (callees pushed as they finish).
    pub postorder_callees: Vec<OwnedCertifiedFunc>,
    /// Cache mapping `(entry_rip, signature_key)` -> index in `postorder_callees`.
    pub callee_cache: HashMap<(u64, String), usize>,
    /// Secondary cache mapping `(entry_rip, entry_shape_key_without_preconds)` -> candidate
    /// indices in `postorder_callees` for sound precondition-subsumption reuse when a caller
    /// satisfies a cached callee's weaker preconditions under an identical entry state.
    pub callee_by_entry_shape: HashMap<(u64, String), Vec<usize>>,
    /// Per-target list of all certified `postorder_callees` indices for structural subsumption
    /// lookup (e.g. matching a cached cert's `Var` arg/cap against a caller's `Const` or subset
    /// of entry overrides / dead callee-saved registers).
    pub callee_by_target: HashMap<u64, Vec<usize>>,
    /// `(target, vcs_mask)` pairs for which M2 2nd-call constant-argument generalization has already been attempted.
    pub generalize_tried: HashSet<(u64, u16)>,
    /// Negative cache mapping `(entry_rip, signature_key)` -> deterministic certification error
    /// (excludes timeout/recursion/step-budget failures) to skip repeated failing speculative
    /// callee retries across Pass-2 widening candidates.
    pub callee_fail_cache: HashMap<(u64, String), String>,
    /// Cache mapping `(entry_rip, pass1_sig_key)` -> per-region refinements.
    pub refinement_cache: HashMap<(u64, String), Vec<RegionRefinement>>,
    /// Per-target previously discovered refinements to short-circuit Pass 1 via `callee_cache`.
    pub target_refinements: HashMap<u64, Vec<Vec<RegionRefinement>>>,
    /// Callee targets whose certification exceeded 4s: `try_cands` still checks `callee_cache`
    /// subsumption for them, but skips speculative re-certification and falls straight to probe.
    pub expensive_targets: HashSet<u64>,
    /// Per `(callee_rip, num_regions, r_idx)` max observed constant written length from
    /// `analyze_callee_region_usage` (`Some(max_t)` = only constant-bounded writes seen,
    /// `None` = dynamic/unbounded write seen).
    pub target_written_tight: HashMap<(u64, usize, usize), Option<u64>>,
    /// Per-postorder-callee `(has_branch, needed_pub_offs_per_region)` summary.
    pub callee_usage_summary: HashMap<usize, (bool, Vec<Option<Vec<u32>>>)>,
    /// Cache mapping `entry_rip` -> `(live_in_regs, max_stack_arg_end)` static Win64 ABI usage.
    pub arg_usage_cache: HashMap<u64, ([bool; 16], u64)>,
    /// Cache mapping `entry_rip` -> canonical bucketed transitive stack budget in M2 mode.
    pub callee_stack_budgets: HashMap<u64, u32>,
    /// Per-target cached `v_cs` preserved callee-saved register masks (bits for `[3,5,6,7,12..15]`).
    pub target_vcs_masks: HashMap<u64, Vec<u16>>,
    /// Cache mapping `rip` -> CFG-liveness dead entry GPRs (never read before overwritten).
    pub dead_regs_cache: HashMap<u64, [bool; 16]>,
    /// Per-function cache of `(rip, rsp_off)` -> Pass-2 drop signatures known to poison a public
    /// return register (`RAX`/`RDX`), avoiding repeated speculative rollbacks across sibling slots.
    rip_poison_sigs: HashMap<(u64, Option<u32>), Vec<FailedWidenSig>>,
    /// Active loop-header slot whose body fixpoint is being converged before exploring exit edges.
    body_only_header: Option<u16>,
    /// Active skip-if diamond pre-join capture (saved/restored across recursive callee certification).
    pub(super) prejoin_state: Option<PrejoinState>,
    pub(super) alt_ret_no_widen_slot: Option<u16>,
    /// Active call stack of `entry_rip`s to reject recursion fail-closed.
    pub call_stack: Vec<u64>,
    /// Optional wall-clock budget per root entry point so stuck proof searches fail with diagnostics.
    pub deadline: Option<std::time::Instant>,
    /// Configured wall-clock budget duration in seconds (for accurate timeout diagnostics).
    pub deadline_secs: Option<u64>,
    /// Optional step budget per root entry point (cumulative explorer steps across blocks).
    pub step_count: usize,
    pub max_total_steps: usize,
    /// Human-readable description of the most recent proof goal attempted.
    pub last_goal: String,
    /// Ground constant operands of the most recent flag-setting `Cmp`/`Sub`/`Add` instruction.
    last_flag_consts: Vec<u64>,
    /// Most recent failed inductive back-edge to a synthesized loop header `h_idx` for fixpoint widening.
    pending_header_widen: Option<HeaderBackEdgeFailure>,
    /// Backward-branch target RIPs in the current function (so fall-through preheaders split cleanly at loop headers).
    loop_header_rips: HashSet<u64>,
    /// Explicit `Jmp`/`Jcc` target RIPs in the current function (so fall-through arms split cleanly at shared loop latches).
    cfg_jump_targets: HashSet<u64>,
    /// For targets called from `>= 2` sites in the current function (M2 mode), the union of
    /// callee-saved GPR masks live after any call site to that target, so the first certification
    /// preserves registers needed by sibling call sites in the same caller.
    caller_target_req_vcs: HashMap<u64, u16>,
    /// Active function's `RegionValInv`s (saved/restored across recursive callee calls).
    pub current_region_invs: Vec<RegionValInv>,
    /// Byte offset floor in the active function's `StackFrame` (`regions[0]`) below which
    /// local stack buffers live when `regions[0]` has `RegionDefault::PubUnknown` (protects
    /// prologue-pushed callee-saved registers from being wiped by callee stack-buffer writes).
    pub current_stack_save_floor: Option<u64>,
    /// Per-function M3 offsets `(region_idx, off)` written during DFS exploration.
    pub current_fn_written_offs: HashSet<(u8, u32)>,
    /// Per-function M3 regions that received a symbolic or wide (`> 4096` B) write.
    pub current_fn_written_sym_regions: Vec<bool>,
    /// Nesting depth of active speculative Pass-2 diamond widenings.
    widen_depth: u32,
    /// Baseline `widen_depth` for the innermost synthesized loop-header fixpoint so fresh loops
    /// entered inside an outer Pass-2 widen converge identically to top-level loops (without
    /// polluting `rip_poison_sigs` when `widen_depth > 0`).
    widen_depth_base: u32,
    /// Number of nested Pass-2 widening rollbacks inside the current outer speculative widen
    /// (capped to prevent 2^D backtracking cascades while allowing arbitrarily deep successful joins).
    widen_rollbacks: u32,
    /// Cached `M2_TRACE_HOT` flag for zero-overhead hotspot profiling.
    trace_hot: bool,
    /// Per-function RIP hotspot accumulators pushed on `certify_function_with_invs` entry.
    hot_stack: Vec<HashMap<u64, RipHotStats>>,
    /// Elapsed microseconds spent in nested blocks/callees for computing `self_us`.
    hot_child_us: Vec<u128>,
    /// Optional Milestone M2 steady-state configuration (`None` for M1).
    pub m2: Option<SafetyExplorerConfig>,
    /// Optional Milestone M3 steady-state configuration (`None` for M1/M2).
    pub m3: Option<SecrecyExplorerConfig>,
    /// Entry `PubMemRange` list staged for the next `certify_function_inner` callee invocation.
    pub(super) pending_entry_pub_ranges: Vec<uws_x86_ct::symbolic::cert::PubMemRange>,
    /// Optional declared compositional M2 module contract table (`None` preserves legacy behavior).
    pub m2_contracts: Option<crate::contracts::BoundaryContractTable>,
    /// Entry RIP of the module currently being certified (never treated as an opaque boundary).
    pub active_contract_root_rip: Option<u64>,
    /// Map from `(callee_rip, spec_variant, nonvol_mask)` -> opaque boundary stub index in `postorder_callees`.
    pub contract_stub_indices: HashMap<(u64, usize, u16), usize>,
    /// Recorded compositional boundary calls discharged against declared contracts.
    pub boundary_calls: Vec<crate::contracts::BoundaryCallEdge>,
}

pub const DEFAULT_PER_ENTRY_TIMEOUT_SECS: u64 = 120;

pub const DEFAULT_PER_ENTRY_MAX_STEPS: usize = 250_000;

impl<'a> BundleBuilder<'a> {
    pub fn new(
        code_base: u64,
        code: &'a [u8],
        rdata_base: u64,
        rdata: &'a [u8],
        symbols: &'a [(u64, String)],
    ) -> Self {
        Self {
            code_base,
            code,
            rdata_base,
            rdata,
            symbols,
            postorder_callees: Vec::new(),
            callee_cache: HashMap::new(),
            callee_by_entry_shape: HashMap::new(),
            callee_by_target: HashMap::new(),
            generalize_tried: HashSet::new(),
            callee_fail_cache: HashMap::new(),
            refinement_cache: HashMap::new(),
            target_refinements: HashMap::new(),
            expensive_targets: HashSet::new(),
            target_written_tight: HashMap::new(),
            callee_usage_summary: HashMap::new(),
            arg_usage_cache: HashMap::new(),
            callee_stack_budgets: HashMap::new(),
            target_vcs_masks: HashMap::new(),
            dead_regs_cache: HashMap::new(),
            rip_poison_sigs: HashMap::new(),
            body_only_header: None,
            prejoin_state: None,
            alt_ret_no_widen_slot: None,
            call_stack: Vec::new(),
            deadline: Some(
                std::time::Instant::now()
                    + std::time::Duration::from_secs(DEFAULT_PER_ENTRY_TIMEOUT_SECS),
            ),
            deadline_secs: None,
            step_count: 0,
            max_total_steps: DEFAULT_PER_ENTRY_MAX_STEPS,
            last_goal: String::from("entry"),
            last_flag_consts: Vec::new(),
            pending_header_widen: None,
            loop_header_rips: HashSet::new(),
            cfg_jump_targets: HashSet::new(),
            caller_target_req_vcs: HashMap::new(),
            current_region_invs: Vec::new(),
            current_stack_save_floor: None,
            current_fn_written_offs: HashSet::new(),
            current_fn_written_sym_regions: Vec::new(),
            widen_depth: 0,
            widen_depth_base: 0,
            widen_rollbacks: 0,
            trace_hot: std::env::var_os("M2_TRACE_HOT").is_some(),
            hot_stack: Vec::new(),
            hot_child_us: Vec::new(),
            m2: None,
            m3: None,
            pending_entry_pub_ranges: Vec::new(),
            m2_contracts: None,
            active_contract_root_rip: None,
            contract_stub_indices: HashMap::new(),
            boundary_calls: Vec::new(),
        }
    }

    /// Set a wall-clock deadline of `secs` seconds from now and record the budget for diagnostics.
    pub fn set_deadline_secs(&mut self, secs: u64) {
        self.deadline = Some(std::time::Instant::now() + std::time::Duration::from_secs(secs));
        self.deadline_secs = Some(secs);
    }
}
