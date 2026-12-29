//! Interprocedural callee synthesis, Pass-1/Pass-2 refinement, and binding.

use super::calls_analysis::{
    PtrArgInfo, clamp_dyn_sub_region_limit, classify_caller_ptr, collect_callee_scalar_ub_cands,
    dyn_rw_pair_provably_separated, proven_dyn_off_const_lb, same_base_dyn_const_gap,
    should_pull_ptr_region_into_static, strided_dyn_const_sub_len,
};
use super::inst_hint::byte_covered_by_region_inv;
use super::join::{
    embed_nodes_into_dag, prove_abs_byte_embed_subsumes, prove_abs_flag_embed_subsumes,
    prove_constraint_in_ctx,
};
use super::state::sym_nodes_struct_eq;
use super::{BundleBuilder, OwnedFuncCert, RegionRefinement, merge_target_refinements};
use std::collections::{HashMap, HashSet};
use uws_ct_dag::dag::{
    ProofCtx, REG_R8, REG_R9, REG_RAX, REG_RCX, REG_RDX, REG_RSP, SymDag, abs_word_from_node,
    lookup_override_local, raw_word_node_w64, raw_word_node_w64_from_word, write_reg_local,
};
use uws_x86_ct::isa::model::{AluOp, Width};
use uws_x86_ct::symbolic::cert::CalleeRegionBind;
use uws_x86_ct::symbolic::cert::PubMemRange;
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsFlag, AbsFlagPub, AbsWord, Constraint, MemRegionSpec, ProofRule, RegionDefault,
    RegionKind, RegionValInv, RegionValInvKind, SymFlags, SymNode, TrackedMemByte,
    check_node_embedding, check_range_disjoint_secret_ranges, check_range_inside_one_secret_range,
    lookup_override_abs_exec, map_constraint_exec, region_is_pub_ro_exec, region_is_writable_exec,
    region_uses_overrides_exec,
};
use uws_x86_ct::symbolic::step::{
    MAX_OVERRIDES, MemStrideSlotCert, SymCoreState, check_stride_slot_at_off_node,
};

use super::calls_cache::rebuild_shape_key_with_regions;

mod spec_entry;
mod spec_regions;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum CalleeScalarKey {
    Base(u16),
    DynSubNode(u16, u16),
    DynSubConst(u64, u16),
}
pub(super) fn scalar_key_of(dag: &SymDag, base_n: u16, n: u16) -> Option<CalleeScalarKey> {
    if n < base_n {
        Some(CalleeScalarKey::Base(n))
    } else if let Some(SymNode::AluVal {
        bin_op: AluOp::Sub,
        w: Width::W64,
        a,
        b,
        cf_in: AbsFlagPub::Const(false),
    }) = dag.nodes.get(n as usize).copied()
    {
        if b < base_n {
            if a < base_n {
                Some(CalleeScalarKey::DynSubNode(a, b))
            } else {
                dag.const_of(a)
                    .map(|ac| CalleeScalarKey::DynSubConst(ac, b))
            }
        } else {
            None
        }
    } else {
        None
    }
}
#[derive(Default)]
pub(super) struct CalleeScalarCache {
    tight_max: HashMap<CalleeScalarKey, Option<u64>>,
    lb: HashMap<(CalleeScalarKey, bool), Option<u64>>,
    reg_ub: HashMap<(CalleeScalarKey, u64), bool>,
    ub: HashMap<(CalleeScalarKey, Option<u64>), Option<u64>>,
    ro_base: HashMap<(CalleeScalarKey, u64, u64), bool>,
    ro_end: HashMap<(CalleeScalarKey, CalleeScalarKey, u64, u64), bool>,
    pair_ord: HashMap<(CalleeScalarKey, CalleeScalarKey), Option<(bool, Option<u64>)>>,
    dyn_rw_sep: HashMap<(usize, usize), bool>,
}

pub(super) type CalleeSpecOutput = (
    SymDag,
    Vec<u16>,
    u16,
    Vec<Constraint>,
    Vec<MemRegionSpec>,
    Vec<RegionValInv>,
    SymCoreState,
    Vec<TrackedMemByte>,
    Vec<CalleeRegionBind>,
    Vec<PubMemRange>,
    String,
    String,
);

pub(super) struct CalleeSpecEnv<'e> {
    pub(super) caller_name: &'e str,
    pub(super) caller_regions: &'e [MemRegionSpec],
    pub(super) post_push_core: &'e SymCoreState,
    pub(super) post_push_ovs: &'e [TrackedMemByte],
    pub(super) caller_prs: &'e [PubMemRange],
    pub(super) target: u64,
    pub(super) s_hr: u8,
    pub(super) c_off_ret: u32,
    pub(super) ret_addr_const_node: u16,
    pub(super) caller_stack_reg: MemRegionSpec,
    pub(super) is_chkstk: bool,
    pub(super) c_off_args: u32,
    pub(super) live_in_regs: &'e [bool; 16],
    pub(super) all_arg_nodes: &'e [(u16, bool)],
    pub(super) reg_arg_nodes: &'e [(u8, u16)],
    pub(super) sub_reg_arg_nodes: &'e [(u8, usize, u16)],
    pub(super) stack_qword_args: &'e [(u32, u8, u16)],
    pub(super) arg_win_len: u64,
    pub(super) static_const_regions: &'e [(u8, RegionKind, u64, u64, RegionDefault, bool, bool)],
    pub(super) stack_param_floor: u64,
    pub(super) ptr_infos: &'e [PtrArgInfo],
    pub(super) folded_ro_subslices: &'e [(u16, u8, u16)],
    pub(super) post_push_ov_map: &'e HashMap<(u8, u32), AbsByte>,
    pub(super) base_caller_nodes: u16,
    pub(super) scalar_cache: &'e std::cell::RefCell<CalleeScalarCache>,
    pub(super) caller_region_invs_snap: &'e [RegionValInv],
    pub(super) m2_stack_top: Option<u64>,
    pub(super) is_probestack: bool,
    pub(super) m2_est_budget: Option<u32>,
    pub(super) is_m3: bool,
    pub(super) target_uses_simd: bool,
    pub(super) target_is_pub_simd: bool,
    pub(super) target_sym: &'e str,
}

pub(super) struct CalleeSpecRegions {
    pub(super) c_dag: SymDag,
    pub(super) var_subst: Vec<u16>,
    pub(super) c_ret_node: u16,
    pub(super) c_preconds: Vec<Constraint>,
    pub(super) c_regions: Vec<MemRegionSpec>,
    pub(super) region_binds: Vec<CalleeRegionBind>,
    pub(super) c_entry_regs: [AbsByte; 128],
    pub(super) ptr_callee_nodes: Vec<Option<(u8, u16, Option<u64>)>>,
    pub(super) c_arg_win_len: u64,
    pub(super) first_dyn_cr: usize,
    pub(super) scalar_vars: Vec<(u16, u16)>,
    pub(super) dyn_cap_vars: Vec<u16>,
    pub(super) gen_const_vars: Vec<u16>,
    pub(super) folded_sub_map: Vec<(u16, u16)>,
    pub(super) mapped_cache: Vec<(u16, u16)>,
}
/// Deterministic step-count threshold for classifying a callee probe or refined
/// retry as expensive (used to skip redundant Pass-2 refinements and repeated
/// candidate retries). Replaces wall-clock `>= 4000 ms` checks that made proof
/// search depend on CPU speed (e.g. `TlsTcpConn::send_next_chunk_inner` passing
/// on Apple Silicon but skipping Pass 2 on slower x86_64 runners).
const EXPENSIVE_CALLEE_STEPS: usize = 250_000;

/// Split an 8-byte all-public mixed-source register value `[lo_0..lo_{wb}, hi_{wb}..hi_7]`
/// (e.g. `mov $2, %sil` over a `PubExpr` pointer in `%rsi`) into `(wb, lo_node, hi_node)` so
/// callee-saved preservation keeps both parts exact without wrapping them in a 64-bit `PackBytes`
/// node (which would hide byte-0 bounds like `ev_ret <= 2` on `Ret`).
fn split_mixed_pub_word(dag: &mut SymDag, bytes: &[AbsByte]) -> Option<(usize, u16, u16)> {
    if bytes.len() != 8
        || bytes
            .iter()
            .any(|b| matches!(b, AbsByte::Secret | AbsByte::Param(_)))
    {
        return None;
    }
    // Leave uniform all-Const or single-node PubExpr words to `raw_word_node_w64`.
    if bytes.iter().all(|b| matches!(b, AbsByte::Const(_))) {
        return None;
    }
    if let AbsByte::PubExpr {
        node: n0,
        byte_idx: 0,
    } = bytes[0]
    {
        if (1..8).all(|k| {
            bytes[k]
                == AbsByte::PubExpr {
                    node: n0,
                    byte_idx: k as u8,
                }
        }) {
            return None;
        }
    }
    for wb in [4usize, 2, 1] {
        let lo_rn = if bytes[..wb].iter().all(|b| matches!(b, AbsByte::Const(_))) {
            let mut lo_val = 0u64;
            for (i, b) in bytes[..wb].iter().enumerate() {
                if let AbsByte::Const(c) = *b {
                    lo_val |= (c as u64) << (8 * i);
                }
            }
            dag.const_u64(lo_val)
        } else if let AbsByte::PubExpr {
            node: n_lo,
            byte_idx: 0,
        } = bytes[0]
        {
            if (1..wb).all(|k| {
                bytes[k]
                    == AbsByte::PubExpr {
                        node: n_lo,
                        byte_idx: k as u8,
                    }
            }) {
                n_lo
            } else {
                continue;
            }
        } else {
            continue;
        };
        let tail = &bytes[wb..8];
        if let AbsByte::PubExpr {
            node: hi_rn,
            byte_idx,
        } = tail[0]
        {
            if byte_idx == (wb as u8)
                && (wb..8).all(|k| {
                    bytes[k]
                        == AbsByte::PubExpr {
                            node: hi_rn,
                            byte_idx: k as u8,
                        }
                })
            {
                return Some((wb, lo_rn, hi_rn));
            }
        }
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StridedSliceClass {
    SlotAligned,
    WhollyPublic,
    WhollyOneSecret,
    Mixed,
}

fn strided_region_stride(default_class: RegionDefault) -> Option<u32> {
    match default_class {
        RegionDefault::StridedSecretRanges { stride, .. }
        | RegionDefault::StridedPubPrefix { stride, .. }
            if stride > 0 =>
        {
            Some(stride)
        }
        _ => None,
    }
}

fn classify_strided_slice(
    default_class: RegionDefault,
    field_off: u32,
    len: u64,
) -> Option<StridedSliceClass> {
    match default_class {
        RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            ranges,
        } if stride > 0 => {
            let rem = field_off % stride;
            if rem == 0 {
                Some(StridedSliceClass::SlotAligned)
            } else if len <= (stride as u64) && (rem as u64) + len <= (stride as u64) {
                let lo = rem as u64;
                let hi = lo + len;
                if check_range_disjoint_secret_ranges(num_ranges, ranges, lo, hi) {
                    Some(StridedSliceClass::WhollyPublic)
                } else if check_range_inside_one_secret_range(num_ranges, ranges, lo, hi) {
                    Some(StridedSliceClass::WhollyOneSecret)
                } else {
                    Some(StridedSliceClass::Mixed)
                }
            } else {
                Some(StridedSliceClass::Mixed)
            }
        }
        RegionDefault::StridedPubPrefix {
            stride,
            pub_prefix_len,
        } if stride > 0 => {
            let rem = field_off % stride;
            if rem == 0 {
                Some(StridedSliceClass::SlotAligned)
            } else if len <= (stride as u64) && (rem as u64) + len <= (stride as u64) {
                let lo = rem as u64;
                let hi = lo + len;
                if hi <= (pub_prefix_len as u64) {
                    Some(StridedSliceClass::WhollyPublic)
                } else if rem >= pub_prefix_len {
                    Some(StridedSliceClass::WhollyOneSecret)
                } else {
                    Some(StridedSliceClass::Mixed)
                }
            } else {
                Some(StridedSliceClass::Mixed)
            }
        }
        _ => None,
    }
}

fn caller_strided_sub_is_pub(h_reg: MemRegionSpec, c_off: u32, sub_len: u64) -> bool {
    if !region_uses_overrides_exec(h_reg.kind) {
        return false;
    }
    match h_reg.default_class {
        RegionDefault::StridedSecretRanges {
            stride,
            num_ranges,
            ranges,
        } => {
            stride > 0
                && sub_len <= (stride as u64)
                && ((c_off % stride) as u64) + sub_len <= (stride as u64)
                && check_range_disjoint_secret_ranges(
                    num_ranges,
                    ranges,
                    (c_off % stride) as u64,
                    ((c_off % stride) as u64) + sub_len,
                )
        }
        RegionDefault::StridedPubPrefix {
            stride,
            pub_prefix_len,
        } => stride > 0 && ((c_off % stride) as u64) + sub_len <= (pub_prefix_len as u64),
        _ => false,
    }
}

fn caller_pr_covers_slice(
    caller_dag: &mut SymDag,
    caller_ctx: &mut ProofCtx,
    caller_prs: &[PubMemRange],
    hr: u8,
    off_node: u16,
    len_node: u16,
) -> bool {
    for spr in caller_prs {
        if spr.region_idx != hr {
            continue;
        }
        let saved_n = caller_dag.nodes.len();
        let saved_s = caller_ctx.steps.len();
        if super::secrecy_pub_ranges::prove_subrange_contained(
            caller_dag,
            caller_ctx,
            off_node,
            len_node,
            spr.off_node,
            spr.len_node,
        )
        .is_some()
        {
            return true;
        }
        caller_ctx.rollback_to(caller_dag, saved_s, saved_n);
    }
    false
}

fn caller_pr_starts_at_slice(
    _caller_dag: &SymDag,
    caller_prs: &[PubMemRange],
    hr: u8,
    const_off: Option<u32>,
    dyn_off: Option<u16>,
) -> bool {
    (const_off.is_some() || dyn_off.is_some()) && caller_prs.iter().any(|spr| spr.region_idx == hr)
}

fn collect_pr_len_const_lbs(
    caller_dag: &SymDag,
    caller_ctx: &ProofCtx,
    pr_len_node: u16,
    max_cl_opt: Option<u64>,
) -> Vec<u64> {
    let mut lb_cands: Vec<u64> = Vec::new();
    let len_def = caller_dag.nodes.get(pr_len_node as usize).copied();
    for st in &caller_ctx.steps {
        let lb_base = match st.out {
            Constraint::Ule { a, .. } => caller_dag.const_of(a),
            Constraint::Ult { a, .. } => caller_dag.const_of(a).and_then(|v| v.checked_add(1)),
            _ => None,
        };
        if let Some(c) = lb_base {
            if c > 0 {
                lb_cands.push(c);
            }
            match len_def {
                Some(SymNode::AluVal {
                    bin_op: AluOp::Add,
                    w: Width::W64,
                    a,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                }) => {
                    if let Some(ca) = caller_dag.const_of(a).or_else(|| caller_dag.const_of(b)) {
                        if let Some(sum) = c.checked_add(ca) {
                            lb_cands.push(sum);
                        }
                    }
                }
                Some(SymNode::AluVal {
                    bin_op: AluOp::Sub,
                    w: Width::W64,
                    b,
                    cf_in: AbsFlagPub::Const(false),
                    ..
                }) => {
                    if let Some(k) = caller_dag.const_of(b) {
                        if c > k {
                            lb_cands.push(c - k);
                        }
                    }
                }
                Some(SymNode::AddrVal {
                    base: Some(_),
                    index: None,
                    disp,
                    mask: u64::MAX,
                    ..
                }) => {
                    let k = 0u64.wrapping_sub(disp);
                    if k > 0 && k < (1u64 << 32) && c > k {
                        lb_cands.push(c - k);
                    }
                }
                _ => {}
            }
        }
    }
    if let Some(cl) = max_cl_opt {
        if cl > 0 {
            lb_cands.push(cl);
        }
    }
    for sz in [64u64, 32, 16, 8, 4, 2, 1] {
        lb_cands.push(sz);
    }
    lb_cands.retain(|&c| c > 0 && max_cl_opt.is_none_or(|m| c <= m));
    lb_cands.sort_unstable_by(|a, b| b.cmp(a));
    lb_cands.dedup();
    lb_cands
}

fn select_internal_slice_kind(
    h_kind: RegionKind,
    ref_entry: Option<&RegionRefinement>,
    may_overlap_ro_sibling: bool,
    ro_pub_ok: bool,
) -> RegionKind {
    match h_kind {
        RegionKind::StackFrame | RegionKind::BufferRw => match ref_entry {
            Some(RegionRefinement { written: false, .. }) => {
                if !may_overlap_ro_sibling && ro_pub_ok {
                    RegionKind::StackArgRo
                } else {
                    RegionKind::SecretRo
                }
            }
            _ => RegionKind::BufferRw,
        },
        RegionKind::StackArgRo => {
            if !may_overlap_ro_sibling && ro_pub_ok {
                RegionKind::StackArgRo
            } else {
                RegionKind::SecretRo
            }
        }
        RegionKind::SecretRo => RegionKind::SecretRo,
        RegionKind::PublicRo => RegionKind::PublicRo,
        RegionKind::ImageRdata | RegionKind::StackRetAddr { .. } => unreachable!(),
    }
}

impl<'a> BundleBuilder<'a> {
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    pub(super) fn synthesize_or_bind_callee(
        &mut self,
        caller_name: &str,
        caller_regions: &[MemRegionSpec],
        caller_dag: &mut SymDag,
        caller_ctx: &mut ProofCtx,
        post_push_core: &SymCoreState,
        post_push_ovs: &[TrackedMemByte],
        caller_prs: &[PubMemRange],
        target: u64,
        fallthrough: u64,
        s_hr: u8,
        c_off_ret: u32,
    ) -> Result<
        (
            usize,
            Vec<u16>,
            Vec<u16>,
            Vec<u16>,
            u16,
            [Option<u16>; 128],
            [Option<u16>; 8],
            Vec<Option<u16>>,
            Vec<CalleeRegionBind>,
        ),
        String,
    > {
        let ret_addr_const_node = caller_dag.const_u64(fallthrough);

        // Compositional M2 Boundary Hook: when a declared contract table is active and
        // `CALL target` hits another declared module boundary, discharge all call-site proof
        // obligations against the callee's declared `FnSpec` without re-exploring its body!
        if let Some(contract) = self.m2_contracts.as_ref().and_then(|tbl| {
            if self.active_contract_root_rip == Some(target) || self.call_stack.contains(&target) {
                None
            } else {
                tbl.lookup_by_rip(target).cloned().filter(|c| {
                    !(self.m3.is_some()
                        && c.id == crate::contracts::BoundaryModuleId::TlsTrafficKeysZeroize
                        && raw_word_node_w64(caller_dag, &post_push_core.regs, REG_RCX)
                            .and_then(|rcx_n| {
                                classify_caller_ptr(caller_dag, caller_ctx, caller_regions, rcx_n)
                            })
                            .is_some_and(|(hr, _, _)| {
                                matches!(
                                    caller_regions[hr as usize].default_class,
                                    RegionDefault::StridedSecretRanges { .. }
                                        | RegionDefault::StridedPubPrefix { .. }
                                )
                            }))
                })
            }
        }) {
            return crate::contracts::bind_declared_contract_call(
                self,
                caller_name,
                caller_regions,
                caller_dag,
                caller_ctx,
                post_push_core,
                post_push_ovs,
                caller_prs,
                target,
                fallthrough,
                s_hr,
                c_off_ret,
                ret_addr_const_node,
                &contract,
            );
        }

        let caller_stack_reg = caller_regions[s_hr as usize];
        let caller_stack_len = caller_dag
            .const_of(caller_stack_reg.len_node)
            .ok_or_else(|| format!("{caller_name}: non-constant StackFrame len"))?;

        // Detect `___chkstk_ms` / `___rust_probestack` (reads `rax` = frame size on entry!).
        let is_chkstk = self.is_chkstk_at(target);
        let (live_in_regs, callee_max_arg_win) = if is_chkstk {
            let (mut m, _) = self.scan_callee_arg_usage(target);
            m[REG_RAX as usize] = true;
            (m, 0u64)
        } else {
            self.scan_callee_arg_usage(target)
        };

        // Collect live-in argument registers (`[rcx, rdx, r8, r9]`, or `[rax]` for `___chkstk_ms`)
        // plus 8-byte aligned stack argument slots up to `callee_max_arg_win`.
        let c_off_args = c_off_ret + 8;
        let arg_regs: &[u8] = if is_chkstk {
            &[REG_RAX]
        } else {
            &[REG_RCX, REG_RDX, REG_R8, REG_R9]
        };

        let mut reg_arg_nodes: Vec<(u8, u16)> = Vec::new();
        let mut sub_reg_arg_nodes: Vec<(u8, usize, u16)> = Vec::new();
        for &r in arg_regs {
            if !live_in_regs[r as usize] {
                continue;
            }
            if let Some(n) = raw_word_node_w64(caller_dag, &post_push_core.regs, r) {
                reg_arg_nodes.push((r, n));
            } else {
                let rbase = (r as usize) * 8;
                for wb in [4usize, 2, 1] {
                    if (0..wb).all(|k| {
                        matches!(
                            post_push_core.regs[rbase + k],
                            AbsByte::Const(_) | AbsByte::PubExpr { .. }
                        )
                    }) {
                        let mut padded = [AbsByte::Const(0); 8];
                        padded[..wb].copy_from_slice(&post_push_core.regs[rbase..rbase + wb]);
                        if let Some(pack_n) =
                            raw_word_node_w64_from_word(caller_dag, AbsWord { bytes: padded })
                        {
                            sub_reg_arg_nodes.push((r, wb, pack_n));
                            break;
                        }
                    }
                }
            }
        }

        // Determine `StackArgRo` window `[c_off_args, c_off_args + arg_win_len)` (0 for `chkstk`).
        let mut min_stack_ptr_off = caller_stack_len;
        for &(_r, n) in &reg_arg_nodes {
            if let Some((hr, sub_off_opt, dyn_off_opt)) =
                classify_caller_ptr(caller_dag, caller_ctx, caller_regions, n)
            {
                if hr == s_hr {
                    if let Some(sub_off) = sub_off_opt {
                        if (sub_off as u64) >= (c_off_args as u64) {
                            min_stack_ptr_off = min_stack_ptr_off.min(sub_off as u64);
                        }
                    } else if let Some(dyn_off) = dyn_off_opt {
                        if let Some(lb) = caller_ctx
                            .steps
                            .iter()
                            .filter_map(|st| match st.out {
                                Constraint::Ule { a, b } if b == dyn_off => caller_dag.const_of(a),
                                _ => None,
                            })
                            .filter(|&c| c >= (c_off_args as u64))
                            .max()
                        {
                            min_stack_ptr_off = min_stack_ptr_off.min(lb);
                        }
                    }
                }
            }
        }
        let max_arg_win = if is_chkstk {
            0u64
        } else {
            callee_max_arg_win
                .min(caller_stack_len.saturating_sub(c_off_args as u64))
                .min(min_stack_ptr_off.saturating_sub(c_off_args as u64))
        };

        let mut stack_qword_args: Vec<(u32, u8, u16)> = Vec::new();
        if max_arg_win > 0x20 {
            let mut off = 0x20u32;
            while (off as u64) < max_arg_win {
                let avail = (max_arg_win - (off as u64)).min(8) as usize;
                let mut bytes = [AbsByte::Secret; 8];
                for k in 0..avail {
                    bytes[k] =
                        lookup_override_local(post_push_ovs, s_hr, c_off_args + off + (k as u32))
                            .unwrap_or(AbsByte::Secret);
                }
                let aw = AbsWord { bytes };
                let qword_n = if avail == 8 {
                    raw_word_node_w64_from_word(caller_dag, aw)
                } else {
                    None
                };
                if let Some(n) = qword_n {
                    if let Some((hr, Some(sub_off), _)) =
                        classify_caller_ptr(caller_dag, caller_ctx, caller_regions, n)
                    {
                        if hr == s_hr && (sub_off as u64) >= (c_off_args as u64) {
                            min_stack_ptr_off = min_stack_ptr_off.min(sub_off as u64);
                        }
                    }
                    stack_qword_args.push((off, 8, n));
                } else {
                    for nb in [4u8, 2u8, 1u8] {
                        let nb_usize = nb as usize;
                        if nb_usize > avail {
                            continue;
                        }
                        if bytes[..nb_usize]
                            .iter()
                            .all(|b| matches!(b, AbsByte::Const(_)))
                        {
                            let mut v = 0u64;
                            for (k, b) in bytes[..nb_usize].iter().enumerate() {
                                if let AbsByte::Const(c) = *b {
                                    v |= (c as u64) << (8 * k);
                                }
                            }
                            let cn = caller_dag.const_u64(v);
                            stack_qword_args.push((off, nb, cn));
                            break;
                        }
                        if let AbsByte::PubExpr {
                            node: orig_n,
                            byte_idx: 0,
                        } = bytes[0]
                        {
                            if (0..nb_usize).all(|k| {
                                matches!(
                                    bytes[k],
                                    AbsByte::PubExpr { node, byte_idx }
                                        if node == orig_n && (byte_idx as usize) == k
                                )
                            }) {
                                stack_qword_args.push((off, nb, orig_n));
                                break;
                            }
                        }
                        if bytes[..nb_usize]
                            .iter()
                            .all(|b| matches!(b, AbsByte::Const(_) | AbsByte::PubExpr { .. }))
                        {
                            let mut padded = [AbsByte::Const(0); 8];
                            padded[..nb_usize].copy_from_slice(&bytes[..nb_usize]);
                            if let Some(pack_n) =
                                raw_word_node_w64_from_word(caller_dag, AbsWord { bytes: padded })
                            {
                                stack_qword_args.push((off, nb, pack_n));
                                break;
                            }
                        }
                    }
                }
                off += 8;
            }
        }
        let arg_win_len = max_arg_win.min(min_stack_ptr_off.saturating_sub(c_off_args as u64));
        stack_qword_args.retain(|&(off, nb, _)| (off as u64) + (nb as u64) <= arg_win_len);

        let rdata_base = self.rdata_base;
        let rdata_len = self.rdata.len() as u64;
        let rdata_end = rdata_base.saturating_add(rdata_len);
        let target_static_refs: Option<HashSet<u64>> = self
            .m2
            .as_ref()
            .and_then(|m| m.func_static_refs.get(&target).cloned());
        let mut static_const_regions: Vec<(u8, RegionKind, u64, u64, RegionDefault, bool, bool)> =
            Vec::new();
        for (hr_i, r) in caller_regions.iter().enumerate() {
            if let (Some(cb), Some(cl)) = (
                caller_dag.const_of(r.base_node),
                caller_dag.const_of(r.len_node),
            ) {
                if !matches!(
                    r.kind,
                    RegionKind::StackRetAddr { .. } | RegionKind::StackFrame
                ) {
                    let is_rdata = cb >= rdata_base && cl <= rdata_end.saturating_sub(cb);
                    let is_static_content_ro = self.m2.is_some()
                        && matches!(r.kind, RegionKind::StackArgRo)
                        && cl <= 32
                        && post_push_ovs.iter().any(|ov| ov.region_idx == hr_i as u8);
                    let is_ref_static =
                        target_static_refs.as_ref().is_some_and(|s| s.contains(&cb));
                    let is_fixed_public_ro = self.m2.is_none()
                        && matches!(r.kind, RegionKind::PublicRo)
                        && !r.is_sink
                        && !r.is_dma;
                    if is_rdata || is_static_content_ro || is_ref_static || is_fixed_public_ro {
                        static_const_regions.push((
                            hr_i as u8,
                            r.kind,
                            cb,
                            cl,
                            r.default_class,
                            r.is_sink,
                            r.is_dma,
                        ));
                    }
                }
            }
        }
        if static_const_regions.is_empty() {
            return Err(format!("{caller_name}: caller missing ImageRdata region"));
        }

        // Cap stack buffer extents below caller's saved callee-saved register area if identifiable
        // (any `Param` override at the top of `s_hr`!).
        let mut stack_param_floor = caller_stack_len;
        for ov in post_push_ovs {
            if ov.region_idx == s_hr
                && (ov.off as u64) >= (c_off_args as u64) + arg_win_len
                && matches!(ov.val, AbsByte::Param(_))
            {
                stack_param_floor = stack_param_floor.min(ov.off as u64);
            }
        }
        if let Some(save_floor) = self.current_stack_save_floor {
            if save_floor >= (c_off_args as u64) + arg_win_len {
                stack_param_floor = stack_param_floor.min(save_floor);
            }
        }

        // Collect all pointer arguments into caller regions (`StackFrame` buffers + external buffers)
        // so non-overlapping sub-buffer extents in `StackFrame`/`BufferRw` are computed cleanly!
        let mut all_arg_nodes: Vec<(u16, bool)> =
            reg_arg_nodes.iter().map(|&(_, n)| (n, true)).collect();
        for &(_, nb, n) in &stack_qword_args {
            if nb == 8 {
                all_arg_nodes.push((n, false));
            }
        }

        let mut ptr_infos: Vec<PtrArgInfo> = Vec::new();
        let mut folded_ro_subslices: Vec<(u16, u8, u16)> = Vec::new();
        for &(n, _) in &all_arg_nodes {
            if let Some((hr, Some(0), None)) =
                classify_caller_ptr(caller_dag, caller_ctx, caller_regions, n)
            {
                if matches!(caller_regions[hr as usize].kind, RegionKind::StackArgRo) {
                    let dup = ptr_infos
                        .iter()
                        .any(|p| p.hr == hr && p.const_off == Some(0) && p.dyn_off.is_none());
                    if !dup {
                        ptr_infos.push(PtrArgInfo {
                            hr,
                            const_off: Some(0),
                            dyn_off: None,
                            ptr_caller_node: n,
                        });
                    }
                }
            }
        }
        for &(n, is_reg_arg) in &all_arg_nodes {
            if let Some((hr, const_off, dyn_off)) =
                classify_caller_ptr(caller_dag, caller_ctx, caller_regions, n)
            {
                let dup = ptr_infos
                    .iter()
                    .any(|p| p.hr == hr && p.const_off == const_off && p.dyn_off == dyn_off);
                if dup {
                    continue;
                }
                if const_off.is_none() {
                    if let Some(d_off) = dyn_off {
                        if matches!(caller_regions[hr as usize].kind, RegionKind::StackArgRo)
                            && ptr_infos.iter().any(|p| {
                                p.hr == hr && p.const_off == Some(0) && p.dyn_off.is_none()
                            })
                        {
                            let (s_save, n_save) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                            let ok = caller_ctx
                                .prove_ule(caller_dag, d_off, caller_regions[hr as usize].len_node)
                                .is_some();
                            if ok {
                                if !folded_ro_subslices.iter().any(|&(fn_n, _, _)| fn_n == n) {
                                    folded_ro_subslices.push((n, hr, d_off));
                                }
                                continue;
                            }
                            caller_ctx.rollback_to(caller_dag, s_save, n_save);
                        }
                    }
                }
                let overlaps_dyn_rw = !is_reg_arg
                    && ptr_infos.iter().any(|p| {
                        p.hr == hr
                            && matches!(
                                caller_regions[hr as usize].kind,
                                RegionKind::BufferRw
                                    | RegionKind::StackFrame
                                    | RegionKind::StackArgRo
                            )
                            && (p.const_off.is_none() || const_off.is_none())
                            && !dyn_rw_pair_provably_separated(
                                caller_dag,
                                caller_ctx,
                                caller_regions[hr as usize].len_node,
                                p.const_off,
                                p.dyn_off,
                                const_off,
                                dyn_off,
                            )
                    });
                if !overlaps_dyn_rw {
                    ptr_infos.push(PtrArgInfo {
                        hr,
                        const_off,
                        dyn_off,
                        ptr_caller_node: n,
                    });
                }
            }
        }

        // 1-level scan of 16-byte Win64 by-reference slice headers (`(ptr, len)` at `+0..16`)
        // so indirect `&[u8]` / `&mut [u8]` arguments automatically bind their inner buffer region!
        // Scan `rel = 0` across all direct pointer arguments BEFORE `rel = 8` so genuine slice
        // heads (e.g. `seg.payload.ptr` at `seg + 0`) are bound ahead of any unrelated adjacent
        // stack slot visible at `other_small_local + 8` (e.g. `my_mac: &[u8; 6]` next to `ip`).
        let direct_ptr_len = ptr_infos.len();
        for rel in [0u32, 8u32] {
            for pi in 0..direct_ptr_len {
                let hr = ptr_infos[pi].hr;
                let Some(c_off) = ptr_infos[pi].const_off else {
                    continue;
                };
                if !region_uses_overrides_exec(caller_regions[hr as usize].kind) {
                    continue;
                }
                let Some(hl_const) = caller_dag.const_of(caller_regions[hr as usize].len_node)
                else {
                    continue;
                };
                let mut limit = if hr == s_hr && (c_off as u64) < stack_param_floor {
                    stack_param_floor
                } else {
                    hl_const
                };
                for (pj, other) in ptr_infos.iter().enumerate() {
                    if pj != pi && other.hr == hr {
                        if let Some(o_off) = other.const_off {
                            if o_off > c_off {
                                limit = limit.min(o_off as u64);
                            }
                        } else if let Some(o_dyn) = other.dyn_off {
                            if let Some(o_lb) = proven_dyn_off_const_lb(
                                caller_dag,
                                caller_ctx,
                                o_dyn,
                                c_off as u64,
                                limit,
                            ) {
                                limit = limit.min(o_lb);
                            }
                        }
                    }
                }
                let max_hdr = limit.saturating_sub(c_off as u64).min(16);
                if (rel as u64) + 8 > max_hdr {
                    continue;
                }
                let mut bytes = [AbsByte::Secret; 8];
                for k in 0..8 {
                    bytes[k] = lookup_override_local(post_push_ovs, hr, c_off + rel + (k as u32))
                        .unwrap_or(AbsByte::Secret);
                }
                let aw = AbsWord { bytes };
                if let Some(h_inner) = caller_ctx.prove_word_pub_masked(caller_dag, &aw, Width::W64)
                {
                    if let Some((ihr, iconst, idyn)) =
                        classify_caller_ptr(caller_dag, caller_ctx, caller_regions, h_inner.node)
                    {
                        if ihr == s_hr
                            && iconst
                                .is_none_or(|io| (io as u64) < (c_off_args as u64) + arg_win_len)
                        {
                            continue;
                        }
                        let dup = ptr_infos
                            .iter()
                            .any(|p| p.hr == ihr && p.const_off == iconst && p.dyn_off == idyn);
                        let overlaps_dyn_rw = ptr_infos.iter().any(|p| {
                            p.hr == ihr
                                && matches!(
                                    caller_regions[ihr as usize].kind,
                                    RegionKind::BufferRw
                                        | RegionKind::StackFrame
                                        | RegionKind::StackArgRo
                                )
                                && (p.const_off.is_none() || iconst.is_none())
                                && !dyn_rw_pair_provably_separated(
                                    caller_dag,
                                    caller_ctx,
                                    caller_regions[ihr as usize].len_node,
                                    p.const_off,
                                    p.dyn_off,
                                    iconst,
                                    idyn,
                                )
                        });
                        if !dup && !overlaps_dyn_rw {
                            ptr_infos.push(PtrArgInfo {
                                hr: ihr,
                                const_off: iconst,
                                dyn_off: idyn,
                                ptr_caller_node: h_inner.node,
                            });
                        }
                    }
                }
            }
        }

        // In M2 mode, also pull into `static_const_regions`:
        // - any constant caller region pointed to by `ptr_infos` that carries `RegionValInv`s
        //   (e.g. `nic: &mut VirtioNet`) or small concrete overrides (e.g. `content`),
        // - and transitively any `PtrInRegion` target region of any region in `static_const_regions`.
        // Plain `BufferRw` slices (e.g. `&mut LIVE_NET.tls[i]` passed to `memset`/`memcpy`) stay
        // out of `static_const_regions` so they are bound as clean generic `BufferRw` sub-regions!
        if self.m2.is_some() {
            let mut needed_hrs: Vec<u8> = static_const_regions.iter().map(|x| x.0).collect();
            for p in &ptr_infos {
                let hr = p.hr;
                let r = caller_regions[hr as usize];
                if matches!(
                    r.kind,
                    RegionKind::StackRetAddr { .. } | RegionKind::StackFrame
                ) {
                    continue;
                }
                let pull_static = should_pull_ptr_region_into_static(
                    p.const_off,
                    p.dyn_off,
                    hr,
                    &self.current_region_invs,
                    caller_dag.const_of(r.len_node),
                    post_push_ovs.iter().any(|ov| ov.region_idx == hr),
                );
                if pull_static && !needed_hrs.contains(&hr) {
                    needed_hrs.push(hr);
                }
            }
            // If any `NIC_STRUCT` sub-region (`[nic_lo, nic_hi)`) is passed,
            // include all sibling `NIC_STRUCT` sub-regions so `VirtioNet` methods access both
            // its read-only descriptor fields and mutable ring indices.
            let nic_lo = self
                .m2
                .as_ref()
                .map_or(uws_ct_dag::pe::NIC_STRUCT_BASE, |m| m.nic_base);
            let nic_hi = nic_lo + uws_ct_dag::pe::NIC_STRUCT_LEN;
            if needed_hrs.iter().any(|&hr| {
                caller_dag
                    .const_of(caller_regions[hr as usize].base_node)
                    .is_some_and(|b| b >= nic_lo && b < nic_hi)
            }) {
                for (hi, r) in caller_regions.iter().enumerate() {
                    if caller_dag
                        .const_of(r.base_node)
                        .is_some_and(|b| b >= nic_lo && b < nic_hi)
                        && !needed_hrs.contains(&(hi as u8))
                    {
                        needed_hrs.push(hi as u8);
                    }
                }
            }
            let mut wi = 0;
            while wi < needed_hrs.len() {
                let hr = needed_hrs[wi];
                wi += 1;
                for inv in &self.current_region_invs {
                    if inv.region_idx == hr {
                        if let RegionValInvKind::PtrInRegion { target_region, .. } = inv.kind {
                            if !needed_hrs.contains(&target_region) {
                                needed_hrs.push(target_region);
                            }
                        }
                    }
                }
            }
            for hr in needed_hrs {
                let r = caller_regions[hr as usize];
                if !matches!(
                    r.kind,
                    RegionKind::StackRetAddr { .. } | RegionKind::StackFrame
                ) {
                    if let (Some(cb), Some(cl)) = (
                        caller_dag.const_of(r.base_node),
                        caller_dag.const_of(r.len_node),
                    ) {
                        if !static_const_regions.iter().any(|x| x.0 == hr) {
                            static_const_regions.push((
                                hr,
                                r.kind,
                                cb,
                                cl,
                                r.default_class,
                                r.is_sink,
                                r.is_dma,
                            ));
                        }
                    }
                }
            }
        }

        let mut post_push_ov_map: HashMap<(u8, u32), AbsByte> =
            HashMap::with_capacity(post_push_ovs.len());
        for ov in post_push_ovs {
            post_push_ov_map.insert((ov.region_idx, ov.off), ov.val);
        }
        let base_caller_nodes = caller_dag.nodes.len() as u16;
        let scalar_cache = std::cell::RefCell::new(CalleeScalarCache::default());
        let caller_region_invs_snap = self.current_region_invs.clone();
        let m2_stack_top = self.m2.as_ref().map(|m| m.stack_top);
        let is_probestack = self.sym_name(target).contains("probestack");
        let m2_est_budget: Option<u32> = if m2_stack_top.is_some() {
            if is_chkstk {
                raw_word_node_w64(caller_dag, &post_push_core.regs, REG_RAX)
                    .and_then(|n| caller_dag.eval_ground_u64(n))
                    .and_then(|v| u32::try_from(v.saturating_add(128)).ok())
                    .map(|need| ((need.saturating_add(4095)) / 4096) * 4096)
            } else {
                Some(self.estimate_callee_stack_budget(target))
            }
        } else {
            None
        };
        let caller_dead_after_call: [bool; 16] = if m2_stack_top.is_some() && !is_chkstk {
            self.entry_dead_regs_cfg(fallthrough)
        } else {
            [false; 16]
        };
        let mut avail_vcs_mask: u16 = 0;
        let mut req_vcs_mask: u16 = 0;
        if (matches!(caller_stack_reg.default_class, RegionDefault::PubUnknown)
            || m2_stack_top.is_some()
            || self.m3.is_some())
            && !is_chkstk
        {
            for r in [3u8, 5, 6, 7, 12, 13, 14, 15] {
                if reg_arg_nodes.iter().any(|&(ar, _)| ar == r) || !live_in_regs[r as usize] {
                    continue;
                }
                if raw_word_node_w64(caller_dag, &post_push_core.regs, r).is_some() {
                    avail_vcs_mask |= 1u16 << r;
                    if !caller_dead_after_call[r as usize] || self.m2_contracts.is_some() {
                        req_vcs_mask |= 1u16 << r;
                    }
                }
            }
        }
        let mut compat_vcs_masks: Vec<u16> = self
            .target_vcs_masks
            .get(&target)
            .map(|ms| {
                ms.iter()
                    .rev()
                    .copied()
                    .filter(|&m| (m & req_vcs_mask) == req_vcs_mask && (m & !avail_vcs_mask) == 0)
                    .collect()
            })
            .unwrap_or_default();
        compat_vcs_masks.dedup();
        let caller_union_vcs = self
            .caller_target_req_vcs
            .get(&target)
            .copied()
            .unwrap_or(0)
            & avail_vcs_mask;
        let desired_vcs_mask = req_vcs_mask | caller_union_vcs;
        let default_vcs_mask: u16 = compat_vcs_masks
            .iter()
            .copied()
            .find(|&m| (m & desired_vcs_mask) == desired_vcs_mask)
            .or_else(|| compat_vcs_masks.first().copied())
            .unwrap_or(desired_vcs_mask);
        let is_m3 = self.m3.is_some();
        let target_uses_simd = self.function_uses_simd(target);
        let target_sym = self.sym_name(target);
        let target_is_pub_simd = target_sym.contains("keccak_f1600_x4")
            || (target_sym.contains("keccak_f1600") && caller_name.contains("keccak_f1600_x4"))
            || target_sym.contains("sample_ntt_squeeze_block");

        let env = CalleeSpecEnv {
            caller_name,
            caller_regions,
            post_push_core,
            post_push_ovs,
            caller_prs,
            target,
            s_hr,
            c_off_ret,
            ret_addr_const_node,
            caller_stack_reg,
            is_chkstk,
            c_off_args,
            live_in_regs: &live_in_regs,
            all_arg_nodes: &all_arg_nodes,
            reg_arg_nodes: &reg_arg_nodes,
            sub_reg_arg_nodes: &sub_reg_arg_nodes,
            stack_qword_args: &stack_qword_args,
            arg_win_len,
            static_const_regions: &static_const_regions,
            stack_param_floor,
            ptr_infos: &ptr_infos,
            folded_ro_subslices: &folded_ro_subslices,
            post_push_ov_map: &post_push_ov_map,
            base_caller_nodes,
            scalar_cache: &scalar_cache,
            caller_region_invs_snap: &caller_region_invs_snap,
            m2_stack_top,
            is_probestack,
            m2_est_budget,
            is_m3,
            target_uses_simd,
            target_is_pub_simd,
            target_sym: &target_sym,
        };
        let build_callee_spec = |refinements: Option<&[RegionRefinement]>,
                                 vcs_mask: u16,
                                 generalize_consts: bool,
                                 allow_pub_span_trim: bool,
                                 caller_dag: &mut SymDag,
                                 caller_ctx: &mut ProofCtx|
         -> Result<CalleeSpecOutput, String> {
            let reg_state = spec_regions::build_spec_regions(
                &env,
                refinements,
                vcs_mask,
                generalize_consts,
                allow_pub_span_trim,
                caller_dag,
                caller_ctx,
            )?;
            spec_entry::finish_spec_entry(
                &env,
                reg_state,
                refinements,
                vcs_mask,
                generalize_consts,
                allow_pub_span_trim,
                caller_dag,
                caller_ctx,
            )
        };
        let expected_c_regions_len = 3
            + static_const_regions.len()
            + ptr_infos
                .iter()
                .filter(|info| {
                    let h_reg = caller_regions[info.hr as usize];
                    !matches!(
                        h_reg.kind,
                        RegionKind::ImageRdata | RegionKind::StackRetAddr { .. }
                    ) && !static_const_regions.iter().any(|x| x.0 == info.hr)
                        && (info.const_off.is_some() || info.dyn_off.is_some())
                })
                .count();

        let try_vcs_masks: Vec<u16> = if compat_vcs_masks.is_empty() {
            vec![default_vcs_mask]
        } else {
            compat_vcs_masks.iter().copied().take(4).collect()
        };
        let mut fast_hit: Option<(Vec<u16>, Vec<CalleeRegionBind>, usize)> = None;
        let mut compat_target_cands: Vec<Vec<RegionRefinement>> = Vec::new();
        if let Some(cands) = self.target_refinements.get(&target).cloned() {
            'fast_search: for cand_refs in cands.iter().rev() {
                if cand_refs.len() != expected_c_regions_len {
                    continue;
                }
                let mut added_compat = false;
                let mut ref_variants: Vec<Vec<RegionRefinement>> = vec![cand_refs.clone()];
                if cand_refs
                    .iter()
                    .any(|r| r.needed_pub_offs.is_some() || r.tight_len.is_some())
                {
                    let unpruned_ro: Vec<RegionRefinement> = cand_refs
                        .iter()
                        .map(|r| RegionRefinement {
                            written: r.written,
                            tight_len: None,
                            needed_pub_offs: None,
                        })
                        .collect();
                    ref_variants.push(unpruned_ro);
                }
                for (v_idx, rv) in ref_variants.iter().enumerate() {
                    for &vm in &try_vcs_masks {
                        let (s0, n0) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                        if let Ok((
                            _c_dag2,
                            var_subst2,
                            _c_ret_node2,
                            _c_preconds2,
                            c_regions2,
                            _c_region_invs2,
                            _c_entry_core2,
                            _c_entry_ovs2,
                            region_binds2,
                            c_entry_prs2,
                            cand_sig_key,
                            cand_shape_key,
                        )) = build_callee_spec(Some(rv), vm, false, true, caller_dag, caller_ctx)
                        {
                            if c_regions2.len() == rv.len() {
                                let truncates_caller_pr = self.m3.is_some()
                                    && rv.iter().enumerate().skip(3).any(|(ri, r)| {
                                        let Some(tl) = r.tight_len else {
                                            return false;
                                        };
                                        if !r.written {
                                            return false;
                                        }
                                        let Some(bind) = region_binds2.get(ri) else {
                                            return false;
                                        };
                                        let Some(c_off) = bind.const_sub_off else {
                                            return false;
                                        };
                                        let hr = bind.caller_region_idx;
                                        let co = c_off as u64;
                                        caller_prs.iter().any(|spr| {
                                            spr.region_idx == hr
                                                && caller_dag
                                                    .eval_ground_u64(spr.off_node)
                                                    .zip(caller_dag.eval_ground_u64(spr.len_node))
                                                    .is_some_and(|(po, pl)| {
                                                        po <= co
                                                            && po.saturating_add(pl)
                                                                > co.saturating_add(tl)
                                                    })
                                        })
                                    });
                                if !truncates_caller_pr {
                                    if let Some(cached_idx) = self.lookup_callee_cache_subsumed(
                                        target,
                                        &cand_sig_key,
                                        &cand_shape_key,
                                        &c_regions2,
                                        &var_subst2,
                                        &c_entry_prs2,
                                        caller_dag,
                                        caller_ctx,
                                    ) {
                                        fast_hit = Some((var_subst2, region_binds2, cached_idx));
                                        break 'fast_search;
                                    }
                                    if v_idx == 0 && !added_compat {
                                        compat_target_cands.push(cand_refs.clone());
                                        added_compat = true;
                                    }
                                }
                            }
                        }
                        caller_ctx.rollback_to(caller_dag, s0, n0);
                    }
                }
            }
        }
        if fast_hit.is_none() && compat_vcs_masks.len() > 1 {
            for &vm in try_vcs_masks.iter().skip(1) {
                let (s0, n0) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                if let Ok((
                    _c_dag2,
                    var_subst2,
                    _c_ret_node2,
                    _c_preconds2,
                    c_regions2,
                    _c_region_invs2,
                    _c_entry_core2,
                    _c_entry_ovs2,
                    region_binds2,
                    c_entry_prs2,
                    cand_sig_key,
                    cand_shape_key,
                )) = build_callee_spec(None, vm, false, true, caller_dag, caller_ctx)
                {
                    if let Some(cached_idx) = self.lookup_callee_cache_subsumed(
                        target,
                        &cand_sig_key,
                        &cand_shape_key,
                        &c_regions2,
                        &var_subst2,
                        &c_entry_prs2,
                        caller_dag,
                        caller_ctx,
                    ) {
                        fast_hit = Some((var_subst2, region_binds2, cached_idx));
                        break;
                    }
                }
                caller_ctx.rollback_to(caller_dag, s0, n0);
            }
        }

        let (var_subst, region_binds, post_callee_idx) = if let Some((vs, rb, idx)) = fast_hit {
            (vs, rb, idx)
        } else {
            let (s_pass1, n_pass1) = (caller_ctx.steps.len(), caller_dag.nodes.len());
            let (
                c_dag,
                mut var_subst,
                c_ret_node,
                c_preconds,
                c_regions,
                c_region_invs,
                c_entry_core,
                c_entry_ovs,
                mut region_binds,
                pass1_c_entry_prs,
                pass1_sig_key,
                pass1_shape_key,
            ) = build_callee_spec(None, default_vcs_mask, false, true, caller_dag, caller_ctx)?;

            let caller_pr_spans: Vec<(u8, Option<(u64, u64)>)> = caller_prs
                .iter()
                .map(|pr| {
                    let span = caller_dag
                        .const_of(pr.off_node)
                        .zip(caller_dag.const_of(pr.len_node))
                        .map(|(o, l)| (o, o.saturating_add(l)));
                    (pr.region_idx, span)
                })
                .collect();
            let caller_needs_written_tight_len = |cert: &OwnedFuncCert,
                                                  u_refs: &[RegionRefinement],
                                                  binds: &[CalleeRegionBind]|
             -> bool {
                u_refs.iter().enumerate().skip(3).any(|(r, ur)| {
                    ur.written
                        && ur.tight_len.is_some_and(|tight| {
                            let cur_len_opt =
                                cert.func_nodes.get(cert.regions[r].len_node as usize);
                            let c1_opt = match cur_len_opt {
                                Some(&SymNode::Const(cur_len)) => {
                                    if tight >= cur_len {
                                        return false;
                                    }
                                    Some(cur_len)
                                }
                                _ => None,
                            };
                            binds.get(r).is_some_and(|b| {
                                let hr = b.caller_region_idx;
                                if let Some(c_off) = b.const_sub_off {
                                    let lo = (c_off as u64).saturating_add(tight);
                                    let hi = c1_opt
                                        .map_or(u64::MAX, |c1| (c_off as u64).saturating_add(c1));
                                    caller_region_invs_snap.iter().any(|inv| {
                                        inv.region_idx == hr
                                            && (inv.end_off as u64) > lo
                                            && (inv.start_off as u64) < hi
                                    }) || post_push_ovs.iter().any(|ov| {
                                        ov.region_idx == hr
                                            && (ov.off as u64) >= lo
                                            && (ov.off as u64) < hi
                                    }) || caller_pr_spans.iter().any(|&(pr_hr, span)| {
                                        pr_hr == hr
                                            && span
                                                .is_none_or(|(p_lo, p_hi)| p_hi > lo && p_lo < hi)
                                    })
                                } else {
                                    caller_region_invs_snap
                                        .iter()
                                        .any(|inv| inv.region_idx == hr)
                                        || post_push_ovs.iter().any(|ov| ov.region_idx == hr)
                                        || caller_pr_spans.iter().any(|&(pr_hr, _)| pr_hr == hr)
                                }
                            })
                        })
                })
            };

            let mut target_fast_hit: Option<usize> = self.lookup_callee_cache_subsumed(
                target,
                &pass1_sig_key,
                &pass1_shape_key,
                &c_regions,
                &var_subst,
                &pass1_c_entry_prs,
                caller_dag,
                caller_ctx,
            );
            if target_fast_hit.is_none() {
                if let Some((vs_hit, rb_hit, idx_hit)) = self.try_subsume_cached_callee(
                    target,
                    is_chkstk,
                    s_hr,
                    c_off_ret,
                    max_arg_win,
                    caller_stack_len,
                    ret_addr_const_node,
                    caller_regions,
                    &caller_region_invs_snap,
                    &caller_dead_after_call,
                    post_push_core,
                    post_push_ovs,
                    &post_push_ov_map,
                    &c_dag,
                    &var_subst,
                    &c_regions,
                    &c_region_invs,
                    &region_binds,
                    &pass1_c_entry_prs,
                    caller_dag,
                    caller_ctx,
                ) {
                    var_subst = vs_hit;
                    region_binds = rb_hit;
                    target_fast_hit = Some(idx_hit);
                }
            }
            if target_fast_hit.is_none()
                && !self
                    .callee_cache
                    .contains_key(&(target, pass1_sig_key.clone()))
                && !self
                    .refinement_cache
                    .contains_key(&(target, pass1_sig_key.clone()))
                && !compat_target_cands.is_empty()
            {
                let primary_cand = merge_target_refinements(&compat_target_cands);
                let mut try_cands: Vec<Vec<RegionRefinement>> = Vec::with_capacity(3);
                // When `merge_target_refinements` drops `tight_len` to `None` on a written region
                // only because prior callers had distinct constant write bounds (e.g. `Sha256::update`
                // writing 104 vs 112 bytes), try the max of those bounds first so `caller_needs_written_tight_len`
                // doesn't double-certify every subsequent call!
                let mut max_written_cand = primary_cand.clone();
                let mut upgraded_max_tight = false;
                let n_regs_cand = primary_cand.len();
                for (r_idx, mr) in max_written_cand.iter_mut().enumerate().skip(3) {
                    if mr.written && mr.tight_len.is_none() {
                        if let Some(&Some(max_t)) =
                            self.target_written_tight.get(&(target, n_regs_cand, r_idx))
                        {
                            let truncates_pr = self.m3.is_some()
                                && region_binds
                                    .get(r_idx)
                                    .and_then(|b| {
                                        b.const_sub_off.map(|co| (b.caller_region_idx, co))
                                    })
                                    .is_some_and(|(hr, co)| {
                                        let co_u64 = co as u64;
                                        caller_prs.iter().any(|spr| {
                                            spr.region_idx == hr
                                                && caller_dag
                                                    .eval_ground_u64(spr.off_node)
                                                    .zip(caller_dag.eval_ground_u64(spr.len_node))
                                                    .is_some_and(|(po, pl)| {
                                                        po <= co_u64
                                                            && po.saturating_add(pl)
                                                                > co_u64.saturating_add(max_t)
                                                    })
                                        })
                                    });
                            if !truncates_pr {
                                mr.tight_len = Some(max_t);
                                upgraded_max_tight = true;
                            }
                        }
                    }
                }
                if upgraded_max_tight {
                    try_cands.push(max_written_cand.clone());
                }
                // On M2 2nd+ calls to small/medium helpers (<= 100 blocks) that missed structural
                // subsumption (typically due to concrete constant args like `seq`, `pt_len`,
                // `label_len`, or buffer caps), try certifying ONE generalized `Var`-parameterized
                // certificate per `(target, default_vcs_mask)` so all remaining constant/symbolic
                // call sites hit cache in < 1ms!
                if m2_stack_top.is_some()
                    && !self.generalize_tried.contains(&(target, default_vcs_mask))
                    && max_written_cand.iter().enumerate().skip(3).all(|(ri, mr)| {
                        !mr.written
                            || (mr.needed_pub_offs.as_deref().is_some_and(|o| o.is_empty())
                                && region_binds
                                    .get(ri)
                                    .is_some_and(|b| b.caller_region_idx != s_hr))
                    })
                    && self.callee_by_target.get(&target).is_some_and(|v| {
                        !v.is_empty()
                            && v.iter()
                                .all(|&i| self.postorder_callees[i].base.blocks.len() <= 100)
                    })
                {
                    self.generalize_tried.insert((target, default_vcs_mask));
                    let gen_refs: Vec<RegionRefinement> = max_written_cand
                        .iter()
                        .enumerate()
                        .map(|(ri, mr)| {
                            let is_stack_rw = mr.written
                                && region_binds
                                    .get(ri)
                                    .is_some_and(|b| b.caller_region_idx == s_hr);
                            let tight_len = if ri < 3 || mr.tight_len.is_some_and(|t| t <= 64) {
                                mr.tight_len
                            } else if is_stack_rw {
                                mr.tight_len.or_else(|| {
                                    self.target_refinements.get(&target).and_then(|list| {
                                        list.iter()
                                            .filter(|rs| rs.len() == n_regs_cand)
                                            .filter_map(|rs| rs[ri].tight_len)
                                            .max()
                                    })
                                })
                            } else if mr.written && mr.tight_len.is_some_and(|t| t <= 256) {
                                mr.tight_len
                            } else {
                                None
                            };
                            RegionRefinement {
                                written: mr.written,
                                tight_len,
                                needed_pub_offs: mr.needed_pub_offs.clone(),
                            }
                        })
                        .collect();
                    let (s_g, n_g) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                    if let Ok((
                        c_dag_g,
                        var_subst_g,
                        c_ret_node_g,
                        c_preconds_g,
                        c_regions_g,
                        c_region_invs_g,
                        c_entry_core_g,
                        c_entry_ovs_g,
                        region_binds_g,
                        c_entry_prs_g,
                        gen_sig_key,
                        gen_shape_key,
                    )) = build_callee_spec(
                        Some(&gen_refs),
                        default_vcs_mask,
                        true,
                        true,
                        caller_dag,
                        caller_ctx,
                    ) {
                        let callee_name_g = self.sym_name(target);
                        let gen_res = self.certify_callee_cached_fail(
                            &gen_sig_key,
                            callee_name_g.clone(),
                            target,
                            c_dag_g,
                            c_ret_node_g,
                            c_preconds_g,
                            c_regions_g,
                            c_region_invs_g,
                            c_entry_core_g,
                            c_entry_ovs_g,
                            &c_entry_prs_g,
                        );
                        if let Ok(mut callee_cert) = gen_res {
                            let (hb, urefs) = self.analyze_callee_region_usage(&callee_cert);
                            self.record_written_tight(target, &urefs);
                            if caller_needs_written_tight_len(
                                &callee_cert.base,
                                &urefs,
                                &region_binds_g,
                            ) {
                                caller_ctx.rollback_to(caller_dag, s_g, n_g);
                            } else {
                                let mut upgraded_any = false;
                                for r in 3..callee_cert.base.regions.len() {
                                    if !urefs[r].written
                                        && matches!(
                                            callee_cert.base.regions[r].kind,
                                            RegionKind::BufferRw
                                        )
                                        && !callee_cert.base.regions[r].is_sink
                                        && !callee_cert.base.regions[r].is_dma
                                    {
                                        callee_cert.base.regions[r].kind = RegionKind::StackArgRo;
                                        upgraded_any = true;
                                    }
                                }
                                let final_shape_key = if upgraded_any {
                                    rebuild_shape_key_with_regions(
                                        &gen_shape_key,
                                        &callee_cert.base.regions,
                                    )
                                } else {
                                    Some(gen_shape_key)
                                };
                                let idx = self.postorder_callees.len();
                                self.postorder_callees.push(callee_cert);
                                self.callee_usage_summary.insert(
                                    idx,
                                    (
                                        hb,
                                        urefs.iter().map(|r| r.needed_pub_offs.clone()).collect(),
                                    ),
                                );
                                self.record_callee_cache(target, gen_sig_key, final_shape_key, idx);
                                var_subst = var_subst_g;
                                region_binds = region_binds_g;
                                target_fast_hit = Some(idx);
                            }
                        } else {
                            caller_ctx.rollback_to(caller_dag, s_g, n_g);
                        }
                    } else {
                        caller_ctx.rollback_to(caller_dag, s_g, n_g);
                    }
                }
                if target_fast_hit.is_none() {
                    try_cands.push(primary_cand.clone());
                    if primary_cand.iter().any(|r| r.needed_pub_offs.is_some()) {
                        let unpruned_tight: Vec<RegionRefinement> = primary_cand
                            .iter()
                            .map(|r| RegionRefinement {
                                written: r.written,
                                tight_len: r.tight_len,
                                needed_pub_offs: None,
                            })
                            .collect();
                        try_cands.push(unpruned_tight);
                    }
                    if primary_cand.iter().any(|r| r.tight_len.is_some()) {
                        let loosened: Vec<RegionRefinement> = primary_cand
                            .iter()
                            .map(|r| RegionRefinement {
                                written: r.written,
                                tight_len: None,
                                needed_pub_offs: r.needed_pub_offs.clone(),
                            })
                            .collect();
                        try_cands.push(loosened);
                    }
                    let mut fast_panic_err: Option<String> = None;
                    for cand_refs in try_cands {
                        let (s0, n0) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                        if let Ok((
                            c_dag2,
                            var_subst2,
                            c_ret_node2,
                            c_preconds2,
                            c_regions2,
                            c_region_invs2,
                            c_entry_core2,
                            c_entry_ovs2,
                            region_binds2,
                            c_entry_prs2,
                            cand_sig_key,
                            cand_shape_key,
                        )) = build_callee_spec(
                            Some(&cand_refs),
                            default_vcs_mask,
                            false,
                            true,
                            caller_dag,
                            caller_ctx,
                        ) {
                            if let Some(cached_idx) = self.lookup_callee_cache_subsumed(
                                target,
                                &cand_sig_key,
                                &cand_shape_key,
                                &c_regions2,
                                &var_subst2,
                                &c_entry_prs2,
                                caller_dag,
                                caller_ctx,
                            ) {
                                self.refinement_cache
                                    .insert((target, pass1_sig_key.clone()), cand_refs.clone());
                                var_subst = var_subst2;
                                region_binds = region_binds2;
                                target_fast_hit = Some(cached_idx);
                                break;
                            }
                            if self.expensive_targets.contains(&target) {
                                caller_ctx.rollback_to(caller_dag, s0, n0);
                                continue;
                            }
                            let byte_struct_eq = |b1: AbsByte, b2: AbsByte| -> bool {
                                match (b1, b2) {
                                    (AbsByte::Secret, AbsByte::Secret) => true,
                                    (AbsByte::Const(x), AbsByte::Const(y)) => x == y,
                                    (AbsByte::Param(x), AbsByte::Param(y)) => x == y,
                                    (
                                        AbsByte::PubExpr {
                                            node: n1,
                                            byte_idx: i1,
                                        },
                                        AbsByte::PubExpr {
                                            node: n2,
                                            byte_idx: i2,
                                        },
                                    ) => {
                                        i1 == i2
                                            && sym_nodes_struct_eq(
                                                &c_dag.nodes,
                                                n1,
                                                &c_dag2.nodes,
                                                n2,
                                                4,
                                            )
                                    }
                                    _ => false,
                                }
                            };
                            let precond_struct_eq = |p1: Constraint, p2: Constraint| -> bool {
                                match (p1, p2) {
                                    (
                                        Constraint::Eq { a: a1, b: b1 },
                                        Constraint::Eq { a: a2, b: b2 },
                                    )
                                    | (
                                        Constraint::Ult { a: a1, b: b1 },
                                        Constraint::Ult { a: a2, b: b2 },
                                    )
                                    | (
                                        Constraint::NoOverflowAdd { a: a1, b: b1 },
                                        Constraint::NoOverflowAdd { a: a2, b: b2 },
                                    ) => {
                                        std::mem::discriminant(&p1) == std::mem::discriminant(&p2)
                                            && sym_nodes_struct_eq(
                                                &c_dag.nodes,
                                                a1,
                                                &c_dag2.nodes,
                                                a2,
                                                4,
                                            )
                                            && sym_nodes_struct_eq(
                                                &c_dag.nodes,
                                                b1,
                                                &c_dag2.nodes,
                                                b2,
                                                4,
                                            )
                                    }
                                    (
                                        Constraint::Ule { a: a1, b: b1 },
                                        Constraint::Ule { a: a2, b: b2 },
                                    ) => {
                                        (sym_nodes_struct_eq(
                                            &c_dag.nodes,
                                            a1,
                                            &c_dag2.nodes,
                                            a2,
                                            4,
                                        ) && (sym_nodes_struct_eq(
                                            &c_dag.nodes,
                                            b1,
                                            &c_dag2.nodes,
                                            b2,
                                            4,
                                        ) || c_dag
                                            .const_of(b1)
                                            .zip(c_dag2.const_of(b2))
                                            .is_some_and(|(c1, c2)| c2 <= c1)))
                                            || (sym_nodes_struct_eq(
                                                &c_dag.nodes,
                                                b1,
                                                &c_dag2.nodes,
                                                b2,
                                                4,
                                            ) && c_dag
                                                .const_of(a1)
                                                .zip(c_dag2.const_of(a2))
                                                .is_some_and(|(c1, c2)| c2 >= c1))
                                    }
                                    _ => p1 == p2,
                                }
                            };
                            let same_rlen = c_regions2.len() == c_regions.len();
                            let same_invs = c_region_invs2 == c_region_invs;
                            let same_defs =
                                c_regions2.iter().zip(c_regions.iter()).all(|(r2, r1)| {
                                    r2.default_class == r1.default_class
                                        && (sym_nodes_struct_eq(
                                            &c_dag2.nodes,
                                            r2.len_node,
                                            &c_dag.nodes,
                                            r1.len_node,
                                            4,
                                        ) || c_dag2.const_of(r2.len_node).is_some())
                                });
                            let same_ovs = c_entry_ovs.iter().all(|ov| {
                                let len2_ok = c_regions2
                                    .get(ov.region_idx as usize)
                                    .and_then(|r| c_dag2.const_of(r.len_node))
                                    .is_none_or(|l2| (ov.off as u64) < l2);
                                !len2_ok
                                    || c_entry_ovs2.iter().any(|ov2| {
                                        ov2.region_idx == ov.region_idx
                                            && ov2.off == ov.off
                                            && byte_struct_eq(ov.val, ov2.val)
                                    })
                            });
                            let same_pre = c_preconds.iter().all(|&pc| {
                                matches!(
                                    pc,
                                    Constraint::Disjoint { .. } | Constraint::RegionValid { .. }
                                ) || matches!(
                                    pc,
                                    Constraint::NoOverflowAdd { a, b }
                                        if c_regions
                                            .iter()
                                            .any(|r| r.base_node == a && r.len_node == b)
                                ) || c_preconds2.iter().any(|&p2| precond_struct_eq(pc, p2))
                            });
                            let same_reachable_facts =
                                same_rlen && same_invs && same_defs && same_ovs && same_pre;
                            let callee_name = self.sym_name(target);
                            let try_t0 = std::time::Instant::now();
                            let try_steps0 = self.step_count;
                            match self.certify_callee_cached_fail(
                                &cand_sig_key,
                                callee_name.clone(),
                                target,
                                c_dag2,
                                c_ret_node2,
                                c_preconds2,
                                c_regions2,
                                c_region_invs2,
                                c_entry_core2,
                                c_entry_ovs2,
                                &c_entry_prs2,
                            ) {
                                Ok(mut callee_cert) => {
                                    let (hb, urefs) =
                                        self.analyze_callee_region_usage(&callee_cert);
                                    self.record_written_tight(target, &urefs);
                                    let tighter_writable = caller_needs_written_tight_len(
                                        &callee_cert.base,
                                        &urefs,
                                        &region_binds2,
                                    );
                                    let mut used_tight = false;
                                    if tighter_writable {
                                        let (s1, n1) =
                                            (caller_ctx.steps.len(), caller_dag.nodes.len());
                                        if let Ok((
                                            c_dag3,
                                            var_subst3,
                                            c_ret_node3,
                                            c_preconds3,
                                            c_regions3,
                                            c_region_invs3,
                                            c_entry_core3,
                                            c_entry_ovs3,
                                            region_binds3,
                                            c_entry_prs3,
                                            tight_sig_key,
                                            tight_shape_key,
                                        )) = build_callee_spec(
                                            Some(&urefs),
                                            default_vcs_mask,
                                            false,
                                            true,
                                            caller_dag,
                                            caller_ctx,
                                        ) {
                                            if let Some(cached_idx) = self
                                                .lookup_callee_cache_subsumed(
                                                    target,
                                                    &tight_sig_key,
                                                    &tight_shape_key,
                                                    &c_regions3,
                                                    &var_subst3,
                                                    &c_entry_prs3,
                                                    caller_dag,
                                                    caller_ctx,
                                                )
                                            {
                                                self.refinement_cache.insert(
                                                    (target, pass1_sig_key.clone()),
                                                    urefs.clone(),
                                                );
                                                var_subst = var_subst3;
                                                region_binds = region_binds3;
                                                target_fast_hit = Some(cached_idx);
                                                used_tight = true;
                                            } else {
                                                let callee_name3 = self.sym_name(target);
                                                if let Ok(tight_cert) = self
                                                    .certify_callee_cached_fail(
                                                        &tight_sig_key,
                                                        callee_name3,
                                                        target,
                                                        c_dag3,
                                                        c_ret_node3,
                                                        c_preconds3,
                                                        c_regions3,
                                                        c_region_invs3,
                                                        c_entry_core3,
                                                        c_entry_ovs3,
                                                        &c_entry_prs3,
                                                    )
                                                {
                                                    let (hb3, urefs3) = self
                                                        .analyze_callee_region_usage(&tight_cert);
                                                    let idx = self.postorder_callees.len();
                                                    self.postorder_callees.push(tight_cert);
                                                    self.callee_usage_summary.insert(
                                                        idx,
                                                        (
                                                            hb3,
                                                            urefs3
                                                                .iter()
                                                                .map(|r| r.needed_pub_offs.clone())
                                                                .collect(),
                                                        ),
                                                    );
                                                    self.record_callee_cache(
                                                        target,
                                                        tight_sig_key,
                                                        Some(tight_shape_key),
                                                        idx,
                                                    );
                                                    self.refinement_cache.insert(
                                                        (target, pass1_sig_key.clone()),
                                                        urefs.clone(),
                                                    );
                                                    let tight_blocks = self.postorder_callees[idx]
                                                        .base
                                                        .blocks
                                                        .len();
                                                    self.record_target_refinement(
                                                        target,
                                                        tight_blocks,
                                                        &urefs,
                                                    );
                                                    var_subst = var_subst3;
                                                    region_binds = region_binds3;
                                                    target_fast_hit = Some(idx);
                                                    used_tight = true;
                                                } else {
                                                    caller_ctx.rollback_to(caller_dag, s1, n1);
                                                }
                                            }
                                        } else {
                                            caller_ctx.rollback_to(caller_dag, s1, n1);
                                        }
                                    }
                                    if !used_tight {
                                        let mut upgraded_any = false;
                                        for r in 3..callee_cert.base.regions.len() {
                                            if !urefs[r].written
                                                && matches!(
                                                    callee_cert.base.regions[r].kind,
                                                    RegionKind::BufferRw
                                                )
                                                && !callee_cert.base.regions[r].is_sink
                                                && !callee_cert.base.regions[r].is_dma
                                            {
                                                callee_cert.base.regions[r].kind =
                                                    RegionKind::StackArgRo;
                                                upgraded_any = true;
                                            }
                                        }
                                        let final_shape_key = if upgraded_any {
                                            rebuild_shape_key_with_regions(
                                                &cand_shape_key,
                                                &callee_cert.base.regions,
                                            )
                                        } else {
                                            Some(cand_shape_key)
                                        };
                                        let idx = self.postorder_callees.len();
                                        self.postorder_callees.push(callee_cert);
                                        self.callee_usage_summary.insert(
                                            idx,
                                            (
                                                hb,
                                                urefs
                                                    .iter()
                                                    .map(|r| r.needed_pub_offs.clone())
                                                    .collect(),
                                            ),
                                        );
                                        self.record_callee_cache(
                                            target,
                                            cand_sig_key,
                                            final_shape_key,
                                            idx,
                                        );
                                        self.refinement_cache.insert(
                                            (target, pass1_sig_key.clone()),
                                            cand_refs.clone(),
                                        );
                                        let cand_blocks =
                                            self.postorder_callees[idx].base.blocks.len();
                                        self.record_target_refinement(
                                            target,
                                            cand_blocks,
                                            &cand_refs,
                                        );
                                        var_subst = var_subst2;
                                        region_binds = region_binds2;
                                        target_fast_hit = Some(idx);
                                    }
                                    break;
                                }
                                Err(e) => {
                                    let try_ms = try_t0.elapsed().as_millis();
                                    if self.trace_hot && try_ms >= 1000 {
                                        let head: String = e.chars().take(220).collect();
                                        eprintln!(
                                            "  [HOT TRY-CAND FAIL] {} @ 0x{:x} ({} ms): {}",
                                            callee_name, target, try_ms, head
                                        );
                                    }
                                    caller_ctx.rollback_to(caller_dag, s0, n0);
                                    if e.contains("TIMEOUT") {
                                        break;
                                    }
                                    if same_reachable_facts && e.contains("reachable panic") {
                                        fast_panic_err = Some(e);
                                        break;
                                    }
                                    // Avoid spending excessive work retrying further refined
                                    // candidates when an expensive candidate already failed; fall
                                    // straight through to the unrefined probe (which skips Pass 2
                                    // for large callees).
                                    let try_steps = self.step_count.saturating_sub(try_steps0);
                                    if try_steps >= EXPENSIVE_CALLEE_STEPS {
                                        break;
                                    }
                                }
                            }
                        } else {
                            caller_ctx.rollback_to(caller_dag, s0, n0);
                        }
                    }
                    if let Some(err) = fast_panic_err {
                        if !err.contains("TIMEOUT") && !err.contains("recursive call") {
                            self.callee_fail_cache
                                .insert((target, pass1_sig_key.clone()), err.clone());
                        }
                        return Err(err);
                    }
                }
            }

            let post_callee_idx = if let Some(cached_idx) = target_fast_hit {
                cached_idx
            } else if let Some(&cached_idx) =
                self.callee_cache.get(&(target, pass1_sig_key.clone()))
            {
                cached_idx
            } else if let Some(refs) = self
                .refinement_cache
                .get(&(target, pass1_sig_key.clone()))
                .cloned()
            {
                let (s_ref, n_ref) = (caller_ctx.steps.len(), caller_dag.nodes.len());
                let (
                    c_dag2,
                    var_subst2,
                    c_ret_node2,
                    c_preconds2,
                    c_regions2,
                    c_region_invs2,
                    c_entry_core2,
                    c_entry_ovs2,
                    region_binds2,
                    c_entry_prs2,
                    pass2_sig_key,
                    pass2_shape_key,
                ) = build_callee_spec(
                    Some(&refs),
                    default_vcs_mask,
                    false,
                    true,
                    caller_dag,
                    caller_ctx,
                )?;
                var_subst = var_subst2;
                region_binds = region_binds2;
                if let Some(cached_idx) = self.lookup_callee_cache_subsumed(
                    target,
                    &pass2_sig_key,
                    &pass2_shape_key,
                    &c_regions2,
                    &var_subst,
                    &c_entry_prs2,
                    caller_dag,
                    caller_ctx,
                ) {
                    cached_idx
                } else {
                    let callee_name = self.sym_name(target);
                    let cert_res = self.certify_callee_cached_fail(
                        &pass2_sig_key,
                        callee_name.clone(),
                        target,
                        c_dag2,
                        c_ret_node2,
                        c_preconds2,
                        c_regions2,
                        c_region_invs2,
                        c_entry_core2,
                        c_entry_ovs2,
                        &c_entry_prs2,
                    );
                    let (callee_cert, final_sig_key, final_shape_key) = match cert_res {
                        Ok(c) => (c, pass2_sig_key, pass2_shape_key),
                        Err(err)
                            if err.contains("Mov load OOB/secret addr")
                                || err.contains("Rep src OOB")
                                || err.contains("Movzx load OOB/secret addr")
                                || err.contains("AluBin dst mem OOB/secret") =>
                        {
                            caller_ctx.rollback_to(caller_dag, s_ref, n_ref);
                            let (
                                c_dag2_nt,
                                var_subst2_nt,
                                c_ret_node2_nt,
                                c_preconds2_nt,
                                c_regions2_nt,
                                c_region_invs2_nt,
                                c_entry_core2_nt,
                                c_entry_ovs2_nt,
                                region_binds2_nt,
                                c_entry_prs2_nt,
                                pass2_sig_key_nt,
                                pass2_shape_key_nt,
                            ) = build_callee_spec(
                                Some(&refs),
                                default_vcs_mask,
                                false,
                                false,
                                caller_dag,
                                caller_ctx,
                            )?;
                            var_subst = var_subst2_nt;
                            region_binds = region_binds2_nt;
                            let c = self.certify_callee_cached_fail(
                                &pass2_sig_key_nt,
                                callee_name,
                                target,
                                c_dag2_nt,
                                c_ret_node2_nt,
                                c_preconds2_nt,
                                c_regions2_nt,
                                c_region_invs2_nt,
                                c_entry_core2_nt,
                                c_entry_ovs2_nt,
                                &c_entry_prs2_nt,
                            )?;
                            (c, pass2_sig_key_nt, pass2_shape_key_nt)
                        }
                        Err(err) => return Err(err),
                    };
                    let (hb, urefs) = self.analyze_callee_region_usage(&callee_cert);
                    let idx = self.postorder_callees.len();
                    self.postorder_callees.push(callee_cert);
                    self.callee_usage_summary.insert(
                        idx,
                        (
                            hb,
                            urefs.iter().map(|r| r.needed_pub_offs.clone()).collect(),
                        ),
                    );
                    self.record_callee_cache(target, final_sig_key, Some(final_shape_key), idx);
                    idx
                }
            } else {
                let callee_name = self.sym_name(target);
                self.record_goal_and_check_budget(
                    caller_name,
                    target,
                    0,
                    format!("certify callee {callee_name} @ 0x{target:x}"),
                )?;
                let probe_t0 = std::time::Instant::now();
                let probe_steps0 = self.step_count;
                let probe_res = self.certify_callee_cached_fail(
                    &pass1_sig_key,
                    callee_name.clone(),
                    target,
                    c_dag.clone(),
                    c_ret_node,
                    c_preconds,
                    c_regions.clone(),
                    c_region_invs.clone(),
                    c_entry_core,
                    c_entry_ovs,
                    &pass1_c_entry_prs,
                );
                let mut pass1_no_trim = false;
                let (mut probe_cert, probe_sig_key, probe_shape_key) = match probe_res {
                    Ok(cert) => (cert, pass1_sig_key.clone(), pass1_shape_key.clone()),
                    Err(err)
                        if err.contains("Mov load OOB/secret addr")
                            || err.contains("Rep src OOB")
                            || err.contains("Movzx load OOB/secret addr")
                            || err.contains("AluBin dst mem OOB/secret") =>
                    {
                        caller_ctx.rollback_to(caller_dag, s_pass1, n_pass1);
                        let (
                            c_dag_nt,
                            var_subst_nt,
                            c_ret_node_nt,
                            c_preconds_nt,
                            c_regions_nt,
                            c_region_invs_nt,
                            c_entry_core_nt,
                            c_entry_ovs_nt,
                            region_binds_nt,
                            pass1_c_entry_prs_nt,
                            pass1_sig_key_nt,
                            pass1_shape_key_nt,
                        ) = build_callee_spec(
                            None,
                            default_vcs_mask,
                            false,
                            false,
                            caller_dag,
                            caller_ctx,
                        )?;
                        var_subst = var_subst_nt;
                        region_binds = region_binds_nt;
                        pass1_no_trim = true;
                        let cert_nt = self.certify_callee_cached_fail(
                            &pass1_sig_key_nt,
                            callee_name.clone(),
                            target,
                            c_dag_nt,
                            c_ret_node_nt,
                            c_preconds_nt,
                            c_regions_nt,
                            c_region_invs_nt,
                            c_entry_core_nt,
                            c_entry_ovs_nt,
                            &pass1_c_entry_prs_nt,
                        )?;
                        (cert_nt, pass1_sig_key_nt, pass1_shape_key_nt)
                    }
                    Err(err)
                        if err.contains("secret")
                            || err.contains("Secret")
                            || err.contains("Rep write_mem_abs_exec failed") =>
                    {
                        let mut pub_refs: Vec<RegionRefinement> =
                            Vec::with_capacity(c_regions.len());
                        let mut any_pub = false;
                        for (cr_idx, bind) in region_binds.iter().enumerate() {
                            let c_reg = c_regions[cr_idx];
                            let h_reg = caller_regions[bind.caller_region_idx as usize];
                            if matches!(c_reg.kind, RegionKind::BufferRw | RegionKind::StackArgRo)
                                && region_uses_overrides_exec(h_reg.kind)
                                && !c_reg.is_sink
                                && !matches!(c_reg.default_class, RegionDefault::PubUnknown)
                            {
                                let cl_const_opt = c_dag.const_of(c_reg.len_node);
                                let mut pr_has_sym = false;
                                if self.m3.is_some() && !h_reg.is_dma && !caller_prs.is_empty() {
                                    if let Some(c_off) = bind.const_sub_off {
                                        for spr in caller_prs {
                                            if spr.region_idx != bind.caller_region_idx {
                                                continue;
                                            }
                                            if caller_dag.eval_ground_u64(spr.len_node).is_none()
                                                && caller_dag
                                                    .eval_ground_u64(spr.off_node)
                                                    .is_some_and(|p_off| p_off <= c_off as u64)
                                            {
                                                pr_has_sym = true;
                                            }
                                        }
                                    }
                                }
                                let best_const: Option<u64> = if let Some(c_off) =
                                    bind.const_sub_off
                                {
                                    let host_rem = caller_dag
                                        .const_of(h_reg.len_node)
                                        .map_or(u64::MAX, |hl| hl.saturating_sub(c_off as u64));
                                    let max_len = cl_const_opt.unwrap_or(4096).min(host_rem);
                                    let allow_b4_merge = self.m3.is_some()
                                        && !h_reg.is_dma
                                        && !post_push_ovs.iter().any(|ov| {
                                            ov.region_idx == bind.caller_region_idx
                                                && matches!(ov.val, AbsByte::Param(_))
                                        });
                                    let active_prs = if self.m3.is_some() && !h_reg.is_dma {
                                        caller_prs
                                    } else {
                                        &[]
                                    };
                                    let (span, used_pr) = contiguous_secrecy_pub_span_from_off(
                                        caller_dag,
                                        active_prs,
                                        bind.caller_region_idx,
                                        c_off,
                                        max_len,
                                        allow_b4_merge,
                                        |off| {
                                            matches!(
                                                lookup_override_local(
                                                    post_push_ovs,
                                                    bind.caller_region_idx,
                                                    off
                                                ),
                                                Some(AbsByte::Const(_) | AbsByte::PubExpr { .. })
                                            )
                                        },
                                    );
                                    let min_span = if used_pr { 1 } else { 4 };
                                    (span >= min_span).then_some(span)
                                } else {
                                    None
                                };
                                let chosen_tight =
                                    if best_const.is_some_and(|g| cl_const_opt == Some(g)) {
                                        Some(best_const)
                                    } else if pr_has_sym {
                                        Some(None)
                                    } else {
                                        best_const.map(Some)
                                    };
                                if let Some(tight_len) = chosen_tight {
                                    any_pub = true;
                                    pub_refs.push(RegionRefinement {
                                        written: false,
                                        tight_len,
                                        needed_pub_offs: None,
                                    });
                                    continue;
                                }
                            }
                            pub_refs.push(RegionRefinement {
                                written: true,
                                tight_len: None,
                                needed_pub_offs: None,
                            });
                        }
                        if !any_pub {
                            return Err(err);
                        }
                        let (
                            c_dag_r,
                            var_subst_r,
                            c_ret_node_r,
                            c_preconds_r,
                            c_regions_r,
                            c_region_invs_r,
                            c_entry_core_r,
                            c_entry_ovs_r,
                            region_binds_r,
                            c_entry_prs_r,
                            ref_sig_key,
                            ref_shape_key,
                        ) = build_callee_spec(
                            Some(&pub_refs),
                            default_vcs_mask,
                            false,
                            true,
                            caller_dag,
                            caller_ctx,
                        )?;
                        let (
                            cert_r,
                            final_var_subst,
                            final_binds,
                            final_sig_key,
                            final_shape_key,
                            final_pub_refs,
                        ) = {
                            let mut attempt = 0usize;
                            let mut cur_spec = Some((
                                c_dag_r,
                                var_subst_r,
                                c_ret_node_r,
                                c_preconds_r,
                                c_regions_r,
                                c_region_invs_r,
                                c_entry_core_r,
                                c_entry_ovs_r,
                                region_binds_r,
                                c_entry_prs_r,
                                ref_sig_key,
                                ref_shape_key,
                            ));
                            loop {
                                let (
                                    c_dag_a,
                                    var_subst_a,
                                    c_ret_node_a,
                                    c_preconds_a,
                                    c_regions_a,
                                    c_region_invs_a,
                                    c_entry_core_a,
                                    c_entry_ovs_a,
                                    region_binds_a,
                                    c_entry_prs_a,
                                    ref_sig_key_a,
                                    ref_shape_key_a,
                                ) = cur_spec
                                    .take()
                                    .expect("pub_refs retry spec must be populated");
                                let reg_is_ro: Vec<bool> = c_regions_a
                                    .iter()
                                    .map(|r| matches!(r.kind, RegionKind::StackArgRo))
                                    .collect();
                                let reg_base_strs: Vec<String> = c_regions_a
                                    .iter()
                                    .map(|r| format!("{:?}", c_dag_a.nodes[r.base_node as usize]))
                                    .collect();
                                let reg_base_nodes: Vec<u16> =
                                    c_regions_a.iter().map(|r| r.base_node).collect();
                                match self.certify_callee_cached_fail(
                                    &ref_sig_key_a,
                                    callee_name.clone(),
                                    target,
                                    c_dag_a,
                                    c_ret_node_a,
                                    c_preconds_a,
                                    c_regions_a,
                                    c_region_invs_a,
                                    c_entry_core_a,
                                    c_entry_ovs_a,
                                    &c_entry_prs_a,
                                ) {
                                    Ok(c) => {
                                        break (
                                            c,
                                            var_subst_a,
                                            region_binds_a,
                                            ref_sig_key_a,
                                            ref_shape_key_a,
                                            pub_refs,
                                        );
                                    }
                                    Err(err_r)
                                        if attempt < 8
                                            && (err_r.contains("Mov store OOB/secret addr")
                                                || err_r.contains("Mov load OOB/secret addr")
                                                || err_r.contains("Rep dst OOB")
                                                || err_r.contains("symbolic Rep dst OOB")) =>
                                    {
                                        attempt += 1;
                                        let mut flipped_back = false;
                                        if err_r.contains("Mov store OOB/secret addr")
                                            || err_r.contains("Mov load OOB/secret addr")
                                        {
                                            let op_prefix =
                                                err_r.split("regions=[").next().unwrap_or("");
                                            for (r_idx, re) in pub_refs.iter_mut().enumerate() {
                                                if !re.written
                                                    && reg_is_ro
                                                        .get(r_idx)
                                                        .copied()
                                                        .unwrap_or(false)
                                                    && reg_base_strs
                                                        .get(r_idx)
                                                        .is_some_and(|s| op_prefix.contains(s))
                                                {
                                                    *re = RegionRefinement {
                                                        written: true,
                                                        tight_len: None,
                                                        needed_pub_offs: None,
                                                    };
                                                    flipped_back = true;
                                                }
                                            }
                                        }
                                        if !flipped_back && err_r.contains("symbolic Rep dst OOB") {
                                            for (r_idx, re) in pub_refs.iter_mut().enumerate() {
                                                if !re.written
                                                    && reg_is_ro
                                                        .get(r_idx)
                                                        .copied()
                                                        .unwrap_or(false)
                                                    && reg_base_nodes.get(r_idx).is_some_and(|bn| {
                                                        err_r.contains(&format!("(rdi={bn},"))
                                                    })
                                                {
                                                    *re = RegionRefinement {
                                                        written: true,
                                                        tight_len: None,
                                                        needed_pub_offs: None,
                                                    };
                                                    flipped_back = true;
                                                }
                                            }
                                        }
                                        if !flipped_back {
                                            for (r_idx, re) in pub_refs.iter_mut().enumerate() {
                                                if !re.written
                                                    && err_r
                                                        .contains(&format!("r{r_idx}(StackArgRo"))
                                                {
                                                    *re = RegionRefinement {
                                                        written: true,
                                                        tight_len: None,
                                                        needed_pub_offs: None,
                                                    };
                                                    flipped_back = true;
                                                }
                                            }
                                        }
                                        if !flipped_back || !pub_refs.iter().any(|re| !re.written) {
                                            return Err(format!("{err} [pub_refs retry: {err_r}]"));
                                        }
                                        cur_spec = Some(build_callee_spec(
                                            Some(&pub_refs),
                                            default_vcs_mask,
                                            false,
                                            true,
                                            caller_dag,
                                            caller_ctx,
                                        )?);
                                    }
                                    Err(err_r) => {
                                        return Err(format!("{err} [pub_refs retry: {err_r}]"));
                                    }
                                }
                            }
                        };
                        var_subst = final_var_subst;
                        region_binds = final_binds;
                        self.refinement_cache
                            .insert((target, pass1_sig_key.clone()), final_pub_refs);
                        (cert_r, final_sig_key, final_shape_key)
                    }
                    Err(err) => return Err(err),
                };
                let (probe_hb, mut refs) = self.analyze_callee_region_usage(&probe_cert);
                self.record_written_tight(target, &refs);
                for (r, entry) in refs.iter_mut().enumerate() {
                    if entry.tight_len.is_none()
                        && matches!(
                            probe_cert.base.regions[r].default_class,
                            RegionDefault::PubUnknown
                        )
                    {
                        if let Some(&SymNode::Const(c)) = probe_cert
                            .base
                            .func_nodes
                            .get(probe_cert.base.regions[r].len_node as usize)
                        {
                            entry.tight_len = Some(c);
                        }
                    }
                }
                let probe_blocks = probe_cert.base.blocks.len();
                let probe_ms = probe_t0.elapsed().as_millis();
                let probe_steps = self.step_count.saturating_sub(probe_steps0);
                if probe_steps >= EXPENSIVE_CALLEE_STEPS {
                    self.expensive_targets.insert(target);
                }
                let (
                    c_dag2,
                    var_subst2,
                    c_ret_node2,
                    c_preconds2,
                    c_regions2,
                    c_region_invs2,
                    c_entry_core2,
                    c_entry_ovs2,
                    region_binds2,
                    c_entry_prs2,
                    pass2_sig_key,
                    pass2_shape_key,
                ) = build_callee_spec(
                    Some(&refs),
                    default_vcs_mask,
                    false,
                    !pass1_no_trim,
                    caller_dag,
                    caller_ctx,
                )?;
                if pass2_sig_key == probe_sig_key {
                    let idx = self.postorder_callees.len();
                    self.postorder_callees.push(probe_cert);
                    self.callee_usage_summary.insert(
                        idx,
                        (
                            probe_hb,
                            refs.iter().map(|r| r.needed_pub_offs.clone()).collect(),
                        ),
                    );
                    self.record_callee_cache(target, probe_sig_key, Some(probe_shape_key), idx);
                    self.record_target_refinement(target, probe_blocks, &refs);
                    idx
                } else if let Some(cached_idx) = self.lookup_callee_cache_subsumed(
                    target,
                    &pass2_sig_key,
                    &pass2_shape_key,
                    &c_regions2,
                    &var_subst2,
                    &c_entry_prs2,
                    caller_dag,
                    caller_ctx,
                ) {
                    self.refinement_cache
                        .insert((target, pass1_sig_key), refs.clone());
                    let cached_blocks = self.postorder_callees[cached_idx].base.blocks.len();
                    self.record_target_refinement(target, cached_blocks, &refs);
                    var_subst = var_subst2;
                    region_binds = region_binds2;
                    cached_idx
                } else {
                    let needs_written_tight_len =
                        caller_needs_written_tight_len(&probe_cert.base, &refs, &region_binds);
                    let ovs_shrunk = c_entry_ovs2.len() < probe_cert.base.entry_overrides.len();
                    let n_probe_regs = probe_cert.base.regions.len().min(region_binds.len());
                    let probe_has_may_overlap_ro = (3..n_probe_regs).any(|r1| {
                        !refs[r1].written
                            && ((r1 + 1)..n_probe_regs).any(|r2| {
                                !refs[r2].written
                                    && region_binds[r1].caller_region_idx
                                        == region_binds[r2].caller_region_idx
                                    && (region_binds[r1].sub_off_node.is_some()
                                        || region_binds[r2].sub_off_node.is_some())
                                    && !dyn_rw_pair_provably_separated(
                                        caller_dag,
                                        caller_ctx,
                                        caller_regions[region_binds[r1].caller_region_idx as usize]
                                            .len_node,
                                        region_binds[r1].const_sub_off,
                                        region_binds[r1].sub_off_node,
                                        region_binds[r2].const_sub_off,
                                        region_binds[r2].sub_off_node,
                                    )
                            })
                    });
                    let m3_pub_upgraded = self.m3.is_some()
                        && (c_regions2.iter().zip(probe_cert.base.regions.iter()).any(
                            |(r2, r1)| {
                                matches!(r2.default_class, RegionDefault::PubUnknown)
                                    && !matches!(r1.default_class, RegionDefault::PubUnknown)
                            },
                        ) || c_entry_prs2.len() > pass1_c_entry_prs.len());
                    if !needs_written_tight_len
                        && !probe_has_may_overlap_ro
                        && !m3_pub_upgraded
                        && (!ovs_shrunk || probe_steps >= EXPENSIVE_CALLEE_STEPS)
                    {
                        let mut upgraded_ro = 0usize;
                        for r in 3..probe_cert.base.regions.len() {
                            if !refs[r].written
                                && matches!(probe_cert.base.regions[r].kind, RegionKind::BufferRw)
                                && !probe_cert.base.regions[r].is_sink
                                && !probe_cert.base.regions[r].is_dma
                            {
                                probe_cert.base.regions[r].kind = RegionKind::StackArgRo;
                                upgraded_ro += 1;
                            }
                        }
                        if self.trace_hot && probe_ms >= 200 {
                            eprintln!(
                                "  [HOT PASS2-SKIP] {} @ 0x{:x} probe={}ms ovs={}->{} upgraded_ro={}",
                                callee_name,
                                target,
                                probe_ms,
                                probe_cert.base.entry_overrides.len(),
                                c_entry_ovs2.len(),
                                upgraded_ro
                            );
                        }
                        let final_probe_shape = if upgraded_ro > 0 {
                            rebuild_shape_key_with_regions(
                                &probe_shape_key,
                                &probe_cert.base.regions,
                            )
                        } else {
                            Some(probe_shape_key)
                        };
                        let idx = self.postorder_callees.len();
                        self.postorder_callees.push(probe_cert);
                        self.callee_usage_summary.insert(
                            idx,
                            (
                                probe_hb,
                                refs.iter().map(|r| r.needed_pub_offs.clone()).collect(),
                            ),
                        );
                        self.record_callee_cache(target, probe_sig_key, final_probe_shape, idx);
                        let target_refs: Vec<RegionRefinement> = if ovs_shrunk {
                            refs.iter()
                                .map(|r| RegionRefinement {
                                    written: r.written,
                                    tight_len: r.tight_len,
                                    needed_pub_offs: None,
                                })
                                .collect()
                        } else {
                            refs
                        };
                        self.record_target_refinement(target, probe_blocks, &target_refs);
                        idx
                    } else {
                        if self.trace_hot && probe_ms >= 200 {
                            let ro_changed_regions: Vec<(usize, bool)> = probe_cert
                                .base
                                .regions
                                .iter()
                                .zip(c_regions2.iter())
                                .enumerate()
                                .filter_map(|(r_idx, (r1, r2))| {
                                    if matches!(r1.kind, RegionKind::BufferRw)
                                        && !matches!(r2.kind, RegionKind::BufferRw)
                                    {
                                        let has_caller_state =
                                            region_binds2.get(r_idx).is_some_and(|b| {
                                                let hr = b.caller_region_idx;
                                                caller_region_invs_snap
                                                    .iter()
                                                    .any(|inv| inv.region_idx == hr)
                                                    || post_push_ovs
                                                        .iter()
                                                        .any(|ov| ov.region_idx == hr)
                                            });
                                        Some((r_idx, has_caller_state))
                                    } else {
                                        None
                                    }
                                })
                                .collect();
                            eprintln!(
                                "  [HOT PASS2] {} @ 0x{:x} probe={}ms -> re-certifying: ro_changed={:?} ovs_probe={} ovs_pass2={}",
                                callee_name,
                                target,
                                probe_ms,
                                ro_changed_regions,
                                probe_cert.base.entry_overrides.len(),
                                c_entry_ovs2.len()
                            );
                        }
                        match self.certify_callee_cached_fail(
                            &pass2_sig_key,
                            callee_name.clone(),
                            target,
                            c_dag2,
                            c_ret_node2,
                            c_preconds2,
                            c_regions2,
                            c_region_invs2,
                            c_entry_core2,
                            c_entry_ovs2,
                            &c_entry_prs2,
                        ) {
                            Ok(callee_cert) => {
                                self.refinement_cache
                                    .insert((target, pass1_sig_key), refs.clone());
                                let cert_blocks = callee_cert.base.blocks.len();
                                self.record_target_refinement(target, cert_blocks, &refs);
                                var_subst = var_subst2;
                                region_binds = region_binds2;
                                let idx = self.postorder_callees.len();
                                self.postorder_callees.push(callee_cert);
                                self.callee_usage_summary.insert(
                                    idx,
                                    (
                                        probe_hb,
                                        refs.iter().map(|r| r.needed_pub_offs.clone()).collect(),
                                    ),
                                );
                                self.record_callee_cache(
                                    target,
                                    pass2_sig_key,
                                    Some(pass2_shape_key),
                                    idx,
                                );
                                idx
                            }
                            Err(ref e_p2) if refs.iter().any(|r| r.needed_pub_offs.is_some()) => {
                                if self.trace_hot && probe_ms >= 200 {
                                    let tl: Vec<_> = refs
                                        .iter()
                                        .enumerate()
                                        .skip(3)
                                        .map(|(i, r)| (i, r.written, r.tight_len))
                                        .collect();
                                    let head_len = if std::env::var("M2_TRACE_PASS2_FULL").is_ok() {
                                        e_p2.len().min(400000)
                                    } else {
                                        180
                                    };
                                    let head: String = e_p2.chars().take(head_len).collect();
                                    let needed: Vec<_> = refs
                                        .iter()
                                        .enumerate()
                                        .map(|(i, r)| {
                                            (i, r.needed_pub_offs.as_ref().map(|o| o.len()))
                                        })
                                        .collect();
                                    eprintln!(
                                        "  [HOT PASS2 FAIL] {callee_name} @ 0x{target:x} tight={tl:?} needed={needed:?} err={head}"
                                    );
                                }
                                // Pass 2b: keep override pruning but disable `symbolize_const_len` (which can drop
                                // a constant caller-slice length the callee's loop bound depends on, e.g.
                                // `ClientTcpAssembler::ingest` copying `payload` into a 1500-byte OOO slot).
                                // A non-empty `needed_pub_offs = [u32::MAX]` matches no real offset (same pruning
                                // as `[]`) but fails the `is_empty()` symbolize gate.
                                let mut sym_changed = false;
                                let refs_2b: Vec<RegionRefinement> = refs
                                    .iter()
                                    .map(|r| {
                                        let mut r2 = r.clone();
                                        if r2.tight_len.is_none()
                                            && r2
                                                .needed_pub_offs
                                                .as_deref()
                                                .is_some_and(|o| o.is_empty())
                                        {
                                            r2.needed_pub_offs = Some(vec![u32::MAX]);
                                            sym_changed = true;
                                        }
                                        r2
                                    })
                                    .collect();
                                let mut pass2b_idx: Option<usize> = None;
                                if sym_changed {
                                    let (
                                        c_dag4,
                                        var_subst4,
                                        c_ret_node4,
                                        c_preconds4,
                                        c_regions4,
                                        c_region_invs4,
                                        c_entry_core4,
                                        c_entry_ovs4,
                                        region_binds4,
                                        c_entry_prs4,
                                        pass4_sig_key,
                                        pass4_shape_key,
                                    ) = build_callee_spec(
                                        Some(&refs_2b),
                                        default_vcs_mask,
                                        false,
                                        !pass1_no_trim,
                                        caller_dag,
                                        caller_ctx,
                                    )?;
                                    if pass4_sig_key != probe_sig_key
                                        && pass4_sig_key != pass2_sig_key
                                    {
                                        if let Some(cached_idx) = self.lookup_callee_cache_subsumed(
                                            target,
                                            &pass4_sig_key,
                                            &pass4_shape_key,
                                            &c_regions4,
                                            &var_subst4,
                                            &c_entry_prs4,
                                            caller_dag,
                                            caller_ctx,
                                        ) {
                                            self.refinement_cache.insert(
                                                (target, pass1_sig_key.clone()),
                                                refs_2b.clone(),
                                            );
                                            let cached_blocks = self.postorder_callees[cached_idx]
                                                .base
                                                .blocks
                                                .len();
                                            self.record_target_refinement(
                                                target,
                                                cached_blocks,
                                                &refs_2b,
                                            );
                                            var_subst = var_subst4;
                                            region_binds = region_binds4;
                                            pass2b_idx = Some(cached_idx);
                                        } else if let Ok(callee_cert) = self
                                            .certify_callee_cached_fail(
                                                &pass4_sig_key,
                                                callee_name.clone(),
                                                target,
                                                c_dag4,
                                                c_ret_node4,
                                                c_preconds4,
                                                c_regions4,
                                                c_region_invs4,
                                                c_entry_core4,
                                                c_entry_ovs4,
                                                &c_entry_prs4,
                                            )
                                        {
                                            if self.trace_hot {
                                                eprintln!(
                                                    "  [HOT PASS2B OK] {callee_name} @ 0x{target:x}"
                                                );
                                            }
                                            self.refinement_cache.insert(
                                                (target, pass1_sig_key.clone()),
                                                refs_2b.clone(),
                                            );
                                            let cert_blocks = callee_cert.base.blocks.len();
                                            self.record_target_refinement(
                                                target,
                                                cert_blocks,
                                                &refs_2b,
                                            );
                                            var_subst = var_subst4;
                                            region_binds = region_binds4;
                                            let idx = self.postorder_callees.len();
                                            self.postorder_callees.push(callee_cert);
                                            self.callee_usage_summary.insert(
                                                idx,
                                                (
                                                    probe_hb,
                                                    refs_2b
                                                        .iter()
                                                        .map(|r| r.needed_pub_offs.clone())
                                                        .collect(),
                                                ),
                                            );
                                            self.record_callee_cache(
                                                target,
                                                pass4_sig_key,
                                                Some(pass4_shape_key),
                                                idx,
                                            );
                                            pass2b_idx = Some(idx);
                                        }
                                    }
                                }
                                if let Some(idx4) = pass2b_idx {
                                    idx4
                                } else {
                                    // Override-pruning was too aggressive for this callee; retry keeping all overrides.
                                    let mut fallback_refs = refs;
                                    for r in &mut fallback_refs {
                                        r.needed_pub_offs = None;
                                    }
                                    let (
                                        c_dag3,
                                        var_subst3,
                                        c_ret_node3,
                                        c_preconds3,
                                        c_regions3,
                                        c_region_invs3,
                                        c_entry_core3,
                                        c_entry_ovs3,
                                        region_binds3,
                                        c_entry_prs3,
                                        pass3_sig_key,
                                        pass3_shape_key,
                                    ) = build_callee_spec(
                                        Some(&fallback_refs),
                                        default_vcs_mask,
                                        false,
                                        !pass1_no_trim,
                                        caller_dag,
                                        caller_ctx,
                                    )?;
                                    if pass3_sig_key == probe_sig_key {
                                        let idx = self.postorder_callees.len();
                                        self.postorder_callees.push(probe_cert);
                                        self.callee_usage_summary.insert(
                                            idx,
                                            (
                                                probe_hb,
                                                fallback_refs
                                                    .iter()
                                                    .map(|r| r.needed_pub_offs.clone())
                                                    .collect(),
                                            ),
                                        );
                                        self.record_callee_cache(
                                            target,
                                            probe_sig_key,
                                            Some(probe_shape_key),
                                            idx,
                                        );
                                        self.record_target_refinement(
                                            target,
                                            probe_blocks,
                                            &fallback_refs,
                                        );
                                        idx
                                    } else if let Some(cached_idx) = self
                                        .lookup_callee_cache_subsumed(
                                            target,
                                            &pass3_sig_key,
                                            &pass3_shape_key,
                                            &c_regions3,
                                            &var_subst3,
                                            &c_entry_prs3,
                                            caller_dag,
                                            caller_ctx,
                                        )
                                    {
                                        self.refinement_cache
                                            .insert((target, pass1_sig_key), fallback_refs.clone());
                                        let cached_blocks =
                                            self.postorder_callees[cached_idx].base.blocks.len();
                                        self.record_target_refinement(
                                            target,
                                            cached_blocks,
                                            &fallback_refs,
                                        );
                                        var_subst = var_subst3;
                                        region_binds = region_binds3;
                                        cached_idx
                                    } else {
                                        match self.certify_callee_cached_fail(
                                            &pass3_sig_key,
                                            callee_name,
                                            target,
                                            c_dag3,
                                            c_ret_node3,
                                            c_preconds3,
                                            c_regions3,
                                            c_region_invs3,
                                            c_entry_core3,
                                            c_entry_ovs3,
                                            &c_entry_prs3,
                                        ) {
                                            Ok(callee_cert) => {
                                                self.refinement_cache.insert(
                                                    (target, pass1_sig_key),
                                                    fallback_refs.clone(),
                                                );
                                                let cert_blocks = callee_cert.base.blocks.len();
                                                self.record_target_refinement(
                                                    target,
                                                    cert_blocks,
                                                    &fallback_refs,
                                                );
                                                var_subst = var_subst3;
                                                region_binds = region_binds3;
                                                let idx = self.postorder_callees.len();
                                                self.postorder_callees.push(callee_cert);
                                                self.callee_usage_summary.insert(
                                                    idx,
                                                    (
                                                        probe_hb,
                                                        fallback_refs
                                                            .iter()
                                                            .map(|r| r.needed_pub_offs.clone())
                                                            .collect(),
                                                    ),
                                                );
                                                self.record_callee_cache(
                                                    target,
                                                    pass3_sig_key,
                                                    Some(pass3_shape_key),
                                                    idx,
                                                );
                                                idx
                                            }
                                            Err(_) => {
                                                let mut upgraded_ro = 0usize;
                                                for r in 3..probe_cert.base.regions.len() {
                                                    if !fallback_refs[r].written
                                                        && matches!(
                                                            probe_cert.base.regions[r].kind,
                                                            RegionKind::BufferRw
                                                        )
                                                        && !probe_cert.base.regions[r].is_sink
                                                        && !probe_cert.base.regions[r].is_dma
                                                    {
                                                        probe_cert.base.regions[r].kind =
                                                            RegionKind::StackArgRo;
                                                        upgraded_ro += 1;
                                                    }
                                                }
                                                let final_probe_shape = if upgraded_ro > 0 {
                                                    rebuild_shape_key_with_regions(
                                                        &probe_shape_key,
                                                        &probe_cert.base.regions,
                                                    )
                                                } else {
                                                    Some(probe_shape_key)
                                                };
                                                let idx = self.postorder_callees.len();
                                                self.postorder_callees.push(probe_cert);
                                                self.callee_usage_summary.insert(
                                                    idx,
                                                    (
                                                        probe_hb,
                                                        fallback_refs
                                                            .iter()
                                                            .map(|r| r.needed_pub_offs.clone())
                                                            .collect(),
                                                    ),
                                                );
                                                self.record_callee_cache(
                                                    target,
                                                    probe_sig_key,
                                                    final_probe_shape,
                                                    idx,
                                                );
                                                idx
                                            }
                                        }
                                    }
                                }
                            }
                            Err(_) => {
                                let mut upgraded_ro = 0usize;
                                for r in 3..probe_cert.base.regions.len() {
                                    if !refs[r].written
                                        && matches!(
                                            probe_cert.base.regions[r].kind,
                                            RegionKind::BufferRw
                                        )
                                        && !probe_cert.base.regions[r].is_sink
                                        && !probe_cert.base.regions[r].is_dma
                                    {
                                        probe_cert.base.regions[r].kind = RegionKind::StackArgRo;
                                        upgraded_ro += 1;
                                    }
                                }
                                let final_probe_shape = if upgraded_ro > 0 {
                                    rebuild_shape_key_with_regions(
                                        &probe_shape_key,
                                        &probe_cert.base.regions,
                                    )
                                } else {
                                    Some(probe_shape_key)
                                };
                                let idx = self.postorder_callees.len();
                                self.postorder_callees.push(probe_cert);
                                self.callee_usage_summary.insert(
                                    idx,
                                    (
                                        probe_hb,
                                        refs.iter().map(|r| r.needed_pub_offs.clone()).collect(),
                                    ),
                                );
                                self.record_callee_cache(
                                    target,
                                    probe_sig_key,
                                    final_probe_shape,
                                    idx,
                                );
                                idx
                            }
                        }
                    }
                }
            };
            (var_subst, region_binds, post_callee_idx)
        };

        // Embed `callee.func_nodes[0..entry_func_node_len]` into `caller_dag` and prove all `CallCert` obligations!
        let callee_func_nodes = self.postorder_callees[post_callee_idx]
            .base
            .func_nodes
            .clone();
        let callee_efn = self.postorder_callees[post_callee_idx]
            .base
            .entry_func_node_len as usize;
        let callee_num_vars = self.postorder_callees[post_callee_idx].base.num_func_vars;
        let callee_preconditions = self.postorder_callees[post_callee_idx]
            .base
            .preconditions
            .clone();
        let callee_entry_core = self.postorder_callees[post_callee_idx].base.entry_core;
        let callee_entry_ovs = self.postorder_callees[post_callee_idx]
            .base
            .entry_overrides
            .clone();

        let callee_node_map =
            embed_nodes_into_dag(&callee_func_nodes, callee_efn, &var_subst, caller_dag)?;
        if !check_node_embedding(
            &callee_func_nodes,
            callee_efn,
            callee_num_vars,
            &caller_dag.nodes,
            caller_dag.num_vars,
            &var_subst,
            &callee_node_map,
        ) {
            return Err(format!(
                "{caller_name}: callee check_node_embedding failed for 0x{target:x}"
            ));
        }

        let mut callee_precond_proofs_opt: Vec<Option<u16>> =
            vec![None; callee_preconditions.len()];
        // Prove simple non-`Ult`/non-`Sub` bounds first, then `Ult` (deferring failures), then
        // `Sub`-involving `Ule` gap constraints (normalizing `Sub` terms just like `build_callee_spec`
        // did), then retry any deferred `Ult`s that depended on `Sub`-`Ule` lower bounds.
        for pass in 0..4 {
            for (pi, pc) in callee_preconditions.iter().enumerate() {
                if callee_precond_proofs_opt[pi].is_some() {
                    continue;
                }
                let mc = map_constraint_exec(*pc, &callee_node_map);
                let is_sub_node = |nodes: &[SymNode], n: u16| {
                    matches!(
                        nodes.get(n as usize),
                        Some(SymNode::AluVal {
                            bin_op: AluOp::Sub,
                            ..
                        })
                    )
                };
                let cls = match (*pc, mc) {
                    (Constraint::Ult { .. }, _) => 1u8,
                    (Constraint::Ule { a, b }, Constraint::Ule { a: ma, b: mb })
                        if is_sub_node(&callee_func_nodes, a)
                            || is_sub_node(&callee_func_nodes, b)
                            || is_sub_node(&caller_dag.nodes, ma)
                            || is_sub_node(&caller_dag.nodes, mb) =>
                    {
                        2u8
                    }
                    _ => 0u8,
                };
                if (pass < 3 && cls != pass) || (pass == 3 && cls != 1) {
                    continue;
                }
                let step_opt = prove_constraint_in_ctx(caller_dag, caller_ctx, mc).or_else(|| {
                    if let Constraint::Ule { a, b } = mc {
                        caller_ctx.prove_ule_depth(caller_dag, a, b, 4).or_else(|| {
                            if let Some(SymNode::AluVal {
                                bin_op: AluOp::Sub,
                                w: Width::W64,
                                a: sub_b,
                                b: sub_c,
                                cf_in: AbsFlagPub::Const(false),
                            }) = caller_dag.nodes.get(b as usize).copied()
                            {
                                let (nb, eq_opt) = caller_ctx.normalize_node(caller_dag, b);
                                caller_ctx
                                    .prove_ule_depth(caller_dag, a, b, 4)
                                    .or_else(|| {
                                        let eq_b_nb = eq_opt?;
                                        if nb == b {
                                            return None;
                                        }
                                        let u_nb =
                                            caller_ctx.prove_ule_depth(caller_dag, a, nb, 4)?;
                                        let _ = eq_b_nb;
                                        let eq_nb_b = caller_ctx.prove_eq(caller_dag, nb, b)?;
                                        caller_ctx.try_emit(
                                            caller_dag,
                                            Constraint::Ule { a, b },
                                            ProofRule::SubstConstraint {
                                                c_idx: u_nb,
                                                eq_idx: eq_nb_b,
                                            },
                                        )
                                    })
                                    .or_else(|| {
                                        // Cold fallback for `Ule(a, Sub(sub_b, sub_c))`:
                                        // prove `Add(a, sub_c) <= sub_b` at depth 3 (including
                                        // constant bridge at `ma + mc`) without slowing hot
                                        // `order_ule.rs` search.
                                        let sum_ac =
                                            caller_dag.alu_val(Width::W64, AluOp::Add, a, sub_c);
                                        let u_sum = caller_ctx
                                            .prove_ule_depth(caller_dag, sum_ac, sub_b, 3)
                                            .or_else(|| {
                                                let ma =
                                                    caller_ctx.tight_const_max_of(caller_dag, a)?;
                                                let mc = caller_ctx
                                                    .tight_const_max_of(caller_dag, sub_c)?;
                                                let m_sum = ma.checked_add(mc)?;
                                                let c_m = caller_dag.const_u64(m_sum);
                                                let u_mb = caller_ctx
                                                    .prove_ule_depth(caller_dag, c_m, sub_b, 3)?;
                                                let u_am = caller_ctx
                                                    .prove_ule_depth(caller_dag, sum_ac, c_m, 3)?;
                                                caller_ctx.try_emit(
                                                    caller_dag,
                                                    Constraint::Ule {
                                                        a: sum_ac,
                                                        b: sub_b,
                                                    },
                                                    ProofRule::OrderBasic {
                                                        p1: Some(u_am),
                                                        p2: Some(u_mb),
                                                    },
                                                )
                                            })?;
                                        let no_ovf = caller_ctx
                                            .prove_no_overflow_add_depth(caller_dag, a, sub_c, 2)?;
                                        caller_ctx.try_emit(
                                            caller_dag,
                                            Constraint::Ule { a, b },
                                            ProofRule::AddSubOrder {
                                                p1: no_ovf,
                                                p2: Some(u_sum),
                                                p3: None,
                                            },
                                        )
                                    })
                            } else {
                                None
                            }
                        })
                    } else if let Constraint::Ult { a, b } = mc {
                        if let Some(ma) = caller_ctx.tight_const_max_of(caller_dag, a) {
                            let ma_n = caller_dag.const_u64(ma);
                            let _ = caller_ctx.prove_ule(caller_dag, a, ma_n);
                            if let Some(ma1) = ma.checked_add(1) {
                                let ma1_n = caller_dag.const_u64(ma1);
                                let _ = caller_ctx.prove_ule_depth(caller_dag, ma1_n, b, 2);
                            }
                        }
                        let c1 = caller_dag.const_u64(1);
                        let _ = caller_ctx.prove_ule_depth(caller_dag, c1, b, 2);
                        if is_sub_node(&caller_dag.nodes, b) {
                            let _ = caller_ctx.normalize_node(caller_dag, b);
                        }
                        caller_ctx.prove_ult(caller_dag, a, b)
                    } else {
                        None
                    }
                });
                if pass == 1 && step_opt.is_none() {
                    continue;
                }
                let step = step_opt.ok_or_else(|| {
                        let extra = match mc {
                            Constraint::RegionValid { base, len } => format!(
                                " base_node={:?}, len_node={:?}",
                                caller_dag.nodes.get(base as usize),
                                caller_dag.nodes.get(len as usize),
                            ),
                            Constraint::Disjoint { b1, l1, b2, l2 } => {
                                let l2_sub = match caller_dag.nodes.get(l2 as usize).copied() {
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Sub,
                                        a: sa,
                                        b: sb,
                                        ..
                                    }) => format!(
                                        " l2_sub=({:?}, {:?}, max={:?})",
                                        caller_dag.nodes.get(sa as usize),
                                        caller_dag.nodes.get(sb as usize),
                                        caller_ctx.tight_const_max_of(caller_dag, sb),
                                    ),
                                    _ => String::new(),
                                };
                                format!(
                                    " r1=({:?}, {:?}), r2=({:?}, {:?}){}",
                                    caller_dag.nodes.get(b1 as usize),
                                    caller_dag.nodes.get(l1 as usize),
                                    caller_dag.nodes.get(b2 as usize),
                                    caller_dag.nodes.get(l2 as usize),
                                    l2_sub,
                                )
                            }
                            Constraint::Ule { a, b } | Constraint::Ult { a, b } => {
                                let b_sub = match caller_dag.nodes.get(b as usize).copied() {
                                    Some(SymNode::AluVal {
                                        bin_op: AluOp::Sub,
                                        a: sa,
                                        b: sb,
                                        ..
                                    }) => format!(
                                        " b_sub=({sa}:{:?}[max={:?}], {sb}:{:?}[max={:?}])",
                                        caller_dag.nodes.get(sa as usize),
                                        caller_ctx.tight_const_max_of(caller_dag, sa),
                                        caller_dag.nodes.get(sb as usize),
                                        caller_ctx.tight_const_max_of(caller_dag, sb),
                                    ),
                                    _ => String::new(),
                                };
                                format!(
                                    " a={:?}, b={:?}{b_sub} (steps={})",
                                    caller_dag.nodes.get(a as usize),
                                    caller_dag.nodes.get(b as usize),
                                    caller_ctx.steps.len(),
                                )
                            }
                            _ => String::new(),
                        };
                        format!(
                            "{caller_name}: failed to prove callee precondition {pc:?} (mapped {mc:?}{extra}) at call to 0x{target:x}"
                        )
                    })?;
                callee_precond_proofs_opt[pi] = Some(step);
            }
        }
        let callee_precond_proofs: Vec<u16> = callee_precond_proofs_opt
            .into_iter()
            .map(|o| o.expect("all preconditions proven"))
            .collect();

        let mut entry_reg_eq_steps = [None; 128];
        for ri in 0..128 {
            let cb = callee_entry_core.regs[ri];
            if matches!(cb, AbsByte::Param(slot) if slot as usize == ri) {
                entry_reg_eq_steps[ri] = None;
            } else {
                entry_reg_eq_steps[ri] = prove_abs_byte_embed_subsumes(
                    caller_dag,
                    caller_ctx,
                    cb,
                    &callee_node_map,
                    post_push_core.regs[ri],
                )
                .map_err(|_| {
                    format!(
                        "{caller_name}: callee entry reg byte {ri} mismatch at call to 0x{target:x}"
                    )
                })?;
            }
        }
        let entry_flag_eq_steps = [
            prove_abs_flag_embed_subsumes(
                caller_dag,
                caller_ctx,
                callee_entry_core.flags.cf,
                &callee_node_map,
                post_push_core.flags.cf,
            )
            .map_err(|_| format!("{caller_name}: callee cf mismatch"))?,
            prove_abs_flag_embed_subsumes(
                caller_dag,
                caller_ctx,
                callee_entry_core.flags.pf,
                &callee_node_map,
                post_push_core.flags.pf,
            )
            .map_err(|_| format!("{caller_name}: callee pf mismatch"))?,
            prove_abs_flag_embed_subsumes(
                caller_dag,
                caller_ctx,
                callee_entry_core.flags.af,
                &callee_node_map,
                post_push_core.flags.af,
            )
            .map_err(|_| format!("{caller_name}: callee af mismatch"))?,
            prove_abs_flag_embed_subsumes(
                caller_dag,
                caller_ctx,
                callee_entry_core.flags.zf,
                &callee_node_map,
                post_push_core.flags.zf,
            )
            .map_err(|_| format!("{caller_name}: callee zf mismatch"))?,
            prove_abs_flag_embed_subsumes(
                caller_dag,
                caller_ctx,
                callee_entry_core.flags.sf,
                &callee_node_map,
                post_push_core.flags.sf,
            )
            .map_err(|_| format!("{caller_name}: callee sf mismatch"))?,
            prove_abs_flag_embed_subsumes(
                caller_dag,
                caller_ctx,
                callee_entry_core.flags.of,
                &callee_node_map,
                post_push_core.flags.of,
            )
            .map_err(|_| format!("{caller_name}: callee of mismatch"))?,
            prove_abs_flag_embed_subsumes(
                caller_dag,
                caller_ctx,
                callee_entry_core.flags.df,
                &callee_node_map,
                post_push_core.flags.df,
            )
            .map_err(|_| format!("{caller_name}: callee df mismatch"))?,
            prove_abs_flag_embed_subsumes(
                caller_dag,
                caller_ctx,
                callee_entry_core.flags.if_flag,
                &callee_node_map,
                post_push_core.flags.if_flag,
            )
            .map_err(|_| format!("{caller_name}: callee if_flag mismatch"))?,
        ];

        let mut entry_ov_eq_steps = Vec::with_capacity(callee_entry_ovs.len());
        for cov in &callee_entry_ovs {
            let bind = region_binds[cov.region_idx as usize];
            let c_off = bind.const_sub_off.unwrap();
            let caller_b = lookup_override_abs_exec(
                post_push_ovs,
                post_push_ovs.len(),
                bind.caller_region_idx,
                c_off + cov.off,
            );
            let eq_s = prove_abs_byte_embed_subsumes(
                caller_dag,
                caller_ctx,
                cov.val,
                &callee_node_map,
                caller_b,
            )
            .map_err(|_| {
                let mapped_dst = match cov.val {
                    AbsByte::PubExpr { node, byte_idx } => {
                        let mdn = callee_node_map[node as usize];
                        format!(
                            "PubExpr(node={node}->mdn={mdn}:{:?}, bi={byte_idx})",
                            caller_dag.nodes.get(mdn as usize)
                        )
                    }
                    other => format!("{other:?}"),
                };
                let src_desc = match caller_b {
                    AbsByte::PubExpr { node, byte_idx } => format!(
                        "PubExpr(node={node}:{:?}, bi={byte_idx})",
                        caller_dag.nodes.get(node as usize)
                    ),
                    other => format!("{other:?}"),
                };
                format!(
                    "{caller_name}: callee entry override mismatch (cr={} off={} -> hr={} c_off={} dst={mapped_dst} src={src_desc})",
                    cov.region_idx, cov.off, bind.caller_region_idx, c_off
                )
            })?;
            entry_ov_eq_steps.push(eq_s);
        }

        Ok((
            post_callee_idx,
            var_subst,
            callee_node_map,
            callee_precond_proofs,
            ret_addr_const_node,
            entry_reg_eq_steps,
            entry_flag_eq_steps,
            entry_ov_eq_steps,
            region_binds,
        ))
    }
}

/// Computes the maximal contiguous public byte span starting at `(hr_idx, c_off)` (clamped to
/// `max_len`), returning `(best_span, used_pr)` where `used_pr` is true iff any `PubMemRange`
/// contributed to the span.
pub fn contiguous_secrecy_pub_span_from_off(
    caller_dag: &SymDag,
    caller_prs: &[PubMemRange],
    hr_idx: u8,
    c_off: u32,
    max_len: u64,
    allow_b4_merge: bool,
    is_pub_ov: impl Fn(u32) -> bool,
) -> (u64, bool) {
    let start = c_off as u64;
    let mut single_pr_best = 0u64;
    for spr in caller_prs {
        if spr.region_idx != hr_idx {
            continue;
        }
        if let (Some(p_off), Some(p_len)) = (
            caller_dag.eval_ground_u64(spr.off_node),
            caller_dag.eval_ground_u64(spr.len_node),
        ) {
            if p_off <= start && start < p_off.saturating_add(p_len) {
                let avail = (p_off.saturating_add(p_len) - start).min(max_len);
                if avail > single_pr_best {
                    single_pr_best = avail;
                }
            }
        }
    }

    let u32_rem = (u32::MAX as u64).saturating_sub(start);
    let cap = max_len.min(4096).min(u32_rem);
    let limit = start + cap;

    if !allow_b4_merge {
        let mut pub_ov_len = 0u64;
        while pub_ov_len < cap && is_pub_ov((start + pub_ov_len) as u32) {
            pub_ov_len += 1;
        }
        return if single_pr_best >= pub_ov_len {
            (single_pr_best, single_pr_best > 0)
        } else {
            (pub_ov_len, false)
        };
    }

    let mut const_prs: Vec<(u64, u64)> = Vec::new();
    for spr in caller_prs {
        if spr.region_idx != hr_idx {
            continue;
        }
        if let (Some(po), Some(pl)) = (
            caller_dag.const_of(spr.off_node),
            caller_dag.const_of(spr.len_node),
        ) {
            if let Some(pe) = po.checked_add(pl) {
                if pe > start && po < limit {
                    const_prs.push((po, pe.min(limit)));
                }
            }
        }
    }

    let mut cur = start;
    let mut used_pr_walk = false;
    while cur < limit {
        let mut next_pr = cur;
        for &(po, pe) in &const_prs {
            if po <= cur && cur < pe && pe > next_pr {
                next_pr = pe;
            }
        }
        if next_pr > cur {
            cur = next_pr;
            used_pr_walk = true;
            continue;
        }
        if is_pub_ov(cur as u32) {
            cur += 1;
            continue;
        }
        break;
    }

    let walk_span = cur - start;
    if single_pr_best > walk_span {
        (single_pr_best, true)
    } else {
        (walk_span, used_pr_walk)
    }
}
